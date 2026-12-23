package hkmc2

import hkmc2.utils.*, shorthands.*

import hkmc2.semantics.*
import hkmc2.typing.*
import Message.MessageContext
import utils.Scope


abstract class LogicSubDiffMaker extends WasmDiffMaker:

  val showSimplificationStages = NullaryCommand("ns")

  lazy val infctx =
    given Elaborator.Ctx = curCtx
    given Config = mkConfig
    logicsub.InfCtx.init

  override def processTerm(trm: semantics.Term.Blk, imports: Ls[CompilerCache.SourceImport])(using Config, Raise): Unit =
    super.processTerm(trm, imports)
    Config.extractConfigFromStats(trm).givenIn:
      val language = config.language
      if language.typeCheck.isDefined && !language.useNewResolution then
        val site = trm.stats.collectFirst { case directive: SetConfig => directive }.flatMap(_.toLoc).orElse(trm.toLoc)
        raise(ErrorReport(msg"Logic subtyping requires the new resolver. Set 'useNewResolution' to true." -> site :: Nil))
      else if language.typeCheck.isDefined then
        given Scope = Scope.empty(Scope.Cfg.default)
        // Each block has its own diagnostic expectations. Only the inference
        // context carries definitions and bounds from earlier blocks.
        given Elaborator.Ctx = curCtx
        given codegen.Erasure = codegen.Erasure(trm, summon[Raise]) // FIXME: don't rerun erasure!
        given logicsub.InfCtx = infctx
        // Keep references to the live schemes. The enclosing component
        // can link recursive receivers and later statements in this
        // block can constrain a captured variable. Each local class's
        // member types are available in its defining context.
        val signatures = List.newBuilder[(TermSymbol, logicsub.InferredSignature, Bool, logicsub.InfCtx)]
        val typer = new logicsub.Typer:
          override protected def onInferredSignature(sym: TermSymbol, sig: logicsub.InferredSignature, getter: Bool)
              (using ctx: logicsub.InfCtx): Unit =
            signatures += ((sym, sig, getter, ctx))
        val ty = typer.typePurely(trm)
        // A diagnostic at a call site can reserve names for the call's
        // instantiation. Give the declarations their own naming scope.
        val names = Scope.empty(Scope.Cfg.default)
        signatures.result().foreach: (sym, sig, getter, ctx) =>
          logicsub.PrettyPrinter(output(_))(using names, ctx).printSignature(sym, sig, getter, showSimplificationStages.isSet)
        val printer = logicsub.PrettyPrinter(output(_))
        if showSimplificationStages.isSet then printer.printStages(ty)
        else
          if debug.isSet then printer.printRaw(ty)
          printer.print(ty)

