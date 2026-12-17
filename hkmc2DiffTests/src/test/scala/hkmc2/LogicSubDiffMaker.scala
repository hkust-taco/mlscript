package hkmc2

import hkmc2.utils.*, shorthands.*

import hkmc2.semantics.*
import hkmc2.typing.*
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
      if summon[Config].language.typeCheck.isDefined then
        given Scope = Scope.empty(Scope.Cfg.default)
        // Each block has its own diagnostic expectations. Only the inference
        // context carries definitions and bounds from earlier blocks.
        given Elaborator.Ctx = curCtx
        given codegen.Erasure = codegen.Erasure(trm, summon[Raise]) // FIXME: don't rerun erasure!
        given logicsub.InfCtx = infctx
        val printer = logicsub.PrettyPrinter(output(_))
        val typer = new logicsub.Typer:
          override protected def onInferredSignature(sym: Symbol, sig: logicsub.InferredSignature): Unit =
            printer.printSignature(sym.nme, sig, showSimplificationStages.isSet)
        val ty = typer.typePurely(trm)
        if showSimplificationStages.isSet then printer.printStages(ty)
        else
          if debug.isSet then printer.printRaw(ty)
          printer.print(ty)

