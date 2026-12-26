package hkmc2

import scala.collection.mutable

import hkmc2.utils.*, shorthands.*
import utils.*

import semantics.*
import codegen.*
import codegen.js.{JSBuilder, JSBuilderArgNumSanityChecks}
import document.*
import codegen.Block
import utils.Scope
import hkmc2.syntax.Tree.Ident
import hkmc2.codegen.Path
import hkmc2.Diagnostic.Source
import hkmc2.Message.MessageContext

abstract class JSBackendDiffMaker extends MLsDiffMaker:
  
  val debugLowering = NullaryCommand("dl")
  val noCodeGen = NullaryCommand("noCodeGen")
  val js = FlagCommand(false, "js")
  val showSanitizedJS = NullaryCommand("ssjs")
  val showJS = NullaryCommand("sjs")
  val showRepl = NullaryCommand("showRepl")
  val await = NullaryCommand("await")
  val traceJS = NullaryCommand("traceJS")
  val expect = Command("expect"): ln =>
    ln.trim
  
  private val baseScp: utils.Scope =
    utils.Scope.empty(utils.Scope.Cfg.default)
  private lazy val irPrintingScp: utils.Scope = // for IR printing only
    Scope.empty(Scope.Cfg.default.copy(
      escapeChars = false,
      useSuperscripts = false,
      includeZero = false,
    ))
  
  val runtimeNme = baseScp.allocateName(Elaborator.State.runtimeSymbol)(using throw _)
  val termNme = baseScp.allocateName(Elaborator.State.termSymbol)(using throw _)
  val blockNme = baseScp.allocateName(Elaborator.State.blockSymbol)(using throw _)
  val optionNme = baseScp.allocateName(Elaborator.State.optionSymbol)(using throw _)
  val definitionMetadataNme = baseScp.allocateName(Elaborator.State.definitionMetadataSymbol)(using throw _)
  val prettyPrintNme = baseScp.allocateName(Elaborator.State.prettyPrintSymbol)(using throw _)
  
  val ltl = new DiffTraceLogger(indentWhenDisabled = true):
    protected def phaseEnabled(config: Config.Debug): Bool = config.lowering
    protected def forceTrace(scope: Opt[Str]): Bool =
      debugLowering.isSet || scope.exists(showUCS.get.getOrElse(Set.empty).contains)
  
  val dtl = new DiffTraceLogger(indentWhenDisabled = true):
    protected def phaseEnabled(config: Config.Debug): Bool = config.optimizations
    protected def forceTrace(scope: Opt[Str]): Bool = debugOptimizations.isSet
  
  val replTL = commandLogger(showRepl)
  
  lazy val host =
    hostCreated = true
    given TL = replTL
    val h = ReplHost(rootPath)
    def importRuntimeModule(name: Str, file: io.Path) =
      h.execute(s"const $name = (await import(\"${file}\")).default;") match
      case ReplHost.Result(msg) =>
        if msg.startsWith("Uncaught") then output(s"Failed to load $name: $msg")
      case r => output(s"Failed to load $name: $r")
    importRuntimeModule(runtimeNme, runtimeFile)
    h.execute(s"const $definitionMetadataNme = Symbol.for(\"mlscript.definitionMetadata\");")
    h.execute(s"const $prettyPrintNme = Symbol.for(\"mlscript.prettyPrint\");")
    if importQQ.isSet then importRuntimeModule(termNme, termFile)
    if stageCode.isSet then
      importRuntimeModule(blockNme, blockFile)
      importRuntimeModule(optionNme, optionFile)
    h
  
  private var hostCreated = false
  override def run(): Unit =
    try super.run() finally if hostCreated then host.terminate()
  
  override def processTerm(blk: semantics.Term.Blk, imports: Ls[CompilerCache.SourceImport])(using Config, Raise): Unit =
    super.processTerm(blk, imports)
    
    val importAliases = blk.stats.collect:
        case Import(sym = sym: VarSymbol) => sym
      .toSet
    
    def definedValues(includeNonTerms: Bool): Ls[(Str, ScopedSymbol, N)] =
      import Elaborator.Ctx.*
      curCtx.env.iterator.flatMap:
        // Import aliases reuse their target's storage; they do not declare another REPL binding.
        case (nme, RefElem(sym = sym)) =>
          sym match
          case ts: TermSymbol =>
            softAssert(false, s"Unexpected term symbol in the top-level environment: ${ts.showDbg}")
            N
          case ts: BlockMemberSymbol
            if includeNonTerms
            || ts.trmImplTree.exists(t => t.k.isInstanceOf[syntax.ValLike] && (t.k isnt syntax.Ins))
          => S((nme, ts, N))
          case vs: VarSymbol if !importAliases(vs) => S((nme, vs, N))
          case _ => N
        case _ => N
      .toList
    
    val symbolsToPreserve = definedValues(includeNonTerms = true).iterator.map(_._2).toSet
    
    Config.extractConfigFromStats(blk).givenIn {
    val loweringState = summon[Elaborator.State]
    if file.toString =/= runtimeSourceFile.toString && file.toString =/= preludeFile.toString then
      loweringState.initRuntimeSymbolsFromFile(runtimeSourceFile, prelude)(
        using summon[TL], summon[Raise], cctx)
    
    if noCodeGen.isUnset then
      // Compilation tests build standalone modules. A worksheet can request another
      // variant, and the REPL needs its entire graph on disk before the first import.
      if js.isSet && config.target.backend == Backend.JS then
        imports.foreach: imp =>
          val art = imp.artifact
          if !art.hasErrors && art.profile.backend == Backend.JS && art.profile != art.standalone then
            val report: io.Path => Raise = _ => summon[Raise]
            new MLsCompiler(report).emitJsGraph(imp.path, art, ltl, cctx.outermostRequest(report))

      given Elaborator.Ctx = curCtx
      given codegen.Erasure = codegen.Erasure(blk, summon[Raise])
      lazy val blockPrinter =
        given ShowCfg = ShowCfg(
          showErasedTypes = showIRErasedTypes.isSet,
          showExpansionMappings = false,
          showFlowSymbols = true,
          debug = debug.isSet,
        )
        Printer()
      val print = (p: codegen.Program) =>
        blockPrinter.worksheet(p)(using irPrintingScp).mkString(output.ColWidth)
      
      val low = ltl.givenIn:
        new codegen.Lowering()(using summon[Config], ltl, summon[Raise], loweringState, curCtx, summon[SymbolPrinter])
          with codegen.LoweringTraceLog(traceJS.isSet)
      
      val lowered = ltl.givenIn:
        low.program(blk, symbolsToPreserve = symbolsToPreserve)
      
      val optimized = ltl.givenIn:
        val customPipeline = new CompilationPipeline:
          private var lastShownIR: Str = null
          private var lastShownTree: Str = null
          private var passIdx = 0
          override def passHook(passName: Str, before: Program, after: Program) =
            def showPipelineStage(title: Str, prog: Program): Unit =
              def show(last: Str, str: Str): Str =
                outputSeparator(title)
                if last == str then output("(unchanged)") else output(str)
                str
              if showPipeline.isSet then lastShownIR = show(lastShownIR, print(prog))
              if showPipelineTree.isSet then lastShownTree = show(lastShownTree, prog.showAsTree)
            end showPipelineStage
            // TODO: Preserve object identity in Lifter
            if (passName =/= "Lifter") && (before isnt after) && (before === after) then
              output(s"/!\\ Warning: object identity between equal objects was not preserved by ${passName}")
              def rec(lhs: Product, rhs: Product): Bool =
                (lhs is rhs) || {
                  if
                    lhs.productIterator.zip(rhs.productIterator).forall:
                      case (s1: Product, s2: Product) => rec(s1, s2)
                      case (s1, s2) => (s1 is s2) || {
                        output(s"/!\\ Offending is part of: ${lhs.showAsTree}")
                        false
                      }
                  then
                    output(s"/!\\ Offending: ${lhs.showAsTree}") 
                    false
                  else false
                }
              rec(before.main, after.main)
            if passIdx === 0 then showPipelineStage("pipeline #0 (input)", before)
            passIdx += 1
            showPipelineStage(s"pipeline #${passIdx} ${passName}", after)
          override def preOptimizeHook(prog: Program) =
            if showLoweredTree.isSet then
              outputSeparator("Lowered IR Tree")
              output(prog.showAsTree)
            else DebugOutputHandler.showLoweredTree(prog)(outputDebugSection)
            if showIR.isSet || showIRLines.isSet then
              val irStr = print(prog)
              val sloc = irStr.count(_ == '\n') + 1
              if showIRLines.isSet then output(s"Lines of IR: ${sloc}")
              if showIR.isSet then
                outputSeparator("Lowered IR")
                output(irStr)
              else if config.debug.showIR then
                outputDebugSection("Lowered IR", irStr, config.debug.out)
            else DebugOutputHandler.showIR(prog, false, blockPrinter, output.ColWidth)(outputDebugSection)(using config, irPrintingScp)
            super.preOptimizeHook(prog)
        customPipeline.run(lowered, print, symbolsToPreserve, dtl)
      
      if checkIR.isSet then
        BlockChecker().applyProgram(optimized)
        BlockChecker.checkDefinitionIdentity(lowered, optimized)
      
      if showOptimizedIR.isSet then
        outputSeparator("Optimized IR")
        output(print(optimized))
      else DebugOutputHandler.showIR(optimized, true, blockPrinter, output.ColWidth)(outputDebugSection)(using config, irPrintingScp)
      if showOptimizedTree.isSet then
        outputSeparator("Optimized IR Tree")
        output(optimized.showAsTree)
      
      processIRBlock(optimized, definedValues, symbolsToPreserve)
      
      }
  end processTerm
  
  type ComputeDefinedValues = (includeNonTerms: Bool) => Ls[(Str, ScopedSymbol, Opt[Str])]
  
  def processIRBlock
        (pgrm: Program, definedValues: ComputeDefinedValues, symbolsToPreserve: Set[ScopedSymbol])
        (using Config, Raise, Elaborator.Ctx): Unit =
    
    if js.isSet then
      
      // * We used to do this to avoid needlessly generating new variable names in separate blocks:
      // val nestedScp = baseScp.nest
      val nestedScp = baseScp
      // val nestedScp = codegen.js.Scope(S(baseScp), curCtx.outer, collection.mutable.Map.empty) // * not needed
      
      val importedSymbols: Set[ScopedSymbol] = pgrm.imports.iterator.map(_.local).toSet
      val exportedScoped = symbolsToPreserve -- importedSymbols
      
      val resSym = new TempSymbol(N, initErasedType = N, "block$res")
      
      val resNme = nestedScp.allocateName(resSym)
      
      val loweredMapped = pgrm.copy(main = Scoped(exportedScoped, pgrm.main.mapReturn:
        case Return(res) =>
          Assign(resSym, res, End())
      ))
    
      if showJS.isSet then config.copy(sanityChecks = N).givenIn:
        val jsb = ltl.givenIn:
          new JSBuilder(pgrm.copy(main = Scoped(exportedScoped, pgrm.main)))
        val je = nestedScp.nest.givenIn:
          jsb.programBody(N, wd)
        val jsStr = je.stripBreaks.mkString(output.ColWidth)
        outputSeparator("JS (unsanitized)")
        output(jsStr)
      
      val jsb = ltl.givenIn:
        new JSBuilder(loweredMapped)
          with JSBuilderArgNumSanityChecks
      val (pre, js) = nestedScp.givenIn:
        jsb.worksheet()
      val preStr = pre.stripBreaks.mkString(output.ColWidth)
      val jsStr = js.stripBreaks.mkString(output.ColWidth)
      if showSanitizedJS.isSet then
        outputSeparator("JS (sanitized)")
        if preStr.nonEmpty then output(preStr)
        output(jsStr)
      
      if printedSeparatedSection then outputSeparator("Output")
      
      def mkQuery(preStr: Str, jsStr: Str)(k: Str => Unit) =
        val queryStr = jsStr.replaceAll("\n", " ")
        val (reply, stderr) =
          host.query(preStr, queryStr, !expectRuntimeOrCodeGenErrors && !tolerateErrors)
        reply match
          case ReplHost.Result(content) => k(content)
          case ReplHost.Empty =>
          case ReplHost.Unexecuted(message) => ???
          case ReplHost.Error(isSyntaxError, message, otherOutputs) =>
            if otherOutputs.nonEmpty then
              otherOutputs.splitSane('\n').foreach: line =>
                output(s"> ${line}")
            if (isSyntaxError) then
              // If there is a syntax error in the generated code,
              // it should be a code generation error.
              raise(ErrorReport(msg"[Uncaught SyntaxError] ${message}" -> N :: Nil,
                source = Diagnostic.Source.Compilation))
            else
              // Otherwise, it is considered a simple runtime error.
              raise(ErrorReport(msg"${message}" -> N :: Nil,
                source = Diagnostic.Source.Runtime))
        if stderr.nonEmpty then output(s"// Standard Error:\n${stderr}")
      
      if traceJS.isSet then
        host.execute(
          s"$runtimeNme.TraceLogger.enabled = true; " +
          s"$runtimeNme.TraceLogger.resetIndent(0)")
      
      // * Sometimes the JS block won't execute due to a syntax or runtime error so we always set this first
      host.execute(s"$resNme = undefined")
      
      val awaitResult = (if await.isSet then s"; $resNme = await $resNme" else "")
      mkQuery(preStr, jsStr + awaitResult): stdout =>
        stdout.splitSane('\n').init // should always ends with "undefined" (TODO: check)
          .foreach: line =>
            output(s"> ${line}")
      if traceJS.isSet then
        host.execute(s"$runtimeNme.TraceLogger.enabled = false")
      
      if silent.isUnset then
        val valuesToPrint = ("", resSym, expect.get) +: definedValues(includeNonTerms = false).toSeq.sortBy(_._1)
        valuesToPrint.foreach: (nme, sym, expect) =>
          val le =
            import codegen.*
            Assign(
              NoSymbol,
              Call(
                Elaborator.State.runtimeSymbol.asSimpleRef.selSN("printRaw"),
                (Arg(N, sym.asPath) :: Nil) ne_:: Nil)(CallMetadata.defaultMlsFun, N),
              End())
          val je = nestedScp.givenIn:
            jsb.block(le, endSemi = false)
          val jsStr = je.stripBreaks.mkString(output.ColWidth)
          mkQuery("", jsStr): out =>
            // Omit the last line which is always "undefined" or the unit.
            val result = out.lastIndexOf('\n') match
              case n if n >= 0 => out.substring(0, n)
              case _ => ""
            expect match
            case S(expected) if result =/= expected => raise:
              ErrorReport(msg"Expected: '${expected}', got: '${result}'" -> N :: Nil,
                source = Diagnostic.Source.Runtime)
            case _ => ()
            val anon = nme.isEmpty
            result match
            case "undefined" if anon =>
            case "()" if anon =>
            case _ => output(s"${if anon then "" else s"$nme "}= $result")
      
