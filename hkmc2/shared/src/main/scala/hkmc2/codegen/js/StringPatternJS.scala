package hkmc2
package codegen
package js

import hkmc2.utils.*, shorthands.*
import semantics.ups.StringCompiler.{Edge, Matcher, Mode, Op, Parser, Program as Machine, Scan}
import scala.collection.mutable

/** Specialize a string automaton to a JS function body. Recognition takes
  * input `s`. Parsing also takes the action tuple `a` and the StrPat module
  * `R`, and returns the same suspended values as the packed interpreter.
  * Returns None when expansion would exceed the per-function budget.
  */
private[js] object StringPatternJS:
  def emit(machine: Machine): Opt[Str] =
    try S(new Emitter().body(machine))
    catch case TooLarge => N

  // Reaching the same epsilon closure from several character edges can
  // duplicate work and code. Bound both, independently of the construction
  // budget, so specialization never makes a valid source program fail.
  private object TooLarge extends RuntimeException with scala.util.control.NoStackTrace

  private class Emitter:
    private val out = new StringBuilder
    private var remaining = 65536
    private def spend(n: Int): Unit =
      remaining -= n
      if remaining < 0 || out.length > 65536 then throw TooLarge

    def body(machine: Machine): Str =
      machine match
        case m: Matcher =>
          out ++= "const n=s.length;\n"
          reverse(m.scan, save = false)
          out ++= s"return ${member(m.starts, "r")};"
        case p: Parser =>
          val length = p.limit.fold("s.length")(limit => s"s.length<$limit?s.length:$limit")
          out ++= s"const n=$length,t=[];\n"
          reverse(p.scan, save = true)
          forward(p)
      spend(0)
      out.result()

    // Consecutive reverse states often advance in lockstep. A run can
    // share one branch if each column is an arithmetic progression.
    // Check every cell, including the last row, before using the formula.
    private def reverse(scan: Scan, save: Bool): Unit =
      val width = scan.bounds.size + 1
      val rows = scan.transitions.size / width
      spend(scan.transitions.size)
      def cell(row: Int, col: Int): Int = scan.transitions(row * width + col)
      def extendsRun(row: Int): Bool =
        var col = 0
        while col < width do
          if cell(row, col) - cell(row - 1, col) != cell(row - 1, col) - cell(row - 2, col) then return false
          col += 1
        true
      val starts = mutable.ArrayBuffer.empty[Int]
      var row = 0
      while row < rows do
        starts += row
        var end = row + 2
        while end < rows && extendsRun(end) do end += 1
        row = if end > row + 2 then end else row + 1
      starts += rows

      // Balance both decisions to keep JS expression depth logarithmic.
      // Adjacent columns can merge only if their slopes agree too.
      val ends = new Array[Int](width)
      val targets = new Array[Str](width)
      def emitRow(index: Int): Unit =
        val start = starts(index)
        val shared = starts(index + 1) > start + 1
        var count = 0
        for col <- 0 until width do
          val base = cell(start, col)
          val step = if shared then cell(start + 1, col) - base else 0
          val expr = if step == 0 then base.toString else s"$base+$step*(r-$start)"
          if count == 0 || targets(count - 1) != expr then
            targets(count) = expr
            count += 1
          ends(count - 1) = col
        def tree(lo: Int, hi: Int): Unit =
          if lo == hi then out ++= targets(lo)
          else
            val mid = (lo + hi) / 2
            out ++= s"c<${scan.bounds(ends(mid))}?"
            tree(lo, mid)
            out += ':'
            tree(mid + 1, hi)
        out ++= "r="
        tree(0, count - 1)
        out += ';'

      def emitRows(lo: Int, hi: Int): Unit =
        if lo == hi then emitRow(lo)
        else
          val mid = (lo + hi) / 2
          out ++= s"if(r<${starts(mid + 1)}){"
          emitRows(lo, mid)
          out ++= "}else{"
          emitRows(mid + 1, hi)
          out += '}'
        spend(0)
      out ++= s"let r=${scan.seed};"
      if save then out ++= "t.push(r);"
      out ++= "\nfor(let i=n-1;i>=0;--i){const c=s.charCodeAt(i);\n"
      if starts.size == rows + 1 then
        out ++= "switch(r){\n"
        for state <- 0 until rows do
          out ++= s"case $state:"
          emitRow(state)
          out ++= "break;\n"
          spend(0)
        out += '}'
      else emitRows(0, starts.size - 2)
      if save then out ++= "t.push(r);"
      out ++= "}\n"

    // The bit at index r tells whether the suffix starting at this
    // position can match from the given NFA state. Larger sets use a
    // literal bit string to avoid JS's modulo-32 shift count.
    private def member(bits: Str, r: Str): Str =
      val first = bits.indexOf('1')
      val last = bits.lastIndexOf('1')
      if first < 0 then "false"
      else if first == last then s"$r===$first"
      else if bits.indexOf('0', first) < 0 then if first == 0 then "true" else s"$r>=$first"
      else if bits.indexOf('0', first) > last then s"($r>=$first&&$r<=$last)"
      else if bits.length <= 32 then
        var mask = 0
        for i <- bits.indices if bits(i) == '1' do mask |= 1 << i
        s"($mask & 1<<$r)!==0"
      else s""""$bits"[$r]==="1""""

    private def forward(machine: Parser): Unit =
      val prefix = machine.mode == Mode.Prefix
      def viable(target: Int, rev: Str): Str =
        spend(machine.viable.size)
        member(machine.viable.iterator.map(set => if set(target) then '1' else '0').mkString, rev)

      out ++= s"if(!(${viable(machine.start, "r")}))return null;\n"
      out ++= s"let q=${machine.start},p=0,rem=n;const v=[],m=[],f=[];\n"
      // A missing Map entry in the interpreter crosses safeCall as Unit.
      if machine.slots > 0 then out ++= s"const b=globalThis.Array(${machine.slots}).fill(U);\n"
      out ++= s"walk:while(q!==${machine.accept}){const c=s.charCodeAt(p);switch(q){\n"

      // The search restarts only at entry and after consumption. Enumerate
      // each root's epsilon closure once, in depth-first priority order.
      // Dropping viability checks along epsilon paths is sound because a
      // viable endpoint makes every predecessor on the path viable too.
      // Thus an unviable subtree cannot mark a viable state as seen.
      val pending = mutable.ArrayDeque(machine.start)
      val roots = mutable.Set.empty[Int]
      val seen = Array.fill(machine.states.size)(-1)
      while pending.nonEmpty do
        val root = pending.removeHead()
        emitRoot(root)

      def emitRoot(root: Int): Unit =
        if root == machine.accept || !roots.add(root) then return
        out ++= s"case $root:\n"
        type PathOps = Ls[Ls[Op]]
        val todo = mutable.ArrayBuffer.empty[(Edge, PathOps)]
        def visit(state: Int, path: PathOps): Unit =
          seen(state) = root
          val edges = machine.states(state)
          spend(edges.size)
          edges.reverseIterator.foreach(edge => todo += ((edge, path)))
        def commit(test: Str, path: PathOps, target: Int, consume: Bool): Unit =
          out ++= s"if($test){"
          path.reverseIterator.foreach(operations(_, Set.empty))
          if consume then out ++= "++p;"
          out ++= s"q=$target;continue walk;}\n"
        visit(root, Nil)
        while todo.nonEmpty do
          val (edge, path) = todo.remove(todo.size - 1)
          edge match
            case Edge.Chr(ranges, target) =>
              // Bound the depth of JS disjunctions even with a raised
              // pattern compilation budget.
              if ranges.sizeIs > 256 then throw TooLarge
              val test = ranges.iterator.map: (lo, hi) =>
                spend(1)
                if lo == hi then s"c===$lo" else s"$lo<=c&&c<=$hi"
              .mkString("(", "||", ")")
              val canFinish = viable(target, "t[n-p-1]")
              val guard = if canFinish == "true" then test else s"$test&&$canFinish"
              commit(s"p<n&&$guard", path, target, consume = true)
              pending += target
            case Edge.Eps(target, ops) =>
              val next = if ops.isEmpty then path else ops :: path
              if target == machine.accept then
                // Only the padding loop can exit a prefix parser. Its
                // first edge wins even with input left in the scan window.
                commit(if prefix then "true" else "p===n", next, target, consume = false)
                if prefix then todo.clear()
              else if seen(target) != root then visit(target, next)
        out ++= "break;\n"
      out ++= """}throw globalThis.Error("StrPat: no viable transition (this is a compiler bug)");}""" + "\n"
      out ++= "const result=[R.suspendValue(v.length?v.pop():s)"
      if prefix then out ++= ",s.slice(rem)"
      out ++= "];"
      if machine.slots > 0 then
        out ++= s"for(let i=0;i<${machine.slots};++i)result.push(R.suspendValue(b[i]));"
      out ++= "return result;"

    // Each frame closes over the slots read before its first writes.
    // Writes themselves must reach the caller's bindings. All frames
    // share the position and stacks at unwind time. Pending nodes retain
    // lazy, memoized forcing and the runtime's effect checks.
    private def operations(ops: Ls[Op], captured: Set[Int]): Unit =
      ops.foreach: op =>
        spend(1)
        op match
          case Op.Mark => out ++= "m.push(p);"
          case Op.Slice => out ++= "v.push(s.slice(m.pop(),p));"
          case Op.Add => out ++= "{const y=v.pop();v.push(R.Pending(null,[v.pop(),y]));}"
          case Op.Drop => out ++= "v.pop();"
          case Op.Bind(slot) => out ++= s"b[$slot]=v[v.length-1];"
          case Op.Call(action, slots) =>
            val args = slots.iterator.map: slot =>
              spend(1)
              if captured(slot) then s"x$slot" else s"b[$slot]"
            .mkString(",")
            out ++= s"v.push(R.Pending(a[$action],[$args]));"
          case Op.Apply(action, count) =>
            out ++= s"v.push(R.Pending(a[$action],v.splice(v.length-$count,$count)));"
          case Op.Rem => out ++= "rem=p;"
          case Op.Enter => out ++= "f.push(null);"
          case Op.Exit =>
            out ++= """for(let g;(g=f.pop())!==null;){if(!g)throw globalThis.Error("StrPat: missing recursive frame sentinel (this is a compiler bug)");g();}"""
          case Op.Defer(deferred, slots) =>
            out += '{'
            slots.foreach: slot =>
              spend(1)
              out ++= s"const x$slot=b[$slot];"
            out ++= "f.push(()=>{"
            operations(deferred, slots.toSet)
            out ++= "});}"
