package hkmc2

import scala.collection.mutable.ArrayBuffer

import hkmc2.utils.*, shorthands.*

class FastParseHelpers(val blockStr: Str, val lines: collection.IndexedSeq[Str]):
  def this(lines: IndexedSeq[Str]) = this(lines.mkString("\n"), lines)
  def this(blockStr: Str) = this(blockStr, blockStr.splitSane('\n'))
  
  // this line-parsing logic was copied from fastparse internals:
  // val lineNumberLookup: Array[Int] = fastparse.internal.Util.lineNumberLookup(blockStr)
  val lineNumberLookup: Array[Int] = mkLineNumberLookup(blockStr)
  def mkLineNumberLookup(data: String): Array[Int] =
    val lineStarts = new ArrayBuffer[Int]()
    var i = 0
    var col = 1
    var cr = false
    var prev: Character = null
    while i < data.length do
      val char = data(i)
      if char == '\r' then
        if prev != '\n' && col == 1 then lineStarts.append(i)
        col = 1
        cr = true
      else if char == '\n' then
        if prev != '\r' && col == 1 then lineStarts.append(i)
        col = 1
        cr = false
      else
        if col == 1 then lineStarts.append(i)
        col += 1
        cr = false
      prev = char
      i += 1
    if col == 1 then lineStarts.append(i)

    lineStarts.toArray
  
  def getLineColAt(index: Int): (Int, String, Int) =
    // Outlines look up several endpoints per declaration. Scanning from the first
    // line for each one would make a file with a declaration per line quadratic.
    // An exact hit starts a new line. Otherwise the insertion point counts all
    // line starts before this offset, giving the one-based line number directly.
    val found = java.util.Arrays.binarySearch(lineNumberLookup, index)
    val lineNum = if found >= 0 then found + 1 else math.max(1, -found - 1)
    val idx = lineNum.min(lines.length) - 1
    val colNum = index - lineNumberLookup(idx) + 1
    val lineStr = lines(idx)
    (lineNum, lineStr, colNum)
  
