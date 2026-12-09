package hkmc2
package syntax

import hkmc2.utils.*, shorthands.*
import hkmc2.Message.MessageContext


/** The fixed-size number types, each declared by the builtin class of the same name.
  *
  * Their values are represented as the corresponding Wasm values: `Int31` values are `i31ref`s, and the other types
  * are the unboxed `i32`, `i64`, `f32` and `f64`. The unsigned `UInt32` and `UInt64` are represented as the `i32` and
  * `i64` of the same bits, but are distinct types: a `UInt32` is not an `Int32`.
  * When targeting JS, `Int64` and `UInt64` values are `BigInt`s, `UInt32` values have the representation of `Int`s
  * (numbers), and the values of the other types are numbers.
  *
  * Their literals are written as applications of the type's class to a numeric literal, such as `Int32(42)` (see
  * [[Tree.MachineNumLit]]). The single field of the class reads a value of the type as another type: the `value`
  * field of a signed or float type converts the value to an `Int` or a `Num`, and the `bitPattern` field of an
  * unsigned type reads its bits as the signed type of the same size. Conversely, the class of an unsigned type is
  * instantiated with the bit pattern of the number.
  */
enum MachineNumType:
  case Int31, Int32, UInt32, Int64, UInt64, Float32, Float64
  
  /** The name of this type, which is also the name of the builtin class declaring it. */
  def name: Str = toString
  
  /** Whether the values of this type are unsigned integers. The class of an unsigned type is instantiated with the
    * bit pattern of the number, as in `UInt64(x)` where `x` has type `Int64`. */
  def isUnsigned: Bool = this match
    case UInt32 | UInt64 => true
    case Int31 | Int32 | Int64 | Float32 | Float64 => false
  
  /** Converts a numeric literal, optionally negated, to this type or explains why it is invalid.
    *
    * An integer type requires an integer literal within its range. A float rounds to the nearest value of this
    * type, as Wasm specifies for `f32.const` and `f64.const`. Overflow to infinity is an error and a magnitude
    * too small for this type rounds to zero.
    */
  def fromLiteral(lit: Tree.IntLit | Tree.DecLit, negative: Bool): Either[Message, MachineNum] =
    def integer(min: BigInt, max: BigInt)(mk: BigInt => MachineNum): Either[Message, MachineNum] = lit match
      // A decimal's printed value can lose its fraction and exponent, as in `1.2e1` printing as `12`.
      case _: Tree.DecLit => Left(msg"Invalid ${name} literal: expected an integer")
      case Tree.IntLit(magnitude) =>
        val value = if negative then -magnitude else magnitude
        if value < min || value > max then
          Left(msg"${name} literal is out of range: ${name} values range from ${min.toString} to ${max.toString}")
        else Right(mk(value))
    def float[F](read: Str => F, isInfinite: F => Bool, maxValue: F)(mk: F => MachineNum)
        : Either[Message, MachineNum] =
      // Apply the sign to the numeral so that negating zero survives conversion from BigInt or BigDecimal.
      val numeral = lit.idStr
      val value = read(if negative then "-" + numeral else numeral)
      if isInfinite(value) then
        Left(msg"${name} literal is out of range: finite ${name} values have a magnitude of at most ${maxValue.toString}")
      else Right(mk(value))
    this match
    case Int31 => integer(-(BigInt(1) << 30), (BigInt(1) << 30) - 1)(v => MachineNum.Int31(v.toInt))
    case Int32 => integer(scala.Int.MinValue, scala.Int.MaxValue)(v => MachineNum.Int32(v.toInt))
    // * `toInt` and `toLong` keep the low bits of an unsigned value, which are the bits that represent it.
    case UInt32 => integer(0, (BigInt(1) << 32) - 1)(v => MachineNum.UInt32(v.toInt))
    case Int64 => integer(scala.Long.MinValue, scala.Long.MaxValue)(v => MachineNum.Int64(v.toLong))
    case UInt64 => integer(0, (BigInt(1) << 64) - 1)(v => MachineNum.UInt64(v.toLong))
    case Float32 =>
      float(java.lang.Float.parseFloat, _.isInfinite, scala.Float.MaxValue)(MachineNum.Float32(_))
    case Float64 =>
      float(java.lang.Double.parseDouble, _.isInfinite, scala.Double.MaxValue)(MachineNum.Float64(_))


/** A value of one of the [[MachineNumType]]s, as denoted by a [[Tree.MachineNumLit]].
  *
  * Structural equality distinguishes the two signs of zero. Optimizers use it to substitute one value for another,
  * and division can observe the sign. Literal patterns compare numerically (see [[Literal.sameValue]]).
  */
sealed trait MachineNum:
  import MachineNum.*
  
  def tpe: MachineNumType = this match
    case _: Int31 => MachineNumType.Int31
    case _: Int32 => MachineNumType.Int32
    case _: UInt32 => MachineNumType.UInt32
    case _: Int64 => MachineNumType.Int64
    case _: UInt64 => MachineNumType.UInt64
    case _: Float32 => MachineNumType.Float32
    case _: Float64 => MachineNumType.Float64
  
  /** A source numeral that rounds back to this value at its own precision. */
  def numeral: Str = this match
    case Int31(value) => value.toString
    case Int32(value) => value.toString
    case UInt32(bits) => Integer.toUnsignedString(bits)
    case Int64(value) => value.toString
    case UInt64(bits) => java.lang.Long.toUnsignedString(bits)
    case Float32(value) => value.toString
    case Float64(value) => value.toString
  
  /** This literal in source syntax, such as `Int32(42)` or `Float64(-1.5)`. */
  def show: Str = s"${tpe.name}($numeral)"

object MachineNum:
  final case class Int31(value: Int) extends MachineNum
  final case class Int32(value: Int) extends MachineNum
  /** A `UInt32`, whose value is the unsigned reading of `bits`. */
  final case class UInt32(bits: Int) extends MachineNum
  final case class Int64(value: Long) extends MachineNum
  /** A `UInt64`, whose value is the unsigned reading of `bits`. */
  final case class UInt64(bits: Long) extends MachineNum
  final case class Float32(value: Float) extends MachineNum:
    override def equals(other: Any): Bool = other match
      case that: Float32 => java.lang.Float.compare(value, that.value) == 0
      case _ => false
    override def hashCode: Int = java.lang.Float.hashCode(value)
  final case class Float64(value: Double) extends MachineNum:
    override def equals(other: Any): Bool = other match
      case that: Float64 => java.lang.Double.compare(value, that.value) == 0
      case _ => false
    override def hashCode: Int = java.lang.Double.hashCode(value)
