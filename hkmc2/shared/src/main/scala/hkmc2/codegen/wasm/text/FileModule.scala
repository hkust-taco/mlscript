package hkmc2
package codegen
package wasm
package text

import hkmc2.utils.*, shorthands.*
import semantics.*, Elaborator.State
import scala.collection.mutable

/** A snapshot uses module-local indices only as graph edges, never as destination identifiers.
  * Original symbols are its session-wide identities; relocation allocates every destination name
  * before rebuilding any edge. No backend context or mutable IR definition is retained. */
final case class AbiType(
    index: TypeIdx,
    sym: ExternSymbol,
    wrap: Opt[Str] -> Opt[Str],
    body: CompType,
    tag: Opt[Int],
)
/** The conversion that the host applies to a Wasm value that it receives, which depends on the type of the value.
  *
  * The JS API of Wasm reads an `i32` as a signed number and an `i64` as a signed `BigInt`. These are the values of the
  * `Int32`s and `Int64`s that the Wasm values represent, but the Wasm value of a `UInt32` or a `UInt64` is its bit
  * pattern, which the host reads as an unsigned number. The host converts the other values as `hostValue` in
  * `RuntimeWasm.mls` does.
  */
enum HostConversion:
  case Plain, Unsigned32, Unsigned64

  /** The JS value that denotes this conversion in the descriptions that the host receives of exports and entries. */
  def toJS: Str = this match
    case Plain => "null"
    case Unsigned32 => "\"uint32\""
    case Unsigned64 => "\"uint64\""

object HostConversion:
  /** The conversion of the values of the erased type `tpe`, which is `Plain` when the type is not known. */
  def of(tpe: Opt[ErasedValueType])(using Elaborator.Ctx, State): HostConversion = tpe.map(_.canonicalize) match
    case S(ErasedType.Primitive(PrimitiveType.UInt32)) => Unsigned32
    case S(ErasedType.Primitive(PrimitiveType.UInt64)) => Unsigned64
    case _ => Plain

/** Optional slot indices retain source omission semantics after parameter types are erased. `boxedParams` holds the
  * indices of the parameters of type `anyref`, for which the host converts its integers to `Int`s (see `wasmInt`
  * in `RuntimeWasm.mls`). The host converts the results of the function with `hostResult`. */
final case class AbiFunction(
    sym: ExternSymbol, wrap: Opt[Str] -> Opt[Str], name: Str, ty: TypeIdx, optionalParams: Set[Int],
    boxedParams: Set[Int], hostResult: HostConversion,
)
/** An exported global, whose value the host converts with `hostValue`. */
final case class AbiGlobal(
    index: GlobalIdx, sym: ScopedSymbol, wrap: Opt[Str] -> Opt[Str], name: Str, ty: GlobalType,
    hostValue: HostConversion,
)
/** A class or object exported with its layout, RTTI, initializer, and virtual table.
  * Only an object has a `singleton`: the global that holds its instance and that global's type. */
final case class AbiClass(
    sym: BaseTypeSymbol,
    rttiType: TypeIdx,
    rttiGlobal: GlobalIdx,
    initializer: BlockMemberSymbol,
    virtualTable: Ctx.VirtualTable,
    singleton: Opt[(GlobalIdx, RefType)],
)
/** A standalone module, whose members are static.
  *
  * @param sym
  *   The module's binding, which a default export names.
  * @param members
  *   The bindings of the public fields and of the methods by source name, which the module's JavaScript facade exports.
  * @param storage
  *   The global that holds each field: a public field's binding, or a backend slot for a private field.
  * @param methods
  *   The binding that identifies the function of each method.
  */
final case class AbiNamespace(
    sym: BlockMemberSymbol,
    module: ModuleOrObjectSymbol,
    members: Map[Str, BlockMemberSymbol],
    storage: Map[TermSymbol, ScopedSymbol],
    methods: Map[TermSymbol, BlockMemberSymbol],
)
final case class FileInterface(
    types: Vector[AbiType],
    typeGroups: Vector[Vector[TypeIdx]],
    functions: Vector[AbiFunction],
    globals: Vector[AbiGlobal],
    classes: Vector[AbiClass],
    namespaces: Vector[AbiNamespace],
    defaultExport: Opt[BlockMemberSymbol],
)

final case class CompiledWasmFile(module: CompiledWasmModule, interface: FileInterface)
final case class FileImport(name: Str, interface: FileInterface)
/** @param sourceImports
  *   The symbols bound by the program's `.mls` imports. Each is the imported file's default export itself, even under
  *   an alias (see `Importer`), so the interfaces in `imports` already define it and these imports emit no code.
  * @param runtime
  *   The definitions of the runtime module that the program's code refers to.
  * @param definesRuntime
  *   Whether the program is the runtime module itself, which defines the exception tag and the definitions of `runtime`
  *   rather than importing them from the `runtime` module.
  */
final case class FileCompilation(
    imports: Vector[FileImport],
    sourceImports: Set[ImportSymbol],
    runtime: WasmRuntimeSymbols,
    definesRuntime: Bool,
)

/** The definitions of the Wasm runtime module (`RuntimeWasmCore.mls`) that compiled code refers to by name.
  *
  * Every other Wasm module imports the runtime as its `runtime` module. The runtime is an ordinary MLscript file: these
  * symbols identify its definitions in the interface it exports, just as they do for the definitions of any imported
  * file.
  *
  * An `Int` is an `i31ref` when it fits in 31 bits, and an instance of the runtime class `boxedInt` otherwise. The
  * runtime only creates instances of `boxedInt` for values outside the `i31ref` range, so each `Int` has a single
  * representation: code can compare two `Int`s that are not both boxed by comparing their references.
  *
  * @param operators
  *   The function implementing each builtin operator, keyed by its name in [[WasmRuntimeSymbols.binaryOperators]] and
  *   [[WasmRuntimeSymbols.unaryOperators]].
  * @param unit
  *   The object that represents the unit value `()`, the builtin object `()` of the prelude.
  * @param boxedInt
  *   The class of the `Int`s outside the `i31ref` range.
  * @param checkInt
  *   The function that returns its argument when an `Int` slot can hold it, and traps otherwise.
  * @param intOfMagnitude
  *   The function that creates the `Int` of a sign (a `Bool` that holds when the number is negative) and a magnitude
  *   (an `Int32Array` of unsigned 32-bit digits, least significant first).
  * @param intOfInt32
  *   The function that converts an `Int32` to an `Int`.
  * @param intOfInt64
  *   The function that converts an `Int64` to an `Int`.
  */
final case class WasmRuntimeSymbols(
    operators: Map[Str, BlockMemberSymbol],
    unit: ModuleOrObjectSymbol,
    boxedInt: ClassSymbol,
    checkInt: BlockMemberSymbol,
    intOfMagnitude: BlockMemberSymbol,
    intOfInt32: BlockMemberSymbol,
    intOfInt64: BlockMemberSymbol,
)

object WasmRuntimeSymbols:
  /** The name of the runtime function implementing each binary builtin operator. */
  val binaryOperators: Map[Str, Str] = Map(
    "+" -> "plus_impl",
    "-" -> "minus_impl",
    "*" -> "times_impl",
    "/" -> "div_impl",
    "%" -> "mod_impl",
    "===" -> "eq_impl",
    "!==" -> "neq_impl",
    "<" -> "lt_impl",
    "<=" -> "le_impl",
    ">" -> "gt_impl",
    ">=" -> "ge_impl",
  )

  /** The name of the runtime function implementing each unary builtin operator. */
  val unaryOperators: Map[Str, Str] = Map(
    "-" -> "neg_impl",
    "+" -> "pos_impl",
    "!" -> "not_impl",
  )

  /** Finds the definitions of the runtime in its elaborated top-level block `blk`. The runtime is part of the standard
    * library, so a missing definition is an internal error.
    */
  def fromBlock(blk: Term.Blk): WasmRuntimeSymbols =
    val members = ObjBody.extractMembers(blk) match
      case R(members) => members
      case L(errs) => lastWords(errs.map(_.mainMsg).mkString("\n"))
    def member(name: Str): BlockMemberSymbol =
      members.getOrElse(name, lastWords(s"The Wasm runtime does not define member '$name'."))
    def function(name: Str): BlockMemberSymbol =
      val sym = member(name)
      if sym.asTrm.isEmpty then lastWords(s"The Wasm runtime member '$name' is not a function.")
      sym
    val operators = (binaryOperators.valuesIterator ++ unaryOperators.valuesIterator).map(n => n -> function(n)).toMap
    WasmRuntimeSymbols(
      operators,
      unit = member("Unit").asObj.getOrElse(lastWords("The Wasm runtime member 'Unit' is not an object.")),
      boxedInt = member("BoxedInt").asCls.getOrElse(lastWords("The Wasm runtime member 'BoxedInt' is not a class.")),
      checkInt = function("checkInt"),
      intOfMagnitude = function("intOfMagnitude"),
      intOfInt32 = function("intOfInt32"),
      intOfInt64 = function("intOfInt64"),
    )

/** One export namespace, independent of internal WAT scopes and state-local UIDs. */
final class FileExportNames(using State, Elaborator.Ctx):
  private val scope = utils.Scope.empty(utils.Scope.Cfg.default)
  private val names = mutable.Map.empty[(ValueSymbol, Str, Opt[Str] -> Opt[Str]), Str]
  def apply(sym: WasmSymbol, kind: Str, wrap: Opt[Str] -> Opt[Str])(using Raise): Str =
    names.getOrElseUpdate((sym, kind, wrap),
      scope.allocateName(TempSymbol(N, initErasedType = N, wasmName(sym, wrap))))

/** Relocation is deliberately exhaustive over the WASM type algebra. New ABI-bearing type
  * forms must extend this traversal rather than accidentally retaining an exporting index. */
final class TypeRelocation(resolve: TypeIdx => TypeIdx):
  def index(idx: TypeIdx): TypeIdx = resolve(idx)
  def value(ty: ValType): ValType = ty match
    case RefType(idx: TypeIdx, nullable) => RefType(index(idx), nullable)
    case other => other
  def reference(ty: RefType): RefType = ty.heapType match
    case idx: TypeIdx => RefType(index(idx), ty.nullable)
    case _ => ty
  def global(ty: GlobalType): GlobalType = ty.copy(valType = value(ty.valType))
  def body(ty: CompType): CompType = ty match
    case StructType(fields, parents, isFinal) =>
      StructType(fields.map((sym, field) => sym -> field.copy(ty = value(field.ty))), parents.map(index), isFinal)
    case ArrayType(packed: PackedType, mutable) => ArrayType(packed, mutable)
    case ArrayType(elem: ValType, mutable) => ArrayType(value(elem), mutable)
    case FunctionType(SignatureType(params, results)) =>
      FunctionType(params.map(p => p.copy(valtype = value(p.valtype))), results.map(r => r.copy(valtype = value(r.valtype))))
