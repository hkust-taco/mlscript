package hkmc2
package semantics
package ups

import hkmc2.utils.*, shorthands.*
import Elaborator.{Ctx, State, ctx}
import syntax.Tree.{Ident, BoolLit}
import ucs.{TermSynthesizer, safeRef}

/** A compiler-generated binding shared by the matchers in a compilation unit.
  * Lowering gives each unit its own local for each helper that it uses.
  */
final class PatternHelper(name: Str, val definition: Ctx ?=> Term)(using State)
    extends VarSymbol(Ident(name), mut = false):
  erasedType = N

/** The keys for nested matcher calls and the functions that suspend or cache
  * outputs. Each definition is closed and independent of the other helpers.
  */
final class PatternHelpers(using State) extends TermSynthesizer:
  private def symbol(name: Str) = PatternHelper(name, {
    val symbols = ctx.builtins.SymbolModule
    val symbolFor = symbols.`for`.asTrm.getOrElse(lastWords("Expected the builtin Symbol.for method"))
    internalCall(sel(ref(symbols.module), symbolFor), tup(fld(str("mlscript." + name))), "pattern worker key")
  })
  private lazy val whole = symbol("matchPattern")
  private lazy val prefix = symbol("matchPrefix")
  def key(isPrefix: Bool): PatternHelper = if isPrefix then prefix else whole

  // An eager matcher can return any user value. Only this private object
  // denotes failure, and all calls in a compilation unit share it.
  lazy val noStep = PatternHelper("noStep", Term.Rcd(true, Nil))

  /** Wrap an already evaluated input in a nullary function that returns it. */
  lazy val suspendInput = PatternHelper("suspendPatternInput", {
    val input = VarSymbol(Ident("input"), erasedType = N, mut = false)
    Term.erasedLambda(paramList(param(input)), thunk(input.safeRef), N)
  })

  lazy val memoize = PatternHelper("memoizePattern", {
    val compute = VarSymbol(Ident("compute"), erasedType = N, mut = false)
    memoizer(paramList(param(compute)), force(compute.safeRef))
  })

  /** Cache a transformation of a suspended bindings record. The record
    * and the transformation are both evaluated only on the first demand.
    */
  lazy val memoizeTransform = PatternHelper("memoizeTransform", {
    val transform = VarSymbol(Ident("transform"), erasedType = N, mut = false)
    val bindings = VarSymbol(Ident("bindings"), erasedType = N, mut = false)
    // Finish building the bindings before calling the transformation. A
    // thunk around the entire call would keep an extra frame on the stack
    // while the transformation forces the results of recursive matches.
    val call = internalCall(transform.safeRef, tup(fld(force(bindings.safeRef))), "the transform's result")
    memoizer(paramList(param(transform), param(bindings)), call)
  })

  private def memoizer(params: ParamList, computation: Term): Term =
    // A transformation can return any value, including null and a function.
    // Keep the flag separate and set it only after the computation completes.
    val ready = VarSymbol(Ident("ready"), erasedType = S(codegen.ErasedType.Bool), mut = true)
    val value = VarSymbol(Ident("value"), erasedType = N, mut = true)
    val compute = Term.Blk(
      Term.Assgn(value.safeRef, computation) :: Term.Assgn(ready.safeRef, Term.Lit(BoolLit(true))) :: Nil,
      value.safeRef)
    val read = Term.SynthIf(Branch(ready.safeRef, Split.Else(value.safeRef)) ~: Split.Else(compute))
    val body = Term.Blk(
      LetDecl(ready, Nil)(N) :: DefineVar(ready, Term.Lit(BoolLit(false)))(N) ::
      LetDecl(value, Nil)(N) :: DefineVar(value, `null`)(N) :: Nil,
      Term.erasedLambda(paramList(), read, N))
    Term.erasedLambda(params, body, N)
