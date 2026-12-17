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

/** The keys for nested matcher calls and the cache constructor for shared
  * outputs. Each definition is closed and independent of the other helpers.
  */
final class PatternHelpers(using State) extends TermSynthesizer:
  private def symbol(name: Str) = PatternHelper(name, {
    val symbols = ctx.builtins.SymbolModule
    val symbolFor = symbols.`for`.asTrm.getOrElse(lastWords("Expected the builtin Symbol.for method"))
    app(sel(ref(symbols.module), symbolFor), tup(fld(str("mlscript." + name))), "pattern worker key")
  })
  private lazy val whole = symbol("matchPattern")
  private lazy val prefix = symbol("matchPrefix")
  def key(isPrefix: Bool): PatternHelper = if isPrefix then prefix else whole

  lazy val memoize = PatternHelper("memoizePattern", memoizer)

  private def memoizer: Term =
    val computeValue = VarSymbol(Ident("compute"), erasedType = N, mut = false)
    // A transformation can return any value, including null and a function.
    // Keep the flag separate and set it only after the computation completes.
    val ready = VarSymbol(Ident("ready"), erasedType = S(codegen.ErasedType.Bool), mut = true)
    val value = VarSymbol(Ident("value"), erasedType = N, mut = true)
    val compute = Term.Blk(
      Term.Assgn(value.safeRef, force(computeValue.safeRef)) :: Term.Assgn(ready.safeRef, Term.Lit(BoolLit(true))) :: Nil,
      value.safeRef)
    val read = Term.SynthIf(Branch(ready.safeRef, Split.Else(value.safeRef)) ~: Split.Else(compute))
    val body = Term.Blk(
      LetDecl(ready, Nil)(N) :: DefineVar(ready, Term.Lit(BoolLit(false)))(N) ::
      LetDecl(value, Nil)(N) :: DefineVar(value, `null`)(N) :: Nil,
      Term.erasedLambda(paramList(), read, N))
    Term.erasedLambda(paramList(param(computeValue)), body, N)
