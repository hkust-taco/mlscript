# MLscript Language Reference

This document is a best-effort reference for the MLscript programming language
as found in the `hkmc2` branch of this repository,
which is an evolving language that has not stabilized just yet.

---

## Table of Contents

1. [File Format and Test Directives](#1-file-format-and-test-directives)
2. [Comments and Whitespace](#2-comments-and-whitespace)
3. [Literals](#3-literals)
4. [Variables and Bindings](#4-variables-and-bindings)
5. [Functions](#5-functions)
6. [Operators](#6-operators)
7. [Classes and Data Types](#7-classes-and-data-types)
8. [Objects, Modules, and Companions](#8-objects-modules-and-companions)
9. [Records and Tuples](#9-records-and-tuples)
10. [Arrays](#10-arrays)
11. [The Ultimate Conditional Syntax (UCS)](#11-the-ultimate-conditional-syntax-ucs)
12. [Algebraic Effects and Handlers](#12-algebraic-effects-and-handlers)
13. [Context Parameters (Type Classes)](#13-context-parameters-type-classes)
14. [Types and Type Aliases](#14-types-and-type-aliases)
15. [Modules, Imports, and Namespaces](#15-modules-imports-and-namespaces)
16. [Flow Inference and Leading Dot Access](#16-flow-inference-and-leading-dot-access)
17. [Indentation and Block Syntax](#17-indentation-and-block-syntax)
18. [Miscellaneous](#18-miscellaneous)
19. [Built-in Types and Prelude](#19-built-in-types-and-prelude)
20. [Compiler Debugging](#20-compiler-debugging)

---

## 1. File Format and Test Directives

The repository contains two kinds of MLscript files:

* **Compilation files**, in `hkmc2/shared/src/test/mlscript-compile/`, which are compiled to JavaScript `.mls` modules.
* **Diff-test (aka "worksheet") files**, in `hkmc2/shared/src/test/mlscript/`, which contain both source code and *golden test output*.
  Lines beginning with `//│` are compiler output that is updated automatically — not source code.
  Regular `//` comment lines are source code.
  Diff-test blocks are separated by empty lines and tested one after the other.

The latter kind of files supports test-mode directives that control how the tests are run and what output is expected.
These are not part of the language syntax.
They must appear at the start of a block or at the very start of the file
(in which case they apply to the entire file).

Some examples:

| Directive | Meaning |
|---|---|
| `:js` | Run block in JS mode |
| `:wasm` | Run block in WASM mode |
| `:sjs` | Show generated JavaScript code |
| `:wat` | Show generated WebAssembly Text format |
| `:e` | Expect compilation error |
| `:pe` | Expect parse error |
| `:re` | Expect runtime error |
| `:w` | Expect warning |
| `:sjs` | Show generated JavaScript |
| `:pt` | Show parsed tree |
| `:expect <val>` | Assert the result equals `<val>` |
| `:fixme` | Known broken feature |
| `:todo` | Planned but not yet implemented |
| `:silent` | Suppress output |
| `:effectHandlers` | Enable effect handler support |
| `:flow` | Enable flow inference for resolution |
| `:lift` | Enable function and class lifting |

Some of the other available commands are documented in
.github/skills/hkmc2-difftests/references/commands-and-policies.md.

---

## 2. Comments and Whitespace

```mlscript
// This is a regular comment (source code)
```

Block comments begin with `/*` and end with `*/`. They can span lines and nest.
Each `*/` closes the most recent open block comment.

MLscript is **indentation-sensitive**. An indented block creates a continuation of the enclosing expression. Explicit blocks use `{}`. Semicolons `;` sequence *expressions* (not statements) on one line:

```mlscript
1; id(2)
```

Statements are separated by commas `,`,
but commas can be omitted at the end of lines:

```mlscript
let x = 1, x + 1
// same as
let x = 1
x + 1

// Alternative syntax for *local* `let`, also supported:
let x = 1 in
  x + 1
// `x` is not visible after the `in` block
```

---

## 3. Literals

```mlscript
42          // Integer literal
3.14        // Floating-point literal
"hello"     // String literal
true        // Boolean literal
false       // Boolean literal
()          // Unit literal
{}          // Empty record (distinct from Unit)
null        // Null
undefined   // Undefined: an unspecified value (see Runtime Representations)
```

**Fixed-size number literals** apply the class of a fixed-size number type to a numeric literal
(see Runtime Representations):
```mlscript
Int32(42)       // an `Int32`; `Int31`, `Int64`, `Float32`, and `Float64` work the same way
Int32(-1)       // the numeric literal can be negated
Float64(1.5e3)
```
An integer literal must be within the range of its type. A float literal is rounded to the precision
of its type and must not round to an infinity. These classes have private constructors, so they cannot
be applied to anything else, nor instantiated with `new`.
On the JavaScript backend, `Int64` literals are `BigInt`s and the others are numbers;
on the Wasm backend, `Int31` literals are `i31ref`s and the others are unboxed constants.

**String escape sequences:**
```mlscript
"\n"             // newline
"\t"             // tab
"\\"             // backslash
"\""             // double-quote
"\u0068"         // Unicode escape (4 hex digits)
"\u{1F600}"      // Unicode code-point escape (variable length)
```

**Tick-quoted identifiers become string literals:**
```mlscript
'hello         // equivalent to "hello"
r.'fieldName   // field access using symbol literal
```

**Arrays:**
```mlscript
[1, 2, 3]
[1, ...xs, 4]   // spread syntax
```

**Sequences:**
```mlscript
[1, 2, 3]
[1, ..xs, 4]   // "lazy spread" syntax, which builds/analyzes a sequence lazily
```

---

## 4. Variables and Bindings

### Immutable Binding (`let`)

```mlscript
let x = 42
let x = 1 in x + 1       // scoped let
```

`let` creates local definitions:
```mlscript
let x = 1
let y = 2
x + y
```

Multiple bindings under one `let`:
```mlscript
let
  x = 1
  y = 2
```

Lets support shadowing and "compound shadowing":
```mlscript
let x = 1
let x = x + 1   // shadows previous x, can refer to it
let x += 1      // same as above; no mutation is performed
```

### Mutable Value (`mut val`)

```mlscript
mut val x = 42
set x = 100          // assignment
set x += 1           // compound assignment
set x -= 1
set x *= 2
set x /= 2
```

Multiple assignments:
```mlscript
set
  x += 1
  y += 2
```

In JavaScript, `mut val` is implemented through a private backing field.
If the `mut val` is public, its JavaScript generated code uses a getter and setter.
This means the field remain mutable even when its owner is frozen.
To circumvent this (for example, for performance reasons),
`@js.plainField` generates a plain JavaScript data property
without a getter, setter, or private backing field.
It works on constructor fields and fields declared in class or object bodies:

```mlscript
class Counter(@js.plainField mut val value: Int)
let counter = new mut Counter(0) // Note: `new mut`
set counter.value += 1
```

Unlike ordinary `mut val` fields, plain fields become read-only when their receiver
is frozen. Use `new mut` when the field must remain writable.
Overrides must preserve the presence or absence of `@js.plainField` on the inherited field.

### Top-Level Value (`val`)

```mlscript
val x = 42
```

Inside classes/modules, `val` creates accessible fields:
```mlscript
class Foo with
  val x = 1
  mut val y = 2
```

### Local Values Inside Functions

```mlscript
fun foo() =
  val result = compute()
  result + 1
```

### Runtime Representations

Type annotations can require a particular runtime representation, including the unboxed
Wasm types `Int32`, `Int64`, `Float32`, and `Float64`.

A value of an unboxed type can only be used at its own type (see Inferred Runtime Representations).
In particular, the builtin operators, such as `+`, take boxed operands, so `Int32(1) + Int32(2)` is a
compilation error; use the `wasm` instructions of the type instead, as in `wasm.i32.add(Int32(1), Int32(2))`.
Pattern matching uses this to decide statically whether a value of an unboxed type, or a pattern of an
unboxed type, matches, and warns about such redundant matches: `x is Int32` holds exactly when `x` has
type `Int32`, and a value of an unboxed type matches no pattern of another type.
Only a literal pattern of the scrutinee's own unboxed type, as in `x is Int32(42)` where `x` has type `Int32`,
is tested at runtime.

The `value` field of the fixed-size number types converts a number to an `Int`, or a `Num` for
`Float32` and `Float64`: `(x: Int32) => x.value` and `case Int32(v) then v` both produce an `Int`.
On the Wasm backend, `Int` values are 31-bit, so converting an `Int32` or `Int64` outside their range traps,
and converting a `Float32` or `Float64` is not implemented yet.
On the JavaScript backend, converting an `Int64` is inexact beyond 2^53.

The compiler must know when a `value` selection requires this conversion. For example, if `Box` stores
a field named `value`, then `x.value` is a compilation error for `x: Int31 | Box` or `x: Int31 | dyn`,
even with lenient resolution. The same restriction applies to `value` accessed through a wildcard import.

`undefined` denotes an unspecified value of any representation. It can be stored in or passed
to any slot, but reading it back is undefined behavior: the JavaScript backend produces JS
`undefined` (or `()` for a function returning it), while the Wasm backend may produce any value
of the slot's representation, such as zero or a null reference. Compiler-generated placeholders,
such as those left by dead-parameter elimination, rely on this rule. `null` remains an ordinary
value and does not have this freedom to inhabit unboxed representations.

In the IR, `undefined` has type `Nothing`: joining it with another representation leaves that
representation unchanged, and casting the literal leaves it unchanged. This type does not imply
unreachable control flow; evaluating an expression of type `Nothing` can still have effects.

---

## 5. Functions

### Basic Function Definition

```mlscript
fun foo(x) = x + 1
fun add(x, y) = x + y
```

### Multiple Parameter Lists (Curried)

```mlscript
fun add(x)(y) = x + y
add(1)(2)               // = 3
```

### Generic Functions

```mlscript
fun id[A](x: A): A = x
fun map[A, B](f: A -> B)(xs: List[A]): List[B] = ...
```

### Type-Annotated Parameters and Return Types

```mlscript
fun foo(x: Int): Int = x + 1
fun bar(x: Int, y: Str): Bool = x > 0
```

### Optional Parameters

A parameter followed by `?` is optional: callers may omit its argument, which is then `null`.

```mlscript
fun greet(name: Str, greeting?: Str) =
  (if greeting is null then "Hello, " else greeting + ", ") + name
print \ greet("Ana")             // prints: Hello, Ana
print \ greet("Ana", "Hi")       // prints: Hi, Ana
```

The annotation of an optional parameter includes `null`: `greeting?: Str` has type `Str | null`.
The `?` must directly follow the parameter: `y ?` and `y ?: Str` are not optional parameters.

Optional parameters follow required ones.
Function, lambda, and constructor parameters can be optional;
context parameters (`using`) and variadic parameters cannot.

Direct calls must supply every required argument, and no more arguments than the function accepts.
A function that receives extra arguments might ignore them at runtime (unspecified behavior).

### Variadic Parameters

A parameter prefixed with `...` collects any number of arguments into an array.
Parameters may follow it; they receive the last arguments.

```mlscript
fun f(...xs) = xs
f(1, 2, 3)               // = [1, 2, 3]
fun g(x, ...xs, y) = [x, xs, y]
g(1, 2, 3, 4)            // = [1, [2, 3], 4]
g(1, 2)                  // = [1, [], 2]
```

The required parameters take the first and last arguments, the optional parameters take the remaining
ones from left to right, and the variadic parameter collects the rest:

```mlscript
fun h(x, y?, ...xs, z) = [x, y, xs, z]
h(1, 2)                  // = [1, undefined, [], 2]
h(1, 2, 3)               // = [1, 2, [], 3]
h(1, 2, 3, 4, 5)         // = [1, 2, [3, 4], 5]
```

A parameter list has at most one variadic parameter, and the parameters following it must be required.
Class parameters cannot be variadic.

### Droppable Parameters

`drop` marks a parameter that implementations may ignore and may even omit to specify.
In a function type, it lets the functions passed for it leave out that parameter:

```mlscript
fun app(f: (Int, drop Int) -> Int) = f(1, 2)
app(x => x)              // = 1
app((x, i) => x + i)     // = 3
```

A variadic parameter can also be droppable, as in `(Int, drop ...Array[Int]) -> Int`.
Callers of a definition such as `fun first(x, drop y) = x` must still pass the argument of `y`.
Only function and lambda parameters can be droppable.

### Recursive Functions

Functions can make recursive calls:
```mlscript
fun fact(n) =
  if n <= 1 then 1 else n * fact(n - 1)
```

Mutual recursion is permitted among `fun` definitions in the same block
or through method calls.

### Trailing arguments

The `\` keyword, which binds very strongly on the left and very loosely on the right, can be used to provide extra arguments in a call. Representative examples:

```fs
tuple() \ 1 + 1
== tuple(1 + 1)

// Also allowed:
tuple \ 1 + 1
== tuple(1 + 1)

tuple(1, 2) \ 3
== tuple(1, 2, 3)

tuple(1)
  \ 2
== tuple(1, 2)

tuple
  \ 1
  \ 2
 == tuple(1, 2)
```

Operator applications also extend this way: `+(1) \ 2` and `{ + 1 } \ 2` both mean `+(1, 2)`;
`{ a + b } \ c` means `+(a, b, c)`. Parentheses keep the call result separate: `(+ 1) \ 2` calls that result.
The left-precedence of `\` is very high: `a + f \ x` means `a + f(x)`.

### Lambdas

```mlscript
x => x + 1
(x, y) => x + y
() => 42
=> 42                 // also a zero-argument lambda
```

### Underscore lambda shorthand

Each `_` becomes a new anonymous parameter (left to right).

Only a few places can introduce underscore lambdas:
* the RHS of the `\` keyword;
* the RHS of any operator that ends with `>` (except the builtin `>`), in both prefix and infix applications;
* symmetrically, the LHS of any operator that begins with `<` (except the builtins `<` and `<=`)

For example, `%> _ + 1` means `%>(x => x + 1)`. In an explicit call, use `%>(=> _ + 1)` to introduce that lambda.

This means we can write things like
```fs
42 |> _ + 1

_.getKey <|
  let r = result()
  print(r)
  r.field

number
  |> _ + 1
  |> Math.pow(_, 2)
  .toHexString

xs.map \ _ + 1

xs.reduce \ f(_) + _

xs.foldLeft(0) \ getValue(_) + _
==
xs.foldLeft(0, (x, y) => getValue(x) + y)

xs.foldLeft(0) \ getValue(_.key) + _
==
xs.foldLeft(0, (x, y) => getValue(x.key) + y)

f >> g(_) + 1
```

Moreover, `=>` can be used in prefix position, which lets the parameter list be inferred implicitly:

```fs
xs.map(=> _ + 1)

let f =
  => _ + 1
xs.map(f)

// This is admittedly a bit strange-looking, but we quickly get used to it:
let f = => _ + 1 in xs.map(f)
```

An explicit prefix `=>` always creates a lambda. If it contains no `_` placeholders,
the lambda takes zero arguments: `=> new C()` constructs a fresh instance whenever
called. Implicit delimiter positions such as `f \ expr` and `value |> expr` keep
expressions without placeholders eager.

A bare `new C` partially applies a constructor when `C` has a parameter list.
If its only list accepts zero arguments (including an all-optional list), the
compiler warns: write `new C()` to construct the instance, or `=> new C()` for
an explicit zero-argument factory. A class declared without parameter lists
still constructs immediately with `new C`.

### More examples

```fs
xs
  .map \ _ + 1
  .map \ _ * 2

xs
  .map \ x =>
    print(x)
    doThings(x)
  .filter \ _ < 100

xs.groupMapReduce
  \ _.key
  \ _.value
  \ _ + _

getValue(...)
  !> print(_.someField)  // `!>` is Scala's `tap`
  |> _.someOtherField
```

### Function Declarations (without definition)

```mlscript
fun foo: Int -> Int         // declares signature only
declare fun parseInt(str: Str, radix: Int): Int
```

### Function Signatures

A signature written without parameter lists, as in `fun f: (Int, Int) -> Int`, spells out the
parameter lists of `f`: each unparenthesized arrow, including the arrows of its result, is a
parameter list, while a quantifier such as `[A] ->` is not. Parentheses end the lists, and so do
type aliases and other type operators, such as unions:

```mlscript
fun add: (Int, Int) -> Int         // a method with one `(Int, Int)` parameter list
fun curried: Int -> Int -> Int     // two parameter lists, as in `fun curried(x)(y)`
fun adder: Int -> (Int -> Int)     // one parameter list, returning a function
fun binary: ((Int, Int) -> Int)    // no parameter list: `binary` is a function value
fun id: [A] -> A -> A              // a generic method with one parameter list
```

An implementation must write the parameter lists that its signature spells out. Its body can write
them as an immediate function literal: `fun add: (Int, Int) -> Int = (x, y) => x + y` is
`fun add(x, y) = x + y`, and so is `fun add = (x, y) => x + y` following a separate
`fun add: (Int, Int) -> Int`. Curried lambdas, implicit lambdas (`=> _ + _`), and `case` functions
write lists in the same way, and the literal can stand on an indented line of its own or in braces,
as in `fun inc: Int -> Int = { x => x + 1 }`. A parenthesized literal is an ordinary expression,
which writes no list. Any other body is an error unless the function type is parenthesized,
as in `fun adder: (Int -> Int) = ...`, which returns the function value that its body computes.
A split definition can write additional parameter lists as shorthand for returned lambdas.
For example, given `type Unary = Int -> Int`, both `fun f(x) = x` and `fun f = x => x`
implement `fun f: Unary` as a getter. Likewise, after `fun f: Int -> (Int -> Int)`,
`fun f(x)(y) = x + y` means `fun f(x) = y => x + y`. Overrides see one method parameter list.
A `return` in the body of such a definition returns from the application of its last written list.
A result annotation on such a definition, as in `fun f(x)(y): Int = x + y`, declares the result of
that application: the values that the body returns, including those of its `return`s, must have this type.
Without the annotation, the result of the returned function is inferred from its body and is not
checked against the function type that the signature declares, as for any other function value.
A result annotation following written parameter lists is the type of their result:
`fun f(x): Int -> Int` takes one parameter list and returns a function.
A value cannot have parameter lists, so the function type of a `val` must be parenthesized,
as in `val inc: (Int -> Int) = x => x + 1`.
These rules apply under new resolution; the legacy 0.2.x language reads arrows in signatures as
the types of function values.

### Operator Functions

Define a function with a symbolic name:
```mlscript
fun (++) concat(a, b) = a + b
fun (**) pow(a, b) = Math.pow(a, b)
fun (:::) appendAll[A](a, b): A = a + b
```

Use the symbolic name as an infix operator:
```mlscript
"hello" ++ " world"
2 ** 10
```

Operators can also be used as ordinary identifiers:
```mlscript
(++) of "a", "b"
++("a", "b")
+(2, 3)             // = 5
```

Whitespace before the operands are allowed in prefix position, as in `let sum = + (2, 3)`;
on a new line after an expression, it enables [infix continuation](#newline-operator-rules).

Symbolic operator identifiers also support prefix application with one operand,
using the same right precedence as in infix position.
Curly and indented blocks provide a single operand; explicit calls and type arguments retain ordinary call syntax.

A parenthesized infix RHS with multiple expressions supplies multiple arguments: `a op (b, c)` means `op(a, b, c)`.
A single parenthesized expression keeps its grouping, and `a op ()` passes the unit value: `op(a, ())`.
Precedence is unaffected: `1 + (2) * 3` means `1 + (2 * 3)`.
Parentheses cannot sequence expressions, so `(2, 3)` alone and `1 + (2, 3) * 4` are rejected;
use braces for a sequenced operand, as in `1 + ({2, 3})`.

```mlscript
fun (%>) wrap(x) = [x]
let a = %> 1 + 2 * 3 // %>(1 + 2 * 3)
let b = %> foo(1)    // %>(foo(1))
let c = %>
  e                  // %> { e }
```

### Function Application Syntaxes

```mlscript
f(x)             // standard call
f(x, y)          // multi-arg call
f of x, y        // `of` keyword: f(x, y)
f @ x            // `@` operator: left-associative application, f(x)
x |> f           // pipe forward: f(x)
f <| x           // pipe backward: f(x)
x !> f           // tap/tee: f(x) and returns x, ie, `let tmp = x in f(tmp); tmp`
x \f(args)       // receiver syntax: f(x, args)
x f(args)        // "juxtaposition" syntax: f(x, args) – will probably be removed in the future
f(1, 2, a: 3, 4, b: 5)  // named argument (becomes record, as in f(1, 2, 4, {a: 3, b: 5}))
f(using x)       // pass context/implicit argument
```

### `case` — Anonymous Pattern-Matching Function

`case` creates a function that pattern-matches its argument:

```mlscript
case x then x      // identity function: x => x
case { x then x }

case
  Some(v) then v
  None    then 0

val isDefined = case
  Some then true
  None then false

1 |> case x then x    // = 1
```

### Return

```mlscript
fun foo(x) =
  if x do
    return 42
  0
```

`return` is only valid inside function bodies (not at top level or inside lambdas).

```mlscript
fun f =
  print("reachable")
  return
  print("unreachable")
```

---

## 6. Operators

### Standard Operators

```mlscript
+  -  *  /  %       // arithmetic
==  !=  ===  !==    // equality (== is deep structural, === is strict/reference)
<  <=  >  >=        // comparison
&&  ||              // short-circuit boolean (strict boolean inputs)
and  or  not        // boolean keywords
```

Note: `==` is a deep structural equality (compares arrays and class fields recursively), while `===` is JavaScript strict equality.

`a and b` is `true` when both operands are `true`, and `a or b` is `true` when at least one of them is.
Any other value counts as not `true`: `1 or 2` is `false`. Both evaluate their left operand first and
skip the right one when the left one settles the result: `false and f()` and `true or f()` do not call `f`.
`and` binds tighter than `or`, so `a or b and c` means `a or (b and c)`.

The builtin operators are not yet declared as overloaded functions: their results are approximated
from their operands. For example, the sum of two `Int`s is an `Int` (an overflow to `Infinity` is
not detected), and `+` with a `Str` operand is a `Str`. On the Wasm backend, which implements the
operators with dynamically typed runtime functions, their results are treated as unknown values.

### Comma-Operators

Prefix a comma before an operator to apply it to the entire LHS:
```mlscript
2 + 2 ,* 3        // = (2 + 2) * 3 = 12
// or
2 + 2 , * 3
```
This can also be laid out on several lines, where as usual the comma is optional at the end of the line:
```mlscript
2 + 2
* 3
// NOTE: different from
2 + 2
  * 3
```

### Pipe and Application Operators (from Predef)

| Operator | Name | Behavior |
|---|---|---|
| `\|>` | pipe | `x \|> f` = `f(x)` |
| `<\|` | reverse pipe | `f <\| x` = `f(x)` |
| `!>` | tap/tee | `x !> f` = `(f(x); x)` |
| `@` | apply | `f @ x` = `f(x)` |
| `>>` | andThen | `(f >> g)(x)` = `g(f(x))` |
| `<<` | compose | `(f << g)(x)` = `f(g(x))` |
| `\` | passTo | `x \f(a)` = `f(x, a)` |
| `.>` | pipeIntoHi | high-precedence `\|>` |
| `<.` | pipeFromHi | high-precedence `<\|` |

### Newline Operator Rules

At the same indentation, an operator at the start of a line continues the preceding expression when followed by a space,
line break, or curly/indented block. In all other cases, it starts a new prefix expression.
This rule applies uniformly to symbolic operators; indented continuations need no separating space:
```mlscript
2
+2          // separate prefix expression, yielding 2

2
+ 2         // infix continuation, yielding 4

2
  +2        // indented continuation, yielding 4

2
  + 2        // same

2
  + 2
  * 3       // operator split: indented operators at the same level
```

Operator split — operands at the same indent form branches:
```mlscript
if x >
  0 then true
  1 then "gt1"
// means: branches (x > 0) and (x > 1)
```

---

## 7. Classes and Data Types

### Basic Class

```mlscript
class Foo
class Foo()
class Foo(x: Int)
class Foo(x: Int, y: Str)
class Foo[A]
class Foo[A](x: A)
class Foo(x)(y)              // multiple parameter lists
```

### Data Class

`data class` provides structural equality, auto-generated `toString`, and field access:

```mlscript
data class Pair(fst, snd)
data class Some[T](value: T)
```

### Abstract Class

```mlscript
abstract class Option[T]: Some[T] | None
abstract class List[out T]: Cons[T] | Nil
```

Abstract classes can list their subtypes after `:`.

### Class with Body

```mlscript
class Counter with
  mut val count = 0
  fun increment() = set count += 1
  fun get() = count

class Foo(x: Int) with
  val doubled = x * 2
  fun show() = "Foo(" + String(x) + ")"
```

### Field Visibility

```mlscript
class Foo(x)            // x is private (not accessible outside)
class Foo(val x)        // x is a public immutable field
class Foo(mut val x)    // x is a public mutable field
class Foo(x, val y, mut val z)  // mixed
```

### Inheritance

```mlscript
class Bar(y) extends Foo(y * 2)
data class Baz(z) extends Bar(z * 1) with
  fun show() = "Baz"

abstract class Option[T]: Some[T] | None
data class Some[T](value: T) extends Option[T]
object None extends Option[Nothing]
```

Under new resolution, classes, objects, and modules without an explicit parent
inherit Object's declared member interface. Explicit parents and members declared
on the receiver take precedence.

### Class with Multiple Parameter Lists

```mlscript
class Foo(x)(y)
class Foo()(val x)      // auxiliary parameter list for public field
```

### Virtual Methods

```mlscript
abstract class Shape with
  virtual fun area: Num

class Circle(radius: Num) extends Shape with
  fun area = Math.PI * radius * radius
```

An overriding method must preserve argument binding for every call permitted by the inherited
method. Parameter names may change, but corresponding parameters must receive the same arguments,
omitted-argument defaults, and rest slices. A parameter marked `drop` in the inherited contract may
be omitted only when this leaves the other parameters' bindings unchanged. Additional optional
parameters are permitted only when they cannot consume arguments belonging to inherited parameters.
Equal parameter counts alone do not establish compatibility: moving a trailing parameter or changing
where a rest slice begins can change which argument a parameter receives. A member's parameter lists
come from its public signature when it has one (see Function Signatures). An
abstract or `declare`d `fun f: (Int) -> Int` and `fun f(x: Int): Int` both have one, so either can
override the other, while an abstract `fun f: ((Int) -> Int)` has none and holds a function value.

An override must accept the runtime representations of the inherited parameters, and its results
must fit the inherited result representation. Unannotated parameters inherit their representations;
an ordinary member without a result annotation uses the inherited result representation too.
An inherited representation that is itself inferred accounts for the overriding members
(see Inferred Runtime Representations).
An annotated parameter may accept a wider representation on JavaScript. Wasm compiles overrides
with the introducing method's physical signature, so their parameter representations must match.
For the same reason, Wasm also requires an override to keep the introducing method's number of
parameters, rejecting the additional optional parameters that JavaScript permits.
A representation mismatch is a compilation error.

Because overrides inherit these representations, an overridable member (one marked `open`, or an
abstract member) of an `open` or `abstract` class, or of an `open` object, must specify the types
of all its parameters and its result when its compilation unit exposes it, that is, when it can be
reached from the unit's exported definitions. Each type can come from an annotation, a separate
full signature such as `fun f: (Int) -> Int`, or the corresponding part of an overridden member's
signature, which an override inherits unchanged without refining it. Other members need no such
annotations. This exemption includes members of private and local classes that remain unexposed;
an exported function can expose such a class by returning its constructor.
Private members cannot be overridden at all, so marking one `open` causes a warning.

Only functions and values can be overridden. A class, an object or a pattern that a class defines
for its instances cannot be redefined by a subclass, and cannot be given the name of an inherited
function, value or parameter, since the code of the parent class would then run with a definition
that it was not compiled against. A subclass cannot define a function, a value or a parameter
under the name of an inherited class, object or pattern either. Private members and type aliases
are not concerned: a private member is distinct from the members of the same name in other
classes, and a type alias does not exist at run time.

```mlscript
class Base with
  pattern Small = 0 | 1
  fun test(x) = x is Small
class Child extends Base with
  pattern Small = 2             // error: cannot override non-open member 'Small'
```

An object can be extended within its compilation unit. The `open` modifier also permits
external subclasses and direct construction with `new`. A subclass of the enclosing class
cannot replace the object itself.
The compiler rejects `open` on patterns.

### `in` and `out` on type parameters

```mlscript
abstract class List[out T]       // List[A] means List[out A]
abstract class Consumer[in T]    // Consumer[A] means Consumer[in A]
```

A type parameter declared with `out` or `in` gives this meaning to a plain
[type argument](#generic-type-parameters) wherever the class is used as a type.
The declaration places no restriction on the class body, which may use the
parameter both for the values that it accepts and for those that it returns.

### Instantiation

```mlscript
new Foo          // create (static class required)
new Foo()        // with empty args
new Foo(1, 2)    // with args
new mut Foo      // mutable instance (not frozen)
new! c           // dynamic instantiation (class value at runtime)
new Foo(...xs)   // spread args
```

`new mut` creates an unfrozen instance, but writes to non-`mut` `val` fields
require an explicit annotation on each assignment:

```mlscript
class Box(val value)
let box = new mut Box(1)
@unsafe set box.value = 3
```

`@unsafe set` permits the field write
It is an unsafe escape hatch: optimizations may still assume that non-`mut` `val` fields are
immutable, so an update through `@unsafe set` could be missed if the program optimizes away a `val` read.
Use `mut val` for fields whose updates must be observed by ordinary code.

A method (a `fun` member of a class, an object, a module or a pattern) cannot be assigned either:
the compiler binds each use of the method to its definition, so it would not see the assigned
value, and the assignment would fail at run time on a frozen object. `@unsafe set` permits such an
assignment under the same caveats, for example to replace a method of a JavaScript prototype.

```mlscript
class Counter {
  fun next = 1
}
let counter = new mut Counter
set counter.next = 2            // error: cannot assign to method 'next'
@unsafe set Array.prototype.toString = () => "array"
```

---

## 8. Objects, Modules, and Companions

### Singleton Object

```mlscript
object Foo
object Foo extends Bar
object Foo {
  val x = 42
  fun greet() = "Hello!"
}
class Bar(val x: Int) extends Foo // allowed
```

An object declaration defines a class and a singleton instance of it.
The object's class can still be extended further within the same compilation unit.
Only an `open object` allows external subclasses and direct construction with `new Foo`.

The pattern `x is Foo` matches all instances of `Foo`, including instances of subclasses.

The object definition binds its name to the singleton after the parent initializer returns
and before the object's own field initializers run.

On JavaScript, `new!` bypasses the restriction on constructing a sealed object.
With sanity checks enabled in that unit, using `new!` throws an error at runtime.

WebAssembly supports direct construction, including `new C` for a class without
parameters, `new (D.class)(arg)` for a parameterized class, and `new (Default.class)`
for an open object. Using any of these classes as a runtime value, such as storing
`C`, `D.class`, or `Default.class` in a variable, produces a compilation error.

```mlscript
open object Default {
  open fun size: Int = 1
}
class Larger extends Default {
  override fun size = super.size + 1
}
new Default === Default     // false
new Larger().size           // 2
Default.size                // 1
```

### Module

A *module* is like a namespace / companion object:

```mlscript
module Foo with
  val x = 1
  fun f(y) = y + x

module Foo with ...    // module with lazy/deferred body
```

### Companion Pattern

A class and a module can share the same name. The module becomes the companion:

```mlscript
class Stack[A]
module Stack with
  fun empty[A](): Stack[A] = Nil
  data class (::) Cons[A](head: A, tail: Stack[A])
  object Nil
```

Access companion members with `.`:
```mlscript
Stack.empty()
Stack.Cons(1, Stack.Nil)
```

### Module-Typed Parameters and Values

```mlscript
fun f(module m: M) = m.foo()
val v: module M = M
fun f(): module M = M
```

### Extending Modules

Modules cannot extend classes. Objects can extend classes.

---

## 9. Records and Tuples

### Record Literals

```mlscript
{a: 1, b: 2}          // immutable (frozen) record
{mut a: 1, b: 2}      // only a is mutable
mut {a: 1, b: 2}      // mutable record: all its fields are mutable
{}                   // fresh empty immutable record
mut {}               // fresh empty mutable record
(a: 1, b: 2)          // record in parentheses (same thing)
```

Only mutable fields can be assigned. Declare an individual field mutable with `mut a: value`,
or make every field mutable with `mut {...}`. A spread copies the current values of its source's
fields. A copied field does not keep the `mut` of its source: it is mutable only when the
destination is `mut {...}`. The source can also be an instance of a class: the spread copies its
`val` fields and leaves out its getters and methods, which belong to the class.

The compiler rejects an assignment that selects a field of a record through which the field is
not mutable, or a field that a record type does not make mutable. With eager resolution, one such
record or record type among the values that reach the assignment suffices to reject it. Otherwise,
the assignment is only rejected if none of these values has the field mutable or is dynamic. The
`val` fields of classes follow the same rule, and `@unsafe set` permits such an assignment to a
record field too. A record has a field of its own for each field that it copies, so `{...r}`
rejects an assignment to a field that `r` declares `mut`, and `mut {...r}` accepts one to a field
that `r` has read-only. The compiler does not yet reject every assignment to a read-only field:
a record with a read-only field is accepted where a record type requires that field to be
mutable, and an assignment through a computed key is not checked against the record that it
reaches. The JavaScript backend freezes a record without mutable fields, and allocates a
record with both kinds of fields as an unfrozen object. An unchecked assignment to a read-only
field of the latter takes effect at run time, although resolution does not account for the
assigned value.

`{}` denotes an empty record in expression and type positions. It is distinct
from Unit, written `()`. Empty statement bodies such as `do {}` still return Unit.

### Field Access

```mlscript
r.field              // standard field access
r."fieldName"        // string-key field access
r.'fieldName         // tick-quoted field access
r.(expr)             // dynamic field access (expression result as key)
r!field              // dynamic field access using `!` (string "field")
r!("fieldName")      // dynamic field access with string
!(r)                 // accesses `.value` field (legacy BbML syntax)
```

### Record Puns

Short-hand for `field: field`:

```mlscript
(:a)              // equivalent to (a: a)
{:a, :b}          // equivalent to {a: a, b: b}
:x                // in block record context: creates field x: x
```

### Setting Record Fields

```mlscript
set r.field = v
set r."name" = v
```

### Then-Record Syntax

In `if` expressions, `field: value` creates a record:
```mlscript
if true then success: 42             // = {success: 42}
if true then success: 42 else failure: "oops"
```

### Records as Named Arguments

Named arguments compile to record literals:
```mlscript
f(a: 0)              // calls f({a: 0})
f of a: 0, b: 1      // calls f({a: 0, b: 1})
```

With positional and named arguments mixed, positional values are followed by
one record containing the named fields. Expressions still evaluate in source
order, and later occurrences of a named field overwrite earlier ones.
Here `a: expression` is a field value, not a type annotation.

---

## 10. Arrays

```mlscript
[1, 2, 3]            // array literal
mut [1, 2, 3]        // mutable array

xs.[0]               // index access (uses .at() internally)
xs![0]               // dynamic index access
xs.(0)               // dynamic index access
set xs.[0] = v       // index assignment
```

Under new resolution, `xs.[i]` is checked like the array's methods: `xs` must be
an array, and the result has its element type. A dynamic access such as `xs![i]`
is only checked at runtime, and so are operations on its result.

**Spread syntax:**
```mlscript
[1, ..xs, 4]         // lazy spread — xs is expanded in the middle
[..xs]               // all of xs – does not do anything
[...xs]              // JS-style spread (expands into a JS array)
```

**Array methods** (from Predef/Iter):
```mlscript
xs.push(v)
xs.pop()
xs.length
xs.at(i)
xs.concat(ys)
xs.map(f)
xs.filter(f)
xs.forEach(f)
```

**Varargs / rest parameters:**
```mlscript
fun f(...xs) = xs        // xs is an array
fun g(x, ...rest) = rest
f(1, 2, 3)               // xs = [1, 2, 3]
```

See [Variadic Parameters](#variadic-parameters).

Under new resolution, an annotation on a rest parameter describes the whole rest
array. Tuple values support precise zero-based projections such as `xs.0` and
expose `Array[out E]`, where `E` is the union of their element types.
A tuple type spread uses only the source's output bound. For example, the
elements of `[...Array[in Child out Base]]` have type `Base`. The source's
restriction on writes does not apply to the copied elements.

Mutable array literals retain an invariant element type. The resolver collects
element shapes from the initializer and later writes. It checks statically
resolved element reads against all those shapes.
For example,
after `let xs = mut [First(1)]` followed by `xs.push(Second(2))`, resolution
considers both `First` and `Second` when checking `xs.0`, even though the runtime
value at index 0 is still a `First`. Overwriting or removing an element does not
remove its shape from consideration. Resolution does not track individual
positions or the array's length.

An explicit annotation such as `Array[Base]` makes element reads use the members
declared by `Base`. Storing a `Child` that extends `Base` does not permit access
to `Child`-only members through that annotation.

Array callbacks such as `map` receive the element, index, and array. The index and
array parameters are [droppable](#droppable-parameters), so callbacks may take only
the element: `xs.map(x => x + 1)`. `reduce` also passes the accumulator first, and must
be given an initial value: `xs.reduce((acc, x) => acc + x, 0)`. Without one,
JavaScript uses the first element as the initial accumulator, which the declared
signature does not describe.

---

## 11. The Ultimate Conditional Syntax (UCS)

The UCS is MLscript's unified `if`/`while`/`case` expression supporting pattern matching, guards, and multi-way branching. It replaces traditional `match`/`switch` constructs.

### Basic `if` Expression

```mlscript
if condition then expr1 else expr2

// Multiline form:
if condition
then expr1
else expr2

// Indented form:
if condition
  then expr1
  else expr2

// Alternatively:
if condition then
  expr1
else
  expr2
```

### `if` with Pattern Branches (`is`)

Ifs can be *split* in several places, such as:

```mlscript
if x is
  Some(v) then v
  None    then 0
```

With explicit braces:
```mlscript
if x is {
  Some(v) then v
  None    then 0
}
```

Inline:
```mlscript
if x is { Some(v) then v, None then 0 }
```

Alternatively, using `else` (not always possible or desirable):
```mlscript
if x is Some(v) then v else 0
```

When the whole conditional body is a block, operations after it apply to its result:
`if {true then 2, else 3} + 2` is `4`.
Blocks inside a condition follow ordinary expression precedence. Parenthesize the
completed conditional to operate on its result, as in
`(if 2 {+ 2 is 4 then 2, else 3}) + 2`, which is also `4`.

### Multi-Way `if` (Without Scrutinee)

```mlscript
if
  x > 0  then "positive"
  x == 0 then "zero"
  else        "negative"
```

### `and` Guards

```mlscript
if x is
  Some(v) and v > 0 then "positive"
  Some(v) and v < 0 then "negative"
  Some(_)           then "zero"
  None              then "absent"
```

Nested `and` with sub-branching:
```mlscript
if x is
  Some(v) and
    v > 0 then "positive"
    v < 0 then "negative"
    _     then "zero"
  None then "absent"
```

The branches can also stand in braces: `Some(v) and { v > 0 then "positive", v < 0 then "negative" }`.

An `else` belongs to the split at its indentation level. The shared condition before `and`
guards the entire nested split, including its `else`. If the condition fails, matching
continues with the next branch of the outer split. Braces around the nested branches
give the same scope.

```mlscript
fun larger(pair) = if
  pair is [x, y] and
    x > y then x
    else y
  else 'invalid
```

The inner `else` can use `y` because the pair pattern has already matched. The outer
`else` handles inputs such as `[1]` that fail the pattern. Without that outer fallback,
`larger([1])` would raise a match error.

A condition can continue on the following lines. A line that starts with `and` or `or` applies to
the whole condition written before it:

```mlscript
if x is
  Some(v)
    and v > 0
    and v < 10 then "digit"
  else "other"
```

Such a line cannot follow a `then`: it would continue the result of that `then`, so it does not start
another branch, and it is reported as an error. Write branches that share a condition after an `and`
that ends a line, as in the example with `Some(v) and` above.

```mlscript
if x is
  Some(v)
    and v > 0 then "positive"
    and v < 0 then "negative"   // error: this line would continue "positive"
  else "other"
```

See [Keyword Continuations](#keyword-continuations) for the general rule.

### Cross-Scrutinee Matching

```mlscript
if x is
  Left(xv) and y is Left(yv) then xv + yv
  Right(xv) and y is Right(yv) then xv * yv
  None and y is None then 0
```

### `do` Consequent

`do` is like `then` but does not return a value and does not require exhaustiveness; it is used for side effects.
The overall expression continues on the next line:

```mlscript
if x do
  print("executed")

if x is
  Some(0) do set x = None
  Some(v) and v % 2 == 0 do set x = Some(v / 2)
x
```

NOTE: misusing `then` here won't work, as `then` reuqires exhaustiveness:

```mlscript
if x then  // will crash with Match Error when `x` is not true
  print("executed")
```

### `else` Clause

```mlscript
if x is
  Foo then 1
  Bar then 2
  else 3          // default case

// Inline:
fun f(x) = if x is Some(v) then v else 0
```

### Operator Split

Pattern-match on the result of an expression with different operators:

```mlscript
if x >
  0 then "positive"
  1 then "greater than 1"
```

Equivalent to `(x > 0) then ...` and `(x > 1) then ...`.

```mlscript
if (1 + 2)
  * 3 === 12 then 0
  * 4 === 12 then 1
```

A branch can add conditions after its operand, and a last branch `_ then ...` applies when none of the
branches before it does. The expression before the split is evaluated once:

```mlscript
if x
  > 0 and enabled then "positive"
  < 0 and enabled then "negative"
  _ then "other"
```

### `while` Loop with UCS

```mlscript
while condition do
  body

while xs is
  head :: tail do
    process(head)
    set xs = tail
```

### Interleaved `let` in UCS

`let` bindings can be interleaved between branches:

```mlscript
if
  let tp1_n = normalize(tp1)
  tp1_n is Bot then Bot
  let tp2_n = normalize(tp2)
  tp2_n is Bot then Bot
  let m = merge(tp1_n, tp2_n)
  m is Some(tp) then tp
  m is None     then glb(tp1_n, tp2_n)
```

### `case` — Implicit Scrutinee

`case` is like `if ... is ...` but takes its scrutinee as an argument (it creates a function):

```mlscript
fun length = case
  Nil        then 0
  Cons(_, t) then 1 + length(t)

// Equivalent to:
fun length(xs) = if xs is
  Nil        then 0
  Cons(_, t) then 1 + length(t)
```

Inline `case`:
```mlscript
1 |> case x then x + 1
```

### Constructor Patterns

```mlscript
if x is Some(v) then v else 0
if x is Cons(h, t) then h else ...
if x is Pair(fst, snd) then fst + snd
```

Several branches can match the argument of a constructor. They stand in its parentheses, or after `\`:

```mlscript
if x is
  Some(
    0 then "zero"
    n and n > 0 then "positive"
    _ then "negative"
  )
  None then "absent"

if x is
  Some \
    0 then "zero"
    n and n > 0 then "positive"
    _ then "negative"
  None then "absent"
```

In a pattern, `Some \ p` means `Some(p)`, as it does in a call.

### Literal Patterns

```mlscript
if x is
  0     then "zero"
  1     then "one"
  "foo" then "foo string"
  true  then "yes"
  false then "no"
```

### Range Patterns

Both bounds must be literals of the same kind. Integer bounds match only
integers. Decimal bounds match numbers, including integers and fractions.
Character bounds match a single character. Both operators include the lower
bound. `..<` excludes the upper bound and `..=` includes it.
A character is one UTF-16 code unit, as in JavaScript string indexing, unless
a bound lies outside the Basic Multilingual Plane, as an emoji does. Such a
range matches one whole Unicode character.

```mlscript
1.5 is (0 ..< 3)        // false
1.5 is (0.0 ..< 3.0)    // true
1 is (0.0 ..< 3.0)      // true
3.0 is (0.0 ..< 3.0)    // false
1.5 is (0 ..< 3.0)      // error, mixed integer and decimal bounds
"z" is ("a"..="z")      // true
"ab" is ("a"..="z")     // false
"😀" is ("z"..="😀")    // true
```

The same rules apply to `@compile`. For example, `1.5 is @compile (0.0 ..< 3.0)`
succeeds, and `1.5 is @compile (0 ..< 3)` fails.

### Wildcard Pattern

```mlscript
if x is
  Some(v) then v
  _       then 0
```

### Tuple / Array Patterns

```mlscript
if xs is
  []        then 0
  [x]       then x + 1
  [x, y]    then x + y
  [x, y, z] then x + y + z
```

Rest spread in tuple patterns:
```mlscript
if xs is
  [..ys]       then ys          // all elements into ys
  [x, ..ys, z] then x + z       // head, spread, tail
  [..]         then "non-empty"
```

A tuple pattern matches a spread against the entire middle slice, once.
The tuple result contains the leading outputs, the elements of the spread
output, and the trailing outputs. The spread follows the corresponding
tuple expression rules for `...` or `..`. The result can change length.

```mlscript
pattern Duplicate = [x, y] => [x, x, y]
pattern Grow = [0 => 5, ...Duplicate, 9 => 4]
Grow.apply([0, 1, 2, 9])    // [5, 1, 1, 2, 4]
```

The `...` spread requires an iterable result. Here `Total` matches
the middle slice `[1, 2]` and returns the number `3`.

```mlscript
pattern Total = [x, y] => x + y
pattern Broken = [0, ...Total, 9]
Broken.apply([0, 1, 2, 9])    // error, 3 is not iterable
```

The spread `...Total` is ill-typed. If unchecked code tries to spread
`3`, tuple construction throws an error. The matcher cannot recover by
trying another alternative. An enclosing transformation can use a binding
from the middle without constructing the surrounding tuple. This does not
make an ill-typed spread valid.

A recursive spread can check whether a tuple is a palindrome. The empty
tuple and any singleton match immediately. For a longer tuple, `..Palindrome`
matches the middle recursively, then the guard checks that the endpoints
agree. The guard preserves the tuple, so the pattern needs no transformation.

A `..` capture is an iterable, indexable shallow snapshot. Replacing an
element of the source array after the match leaves the capture unchanged.
Objects stored as elements retain their identity. Use `[...middle]` to
obtain an array. The capture need not provide a `materialize()` method.

The JavaScript runtime uses a native slice for short arrays. It converts
large arrays and other iterables to persistent finger trees and shares
structure when slicing a tree. The first snapshot can take linear time.
Removing a fixed number of elements from either end of a tree takes
amortized constant time. With constant-time element comparisons, the
whole palindrome match takes linear time. Using `...` on an array copies
each remaining middle and takes quadratic time.

```mlscript
pattern Palindrome = [] | [_] | MatchingEnds
pattern MatchingEnds = [first, ..Palindrome, last] where first == last

Palindrome.apply([1, 2, 1])    // [1, 2, 1]
[1, 2, 3, 1] is Palindrome    // false
```

The same spread rules apply to `@compile`. For example,
`if [0, 1, 2, 9] is @compile Grow as result then result` produces
`[5, 1, 1, 2, 4]`. The guard in `MatchingEnds` runs on each recursive
match, so `Palindrome` can also be compiled as a whole.

```mlscript
open annotations.{ compile }
pattern CompiledPalindrome = @compile Palindrome

CompiledPalindrome.apply([1, 2, 2, 1])    // [1, 2, 2, 1]
[1, 2, 3, 1] is CompiledPalindrome        // false
```

### Record Patterns

```mlscript
if r is
  { x: a, y: b } then a + b

// Pun syntax:
if r is
  { :x, :y } then x + y

// Nested:
if r is
  { x: { :y, z: t } } then y + t

// String and tick-quoted keys:
if r is { "x": x } then x
if r is { 'x: x } then x
```

With new resolution, a record pattern after a class pattern tests both
the class and its fields. `Item { count: Int }` has the same meaning as
`Item >> { count: Int }`. The field name identifies what to read. Only
the pattern to its right introduces a binding, and a pun supplies that
pattern implicitly.

```mlscript
class Item(val count: Int | Str)
fun test(x) = x is Item { count: Int }
fun number(x) = if x is Item { count: Int as count } then count + 1 else 0
fun field(x) = if x is Item { count: count } then count else 0
fun pun(x) = if x is Item { :count } then count else 0
```

The first test introduces no `count` binding. The second binds an integer.
The last two bind the field's value without testing its type. A binding
keeps the value observed at match time, even if the field later changes.

### Pattern Binding (`as`) and Chaining (`>>`)

In a pattern, `p >> q` matches the result of `p` against `q`. Use `as` to
name the result or unpack a known shape. For example, `Half >> Half as n`
applies `Half` twice and binds the final result to `n`.

With `newResolution` enabled, capitalization distinguishes binding from matching:
`p as name` binds the result of `p` to the lowercase name, even if that name is
already in scope. `p as Name` matches the result of `p` against the uppercase
constructor name; it does not introduce a binding. Constructor names follow the
usual lookup rules, including selective and wildcard imports. An unknown uppercase
name is an error.

```mlscript
fun map(f) = case
  Some(x as n) then Some(f(n))
  None as n    then n

fun foo = case
  Some(Some(a as b) as c) as d then [a, b, c, d]
```

### Conjunction Pattern (`&`)

Matches a value against multiple patterns simultaneously:

```mlscript
if v is A & B then ...      // v must be both A and B

fun suffixes(l) = if l is
  Nil then Cons(Nil, Nil)
  l & (_ :: tl) then l :: suffixes(tl)
```

### Disjunction Pattern (`|`)

A name bound by every alternative denotes one binding after `|`. The
first successful alternative supplies its value. For example, both
alternatives in `[x, _] | [_, x]` match `[1, 2]`, so the first one wins
and `x` is `1`.

Each alternative can use its other bindings in its own `where` guard.
Those names stay local to the alternative. The compiler warns about
unused local bindings. A declared extraction parameter must have a value
on every successful path.

```mlscript
pattern Pick(value) = ([value, right] where value > right) | ([left, value] where value > left)
Pick.apply([1, 2])    // 2
```

Here both alternatives bind `value`, each at a different position.
The first guard can read `right` and the second can read `left`.

To extract both elements, bind the same two names in each alternative.
For a pair of numbers, `StrictlySorted` returns the larger number first.
If the numbers are equal, both guards fail.

```mlscript
pattern StrictlySorted(value, other) =
  ([value, other] where value > other) | ([other, value] where value > other)

StrictlySorted.apply([1, 2])      // [2, 1]
StrictlySorted.apply([2, 1])      // [2, 1]
StrictlySorted.unapply([1, 1])    // MatchFailure(null)
```

Here the extraction parameters `(value, other)` are syntactic sugar for
explicitly extracting `[value, other]` with `=>` on the whole disjunction.
The second alternative matches `[1, 2]` and the first matches `[2, 1]`.
Both bind `value` to `2` and `other` to `1`, so returning the bindings in
declaration order gives `[2, 1]` either way.

```mlscript
pattern StrictlySorted =
  (([value, other] where value > other) | ([other, value] where value > other)) => [value, other]

StrictlySorted.apply([1, 2])      // [2, 1]
StrictlySorted.apply([2, 1])      // [2, 1]
StrictlySorted.unapply([1, 1])    // MatchFailure(null)
```

The first successful alternative supplies the result. Once an alternative
succeeds, the matcher must skip transformations in later alternatives.
Likewise, if an earlier field fails, the matcher must skip transformations
in subsequent fields of that alternative. A transformation can be necessary
to decide a match, for example when a guard tests its output, even if the
guard ultimately fails.

```mlscript
pattern Zero = 0
pattern Choice = [1] | [x => Zero.apply(x)]
Choice.apply([1])    // [1]
Choice.apply([0])    // [0]
if [1] is @compile Choice as result then result    // [1]
```

On `[1]`, evaluating `Zero.apply(1)` would raise a match error. The first
alternative succeeds without that call in both ordinary and compiled matching.

```mlscript
fun foo(x) = x is Pair | Int
// matches if x is either a Pair or an Int

fun foo(x) = x is
  Pair | Int    // same as above, indented
```

### `where` Guard

```mlscript
fun orderedPair(p) = p is
  Pair(a, b) where a <= b

fun foo(p) = p is
  Pair(a, b) where
    let c = a
    a == 0
```

A pattern guard must be **observationally pure**. For the same inputs
and captured values it must give the same answer without observable
side effects. For example, after rewriting the right child of a pair,
a matcher may skip a guard it already tried on the unchanged left child.
Do not rely on how often a guard runs. Put effects that must happen on
success in the selected `then` branch.

A guard on a disjunction checks the bindings of its first successful
alternative. If the guard fails, the whole guarded pattern fails. To let
the next alternative run when a condition fails, put the guard inside
the alternative. Ordinary matching and `@compile` follow the same rule.

```mlscript
[0, 2] is (([x, _] | [_, x]) where x > 0)    // false
0 is ((0 where false) | 0)                   // true
```

### Named Pattern (`is t` Capture)

```mlscript
if id(0) is t then t   // binds result of id(0) to t
```

### `pattern` Definitions

```mlscript
pattern Positive = ((Int as x) where x > 0) => x
pattern OrderedPair = (Pair(a, b) where a < b) => b - a
pattern Bin = | 0 | 1
```

The `=> result` part is the *extractor* — what gets bound when the pattern succeeds:
```mlscript
Pair(1, 2) is OrderedPair >> 1    // true, the result matches 1
```

Patterns with combined constructors:
```mlscript
pattern OrderedPairLike = (Pair(a, b) | [a, b] where a < b) => b - a
```

#### Pattern Signatures

In 0.3.x, a pattern can declare the input it matches and the output of a
successful match with `pattern P: Input -> Output = …`. Resolution uses
`Input` for the value matched by the body and `Output` at uses of the
pattern, including recursive uses and calls to `P.apply`. The annotation
does not insert a runtime test or change which inputs match.

```mlscript
class Directory(val name: Str)
class File(val name: Str)
pattern Path: Array[Str] -> [...Array[Directory], File] =
  | [Str as file] => [File(file)]
  | [Str as dir, "/", ..Path as rest] => [Directory(dir), ..rest]

if ["src", "/", "Main.mls"] is Path([_, file]) then file.name
```

Here the output ends in a `File` after zero or more directories. In the
two-element match, the second position therefore selects `File.name`.

A pattern matches one input. Write `([Int, Str]) -> Str` for a tuple
input. With one extraction parameter, the output describes its value.
With several, it describes their tuple in declaration order.

#### Match Results and Object Identity

For a given input,
[ordinary and compiled matching](#ordinary-and-compiled-matching) must
agree on whether a pattern matches, which alternative succeeds, and the
values of the bindings and the result. This includes the fields of a
record result and the grouping of nested pairs produced by `&`.

The object identity of pattern results is implementation-defined. A matcher
may reuse an input object when its value is unchanged. Two uses of the same
transformation on the same input may also share a result. For example, if
`P` produces a box containing `0`, both boxes in the result of `P & P` must
contain `0`. Programs should not depend on whether the boxes compare equal
by reference or whether mutating one affects the other.

The sign of zero is part of the result. On JavaScript, `0.0` and `-0.0`
compare equal with `===`, but dividing `1` by them gives opposite signs.
A matcher that changes a field from `0.0` to `-0.0` must preserve that
change. A guard that failed on one zero can succeed on the other.

#### When a Pattern Rebuilds Its Result

A constructor, tuple or record pattern returns the matched input when all
its components are known to preserve their inputs. Otherwise it builds a
result from the component outputs. A rebuilt constructor uses the named
class, a rebuilt record has the fields in the pattern, and a rebuilt tuple
follows the [tuple spread rules](#tuple--array-patterns).

The decision belongs to the pattern **where it is defined**. A wildcard
preserves its input. An unconstrained pattern parameter can transform it,
even if a particular caller supplies a wildcard.

```mlscript
pattern Fields(pattern P) = (a: P)
let record = {a: 0, b: 1}

if record is (a: _) as r then r.b            // 1
if record is Fields(_) as r then r           // {a: 0}
if record is @compile Fields(_) as r then r  // {a: 0}
```

The same rule applies to classes. Given a subclass of `Pair` with an extra
field, `Pair(_, _)` retains that field. With the definition
`pattern Parts(pattern P) = Pair(P, _)`, even `Parts(_)` returns a `Pair`
without the extra field. The class and fields are observable regardless
of how the matcher allocates or shares results.

#### When Transformations Run

The expression after `=>` in a pattern must be observationally pure.
Its result must depend only on its inputs and captured values. Programs
cannot rely on effects such as logging or changing a counter, or on the
order in which independent transformations run. Put effects that must
happen on success in the selected `then` branch.

A matcher evaluates a transformation only when it needs its value to
decide a match or supply a requested result or binding. In particular,
it skips transformations in alternatives it never tries. If a later field
fails, the matcher must also skip earlier transformations whose only
purpose was to construct the enclosing result.

```mlscript
pattern Next = (Int as x) => x + 1
pattern PairEndingInZero = [Next, 0]
pattern Small = (Next as n where n < 5)

[1, 2] is PairEndingInZero    // false, no need to compute 1 + 1
5 is Small                   // false, the guard needs 5 + 1
Small.apply(1)               // 2, the guard and the result use the same sum
```

The matcher evaluates a transformation **at most once at each position in
one match**. A guard, aliases and the returned value can all use the same
result. In `[Next, Next]` on `[1, 1]`, the two elements are different
positions even though their values are equal. The matcher may compute
the sum once and share it, or compute it once per element. A new match
or a new recursive step can require a new evaluation.

These rules apply even when a transformation is expensive or can throw.
They apply to both ordinary and compiled matching, including transformations
inside a named pattern such as `Next`.

Ordinary matching does not yet follow these rules for the extraction
arguments of a named pattern. It computes every extraction output before
matching the arguments, even when an argument rejects the match or is `_`.
This behavior is a bug.

#### Applying a Pattern

A pattern definition creates an object. The object's method `apply` uses the pattern as a
partial function: it returns the output of the pattern for a value that matches, and raises
a match error for any other value.

```mlscript
Positive.apply(3)       // 3
Positive.apply(-3)      // match error
OrderedPair.apply(Pair(1, 3))   // 2
```

The result is what `value is P as output` binds to `output`: the transformed value, or the
extraction parameters of the pattern when it declares some (a single one as such, several
ones as a tuple). Every successful alternative must bind each declared extraction parameter.
For example, `pattern Unbound(x) = Int` is an error because the body never binds `x`.

```mlscript
pattern PairLike(x, y) = [x, y] | Pair(x, y)
PairLike.apply(Pair(1, 2))      // [1, 2]
```

For a pattern with pattern parameters, `apply` takes one pattern object per parameter, in
declaration order, before the value. A class is only a pattern in pattern syntax, as in
`x is Nullable(Int)`.

```mlscript
pattern Nullable(pattern T) = null | T
Nullable.apply(Positive, null)  // null
Nullable.apply(Positive, 3)     // 3
```

A pattern cannot be called directly: `Positive(3)` is an error.

The name of a pattern cannot be shared with another definition or declaration of the same
scope, such as a companion module or a function signature.

#### Pattern Types

The name of a pattern is also a type: the type of the values that the pattern matches.
Type checking patterns is not yet implemented, so this is not yet checked or used for resolution.

```mlscript
fun keep(x: Positive): Positive = x
keep(3)                         // 3
fun bad(x: Positive) = x.sign   // error: the type has no member interface
```

#### Pattern Objects

A *pattern object* is an instance of the abstract class `Pattern[A, B]` of the `Runtime`
module, which matches values of type `A` and outputs values of type `B`:

```mlscript
abstract class Pattern[A, B] with
  fun unapply(input: A): MatchResult[B]                 // matches a whole value
  fun unapplyStringPrefix(input: Str): MatchResult[Any] // matches a prefix of a string
  fun apply(input: A): B                                // the output of `unapply`, or a match error
  fun lift: (A -> B)                                    // `apply` as a function value
```

A match result is either `MatchSuccess(output, bindings)` or `MatchFailure(errors)`.
`unapplyStringPrefix` always takes a string, regardless of the whole-value input type `A`.
On success, its output pairs the matched prefix's output with the rest of the string.

The object of a pattern definition **without pattern parameters** is a pattern object. Its
class extends `Pattern`, so these members are members of the object, and the object is
accepted where a `Pattern` is expected:

```mlscript
Positive is Runtime.Pattern          // true
Positive.unapply(3)                  // MatchSuccess(3, null)
fun matches(p: Runtime.Pattern[Int, Int], x: Int) = p.unapply(x) is Runtime.MatchSuccess
matches(Positive, 3)                 // true
```

`apply` is inherited from `Pattern` and reaches `unapply` through its receiver. Like any
method of an object, it loses that receiver when it is taken as a value and passed to other
code. The member `lift` returns a function that keeps the object: write
`xs.map(Positive.lift)`, not `xs.map(Positive.apply)`.

The object of a pattern definition **with pattern parameters** is not a pattern object, and
has neither an `unapply` nor a `lift` member: its methods take the pattern objects of its
pattern parameters first, and `apply` is the one that source code can call. Such a pattern
needs its pattern arguments wherever it is used as a pattern, so `xs is Twice(Twice)` is an
error while `xs is Twice(Twice(Zero))` is accepted.

A pattern parameter holds a pattern object. In `xs is Nullable(P)`, a pattern argument that
names a pattern parameter or a pattern definition without pattern parameters is passed as
that object. For any other pattern argument, such as `0 | 1` or `Twice(Zero)`, the compiler
defines an anonymous subclass of `Pattern` that implements `unapply` and
`unapplyStringPrefix`, and passes an instance of it. The class is defined where the argument
is evaluated, like a written `new Pattern with ...`, so the argument can refer to the
variables in scope there.

The pattern that takes a pattern argument matches it as many times as it needs to, possibly
never: `Nullable(Int as n)` does not match `Int as n` against `null`. A variable that a
pattern argument binds is therefore local to the argument, where its guards can use it. Using
it anywhere else is an error: in the branch of the match, in the conditions that follow the
pattern, in a guard or a transformation around the constructor pattern, or as an extraction
parameter of a pattern definition. A transformation in the argument passes a value out
instead.

```mlscript
x is Nullable((Int as n) where n > 0)                // accepted: the guard is in the argument
if x is Nullable(Int as n) then n else 0             // error: `n` is used outside of the argument
if x is Nullable((Int as n) => n + 1) as m then m    // accepted: `m` is the output of the match
```

The members that a pattern object gets from the compiler, such as `unapply`, `apply` and
`lift`, are methods, which cannot be assigned (see Instantiation).

A class or an object that extends `Pattern` defines pattern objects too. They can be passed
to the method `apply` of a pattern with pattern parameters. In pattern syntax, the name of
such an object keeps its usual meaning (a pattern that matches that object).

```mlscript
object Anything extends Runtime.Pattern[Any, Any] with
  fun unapply(input: Any): Runtime.MatchResult[Any] = Runtime.MatchSuccess(input, null)
  fun unapplyStringPrefix(input: Str): Runtime.MatchResult[Any] = Runtime.MatchFailure(null)
Nullable.apply(Anything, 1)          // 1
```

Limitations:

* Definition lifting does not yet support a pattern defined in a function, a class or an
  object: such a definition is a compilation error where lifting is enabled. Patterns
  defined at the top level or in a module are not affected.
* Function-to-class conversion does not apply to the `Runtime` module, where `lift` creates
  its function: converted code cannot call that function, while unconverted code, such as
  `map`, can.

### String Sequence Patterns

`P ~ Q` matches a string whose beginning matches `P` and whose remainder
matches `Q`. Sequences are built from string literals, character ranges, the
patterns of the `Char` module, and other patterns that match strings.

```mlscript
pattern Digits = Char.Digit ~ (Digits | "")
pattern Version = Digits ~ "." ~ Digits

"1.20" is Version       // true
"1." is Version         // false
1.2 is Version          // false, since 1.2 is not a string
```

A sequence matches when there is some way to cut the string into its parts.
If one choice for an earlier part leaves the later parts stuck, the match
uses another choice.

```mlscript
"ab" is ("a" | "ab") ~ "b"      // true, with "a" then "b"
"abb" is ("a" | "ab") ~ "b"     // true, with "ab" then "b"
```

When several cuts work, the match prefers earlier alternatives. A pattern
that tries to continue before it tries to stop, such as `Name` below, takes
as much of the string as the later parts allow.

```mlscript
pattern Name = Char.Letter ~ (Name | "")
pattern Words = ((Name as first) ~ (Name as second)) => [first, second]
if "abc" is Words as words then words     // ["ab", "c"]
```

The output of a sequence joins the outputs of its parts with `+`. A part can
be bound with `as`, and a transformation can use the bindings.

```mlscript
pattern Setting = ((Name as key) ~ "=" ~ (Digits as value)) => [key, value]
if "width=120" is Setting as pair then pair                             // ["width", "120"]
if "width=120" is (Name ~ ("=" => "") ~ Digits) as joined then joined   // "width120"
```

In a sequence, `Str` and `_` match any string, including the empty one.
`Char.AnyChar` matches one UTF-16 code unit. A supplementary character
such as `😀` occupies two code units.

```mlscript
"ab!" is Str ~ "!"              // true
"ab!" is Char.AnyChar ~ "!"     // false
"a!" is Char.AnyChar ~ "!"      // true
```

Recursive calls at the end of a sequence, as in `Digits` and `Name`, can
use a finite matcher. A recursive call between delimiters needs to return
to its caller to check the closing delimiter. For ordinary matching, the
compiler warns and uses recursive prefix calls when it can establish that
each cycle consumes input before returning to the same definition. This also
applies to mutually recursive definitions. Deep nesting can exhaust the
call stack. An explicit `@compile` requires a finite matcher.

```mlscript
pattern Parens = ("(" ~ Parens ~ ")") | ""
"(())" is Parens              // true
"" is Parens                  // true
"()()" is Parens              // false, these are two adjacent groups
Parens.unapplyStringPrefix("(())()!").output  // ["(())", "()!"]
"(())" is @compile Parens     // compilation error
```

The ordinary matcher also handles sequences containing a `where` guard,
a chained pattern (`>>`), or a named pattern with extraction arguments.
Each part commits to the first prefix it accepts. The match fails when
the rest does not fit, even where another prefix would have worked.
The compiler warns about such a sequence.

```mlscript
"ab" is Name ~ "b"                      // true
"ab" is Name ~ ("b" where true)         // false, with a warning: `Name` takes both letters
```

A transformation inside a sequence cannot install an effect handler or
perform an effect (see [Algebraic Effects and Handlers](#12-algebraic-effects-and-handlers)).
The compiler reports the uses that it can see, including those in the
functions that the transformation calls directly. An effect that reaches the
match in another way is a runtime error.

### Coverage Checking

MLscript checks for exhaustiveness of abstract class hierarchies:

```mlscript
abstract class Term: Abs | App | Var
// Matching on Term must cover Abs, App, Var
```

Missing cases produce compilation errors with `:e`.

### `refined` Keyword in Patterns

```mlscript
if term is refined(Term) and term is
  Abs(_, _) then true
  Var(_)    then false
  App(_, _) then false
```

### Ordinary and Compiled Matching

The compiler can turn a pattern definition into a matcher in two ways.
Both give the same results, within the limits stated under
[Match Results and Object Identity](#match-results-and-object-identity).
They differ in speed.

*Ordinary matching* translates each definition on its own. The matcher of
a definition tries its alternatives one after the other. Where the
definition uses another named pattern, it calls the matcher of that
pattern.

*Compiled matching* generates one matcher for a definition and the named
patterns that it uses. Where it can, it replaces a named pattern with the
definition of that pattern. The matcher then tests each part of the value
once for all the alternatives that ask about it. Compiled matching also
turns a [fixed-point pattern](#fixed-point-patterns) into a loop.

With the new resolver, named patterns use compiled matching by default.
The compiler keeps ordinary matching where compiled matching does not
apply. An example is a definition that uses `>>` outside of a fixed-point
pattern.

A compiled matcher calls the matchers of the named patterns that it does
not replace, as ordinary matching does. These are the patterns defined
as a `>>` chain, as alternatives that include a `>>` chain, or as a
string sequence, the patterns marked `@naiveMatching`, and the patterns
defined in a class or in another file. A pattern of an object or a
module counts as defined in a class when this object or module is itself
defined in a class, in an object or in a function. The matcher calls
such a pattern where it is used without arguments.

```mlscript
pattern Word = "a" ~ "b"
pattern Code = Word >> ("ab" => 1)
pattern Parse = [Code] | Box(Parse)
Parse.apply(Box(["ab"]))    // Box([1])
```

`Code` is a chain, so it uses ordinary matching. `Parse` uses compiled
matching: its matcher handles the box and the tuple, and calls the
matcher of `Code` on the element of the tuple. The same applies
when the element pattern has its own loop. For example, given
`pattern Peel = (Box(x) => x) >> Peel | _`, the matcher for `[Peel]`
calls that loop, which strips zero or more boxes.

A pattern defined in a class belongs to an object, and its definition
can use the fields of that object. The matcher calls the pattern of the
object that the use names.

```mlscript
class Offset(val n: Int) {
  pattern Shift = (Int as x) => x + n
}
let low = Offset(2)
let high = Offset(5)
pattern Shifts = [low.Shift, high.Shift]
Shifts.apply([7, 7])    // [9, 12]
```

`Shifts` uses compiled matching. Its matcher handles the tuple, and
calls `low.Shift` on the first element and `high.Shift` on the second
one.

An object defined in a class exists once for each instance of the class,
so its patterns can use the fields of this instance in the same way. So
does an object or a module defined in an object, since the class of an
object can have subclasses. The patterns of an object defined in a
function can use the variables of the function.

```mlscript
class Scale(val factor: Int) {
  object Unit {
    pattern Times = (Int as x) => x * factor
    pattern ScaleBy(pattern P) = (P as x) => x * factor
    pattern Word = ("a" ~ "b") => factor
  }
}
let double = Scale(2)
pattern Doubled = [double.Unit.Times]
Doubled.apply([7])    // [14]
```

A pattern defined in a class or in another file that is given arguments
keeps ordinary matching by default. Under `@compile`, the matcher uses a
copy of the definition where the copy can read the same fields and
variables as the definition. Where it cannot, the matcher calls the
pattern. Both give the same result.

```mlscript
open annotations.{ compile }
let unit = double.Unit
if [7] is @compile [double.Unit.ScaleBy(Int)] as ys then ys  // [14]
if [7] is @compile [unit.ScaleBy(Int)] as ys then ys         // [14]
```

The first match copies `ScaleBy`, and the copy reads `factor` from
`double`. In the second match, `unit` holds the object but does not show
which `Scale` it belongs to, so the matcher calls `unit.ScaleBy`.

A copy cannot read:

- a field of an instance that the use does not show, as with `unit`
  above;
- a variable of the function call that made the object;
- a private member or a variable of another file;
- a field of an object that the use computes, as in
  `Scale(2).Unit.ScaleBy(Int)`. A call of the pattern computes this
  object once, and a copy would compute it each time it reads a field.

Two kinds of uses need a copy. They are errors when the copy cannot read
one of these values:

- A use whose arguments mention a parameter of the definition around
  it. Given `pattern Pair(pattern P) = [P, unit.ScaleBy(P)]`, the match
  `x is @compile Pair(0)` is an error.
- A named part of a [string sequence](#string-sequence-patterns). A
  sequence has one matcher, which decides how to cut the string among
  all its parts at once, so it needs the definition of each named part.

```mlscript
pattern Tagged = double.Unit.Word ~ "c"
Tagged.apply("abc")              // "2c"
pattern Lost = unit.Word ~ "c"   // error
```

`Tagged` reads `factor` from `double`. `Lost` has no instance of `Scale`
to read it from.

Mark a definition with `@naiveMatching` to use ordinary matching for it.

```mlscript
open annotations.{ naiveMatching }
pattern Unbox = Box(x) => x
@naiveMatching pattern Peel = Unbox >> Peel | _
```

A match such as `x is Peel` calls the ordinary matcher of `Peel` above.
An explicit `x is @compile Peel` asks the compiler to turn that definition
into a loop at this use. In `x is @compile [Peel]`, the compiler generates
a matcher for the tuple, which calls the ordinary matcher of `Peel` on
its element, because `Peel` has a chain among its alternatives. An
explicit `@compile` replaces the other patterns marked `@naiveMatching`
with their definitions.

Place `@compile` on a pattern in a match or on the right-hand side of a
definition to ensure that it is compiled.

```mlscript
open annotations.{ compile }
fun foo(x) = if x is @compile Box then "yes" else "no"
fun foo(x) = if x is @compile 42 then "yes" else "no"
```

A `where` guard can appear inside or outside `@compile`. It runs only
after its pattern succeeds. A guard on a whole disjunction checks the
bindings from the first successful alternative. If it rejects them, the
disjunction does not try a different binding.

```mlscript
fun firstPositive(p) = if p is @compile (([x, _] | [_, x]) where x > 0) then x else false
firstPositive([0, 2])    // false

fun eitherPositive(p) = if p is @compile (([x, _] where x > 0) | ([_, x] where x > 0)) then x else false
eitherPositive([0, 2])   // 2
```

#### Fixed-Point Patterns

A pattern can feed its result back into itself by using its own name
after `>>`. Such a pattern is called a *fixed-point pattern*. It applies
a step again and again, until it reaches a value that the step leaves
alone.

```mlscript
data class Box(value)
pattern Unbox = Box(x) => x
pattern Peel = Unbox >> Peel | _

Peel.apply(Box(Box(3)))    // 3
Peel.apply(3)              // 3
```

`Peel` first tries `Unbox`. If it matches, `Peel` matches its result in
the same way. Once `Unbox` no longer matches, the alternative `_` accepts
the value. So `Peel` removes boxes until none is left.

There are two ways to write a fixed-point pattern. `Step` is the pattern
to repeat, and `Last` stands for the alternatives that finish the match.
`Step as S` is an older spelling of `Step >> S`.

```text
pattern S = Step >> S | Last        zero or more steps
pattern S = Step >> (S | Last)      at least one step
```

In the first form, a value that `Step` does not match goes to `Last`
directly. In the second form, such a value does not match `S`.

`Last` does not have to be `_`. When it rejects the value that the steps
end on, matching goes back to the value before the most recent step and
tries `Last` there, then one step earlier, and so on.

```mlscript
pattern Half = ((Int as n) where n % 2 == 0) => n / 2
pattern Halving = Half >> Halving | ((Int as n) where n > 4)

Halving.apply(20)    // 5: 20 → 10 → 5, and 5 is greater than 4
Halving.apply(12)    // 6: 12 → 6 → 3, but 3 is too small, so back to 6
```

A definition can have several steps, as in `P >> S | Q >> S | Last`. If
`P` matches but the rest of the match then fails, `Q` is tried on the
same value. The single step `(P | Q) >> S` behaves differently. As in any
disjunction, the first alternative that matches wins, so `Q` is never
tried on a value that `P` matches.

The [rules on when transformations run](#when-transformations-run) apply
to each step.

#### Steps That Search Inside a Value

A step often has to find the place to change first. A recursive pattern
can do the search.

```mlscript
data class Lit(value)
data class Add(left, right)

pattern Sum = Add(Lit(a), Lit(b)) => Lit(a + b)
pattern Step = Sum | Add(Step, _) | Add(_, Step)
pattern Simplify = Step >> Simplify | _

Simplify.apply(Add(Add(Lit(1), Lit(2)), Lit(4)))    // Lit(7)
```

`Step` performs one addition. It tries `Sum` on the whole value, then
looks for an addition inside the left operand, then inside the right one.
When it changes an operand, its result is a new `Add` around the changed
operand. `Simplify` repeats `Step` until no addition is left.

**Each step starts at the root of the previous result.** The root is
the outermost object, here the outermost `Add`. At each level, matching
tries the alternatives in the order they are written. A rule
at the root takes priority over a descent that follows it. The difference
shows when a change inside a value makes a rule match around it.

```mlscript
pattern Count = 0 => 1 | 1 => 2 | Box(1) => "won" | Box(Count)
pattern Counting = Count >> Counting | _

Counting.apply(Box(0))    // "won"
```

The first step turns `Box(0)` into `Box(1)`. The second step starts from
the root, where `Box(1) => "won"` matches. It does not continue inside
the box, which would give `Box(2)`.

Swapping the last two alternatives changes the result. The second step
still starts at `Box(1)`, but it tries the descent first. The child can
change to `2`, so the rule for `Box(1)` never runs.

```mlscript
pattern Down = 0 => 1 | 1 => 2 | Box(Down) | Box(1) => "won"
pattern Descend = Down >> Descend | _

Descend.apply(Box(0))    // Box(2)
```

#### Loops, Refocusing and `@unfocused`

A fixed-point pattern can run in three ways. They give the same result.

1. With ordinary matching, each step is a nested call of the matcher. A
   long sequence of steps can exhaust the call stack.
2. Compiled matching generates a loop, which takes any number of steps.
   Each step searches from the root, so in a deep value most steps walk
   down to the place where the step before them made its change.
3. *Refocusing* removes these repeated walks. The loop usually continues
   at the place of the last change. For rules that read the first few
   elements of a list, it first goes back a fixed distance towards the
   root, where another rule may now match.

Refocusing is correct only when the next step is always found at the same
place as a search from the root would find it. This is the case for
`Simplify`, and the compiler refocuses it by default. It is not the case
for `Counting`, because of the rule `Box(1) => "won"`. There the compiler
generates the loop of the second kind and warns that it cannot refocus.
The warning gives the reason and names `@unfocused`, the annotation that
accepts this. Annotations on the definition say what you expect.

* With no annotation, the pattern refocuses when it can, and the compiler
  warns when a step that searches cannot.
* `@unfocused` accepts a search from the root for each step. The pattern
  is compiled in the same way and still refocuses when it can, but the
  compiler does not warn when it cannot.
* `@refocus` makes it an error not to refocus. Use it where the speed
  matters, so that a later edit to the rules cannot silently lose it.
* `@naiveMatching` asks for ordinary matching, with no loop at all.

```mlscript
open annotations.{ refocus, unfocused }
@refocus pattern Simplify = Step >> Simplify | _
@unfocused pattern Counting = Count >> Counting | _
```

These annotations go on a definition, not on a pattern in a match. No
two of them can be combined.

**Conditions for a loop.** A loop that keeps only the latest result
must be able to finish without trying a final alternative on an earlier
value or going back to try a different step. In `Halving`, for example,
keeping only the final value `3` would lose the answer `6`.

To resume the search near the last change, the loop also needs two
guarantees.

* **The next step has the same priority.** Along the part of the path
  the loop skips, a search from the root would make the same choices.
  If a rule on a parent or an earlier alternative in a sibling could
  take precedence, the loop must return far enough to reconsider it.
* **The loop can rebuild the result locally.** At each level it can
  put the changed part back into its surroundings using the information
  saved on the way down. The parts it skips must remain valid.

The compiler uses the following checks to establish these properties.
It generates a loop for a definition `S` that meets the conditions below.
Otherwise `S` keeps ordinary
matching. The compiler warns about this when the step searches, unless
`S` is marked `@unfocused`. It also warns when the body of `S` is marked
`@compile`, with or without `@unfocused`.

* `S` is not defined in a class, in the sense given
  [above](#ordinary-and-compiled-matching), and has no extraction
  parameters. If `S` has pattern parameters, each use of `S` after `>>`
  passes exactly these parameters, in the same order, as in
  `pattern S(pattern P) = Step(P) >> S(P) | _`.
* No final alternative contains `>>`, and `_` can only be the last one.
* The final alternatives accept every value, or reject every value that
  the step matches. A loop keeps only the latest value, so it cannot go
  back to an earlier one in the way that `Halving` does. Ending with `_`
  is the simplest way to accept every value, and a pattern with a
  `where` guard never counts as doing so. `Step >> S | Lit(_)` also
  qualifies, since no step applies to a `Lit`.
* If the final alternatives can fail and there are several steps, no
  two steps match the same value.
* The step and the final alternatives contain no `>>` and no annotation.
  A [pattern that the matcher calls](#ordinary-and-compiled-matching)
  can appear inside them, as `Word` does in a rule
  `Wrap(Word as w) => w`. It cannot be the whole step or a whole final
  alternative.
* Where a pattern with pattern parameters uses itself, it passes its
  parameters on unchanged, or passes arguments that do not mention them.
  `pattern Growing(pattern P) = P | Box(Growing([P]))` does not qualify,
  since each level of the value would need a new version of the pattern.

**Further conditions for refocusing.** A loop refocuses when `S` has a
single step that meets the conditions below, or the conditions at the
end of this section for rules that read several elements of a list.
Several steps,
and two definitions that continue with each other, as in
`pattern A = P >> B | _` and `pattern B = Q >> A | _`, always search from
the root.

* The step is a recursive pattern, or a name for one, with two groups of
  alternatives. The *rules* come first and do not use the step. The
  *recursive alternatives* come after them and apply the step to one
  field, as `Add(Step, _)` does.
* A recursive alternative is a class pattern, or a tuple pattern without
  a spread, in which exactly one argument contains the step. This
  argument is the step itself, as in `Add(Step, _)`, or again a class or
  tuple pattern of this kind, as in `Add([Step], _)`. That alternative
  matches an `Add` whose left operand is a tuple of one element. It
  applies the step to the element, and never to the tuple. The other
  arguments only test their values. They contain no `=>` and no use of
  the step. What the conditions below say about a class and its fields
  also holds for the tuples of a given length and their elements.
* Two recursive alternatives that go into the same field of the same
  class use the same pattern for that field.
  `Add([Step], 1) | Add([Step], 2)` qualifies, and
  `Add([Step], _) | Add([Step, _], _)` does not.
* No rule matches a value in which a recursive alternative can still
  find a step. In `Counting`, `Box(1) => "won"` matches `Box(1)` while
  `Box(Count)` can still change the `1`. In `Simplify`, the rule needs
  both operands to be `Lit`, and no step applies to a `Lit`.
* When two recursive alternatives on the same class go into different
  fields, the earlier one does not depend on the field that the later one
  changes. Its pattern for that field is `_`. Where the later alternative
  applies the step to the field itself, as `Add(_, Step)` does, this
  pattern can also be one that rejects every value that the step
  matches. `Add(Step, _) | Add(_, Step)` is fine, since its first
  alternative accepts any right operand. With the rules `0 => 1` and
  `1 => 2`, `Pair(Step, 1) | Pair(_, Step)` is not: once the right field
  becomes `1`, a search from the root goes back to the left field,
  although the right field can still change.
* Recursive alternatives on different classes never match the same
  object. Those on a class and its subclass can, since an instance of the
  subclass is also an instance of the class. A tuple pattern and a class
  pattern never match the same object when the class is a data class
  that extends no other class. The compiler assumes that they can for
  any other class.

The search can be written once and take the rules as a pattern parameter.
`Step` is then a name for the recursive pattern `Inside(Sum)`, which
meets the conditions above just as the earlier `Step` does.

```mlscript
pattern Inside(pattern Rule) =
  | Rule
  | Add(Inside(Rule), _)
  | Add(_, Inside(Rule))
pattern Step = Inside(Sum)
```

A fixed-point pattern can have pattern parameters of its own. The
compiler does not know which patterns its uses will pass. It checks the
conditions with each parameter standing for a pattern that could match
any value.

```mlscript
data class Wrap(value)
pattern Unwrap(pattern P) = Wrap(P as v) => v | Box(Unwrap(P))
@refocus pattern Run(pattern P) = Unwrap(P) >> Run(P) | _
```

`Run` refocuses. In its step, the rule only matches a `Wrap` and the
recursive alternative only matches a `Box`, whatever `P` is. The
definition below does not refocus, and the compiler warns about it. The
rule of its step is `P` itself, and `P` could match a value in which the
search can still go on, as `Box(1) => "won"` does in `Counting`.

```mlscript
pattern Normalize(pattern P) = Inside(P) >> Normalize(P) | _
```

At a use marked `@compile`, the compiler knows the arguments and checks
the conditions for them. `x is @compile Normalize(Sum)` refocuses, as
`Simplify` does. A use without `@compile` calls the matcher of
`Normalize`, which searches from the root for each step.

Several of these conditions ask whether two patterns can match the same
value. The compiler answers that they cannot when it finds a place where
the two patterns disagree:

* They accept different classes, literals or number ranges. A class and
  its subclass do not count as different.
* Both are patterns on the same class, and their patterns for one of the
  fields disagree.
* Both are tuple patterns without a spread, and they have different
  lengths or their patterns for one of the elements disagree. So
  `Node([0])` and `Node([_, _])` never match the same value.
* Both are record patterns, and their patterns for a field that both
  name disagree.

The compiler looks through named patterns, takes every alternative of
`|` into account, and ignores `where` guards. It does not look into a
pattern parameter, or into a
[pattern that the matcher calls](#ordinary-and-compiled-matching). Each
of these counts as a pattern that could match any value. A rule
`Wrap(Word as w) => w` and a recursive alternative `Box(Step)` still
never match the same value, whatever `Word` is.

When the compiler finds no such place, it assumes that both patterns can
match. It also stops looking after a bounded amount of work, with the
same assumption, which can happen on recursive or very large patterns.

`@refocus` is an error on every definition that does not refocus. This
includes a definition whose step does not search, such as `Peel`.

An explicit `@compile` at a use of a fixed-point pattern goes through the
same checks. It can give the same warnings at the use, unless the
definition is marked `@unfocused`. If the step or a final alternative is
a definition marked `@naiveMatching`, the fixed-point pattern uses
ordinary matching even under `@compile`. A fixed-point pattern defined
in a class or in another file keeps its own matcher, and the compiler
does not check it again at the use.

**Rules that read several elements of a list.** A parser can work on a
`Stack` of tokens. Its rules read the first few elements of the list,
and a recursive alternative skips some elements to continue in the rest
of the list. The step below recognizes one-letter names and sums.

```mlscript
import "./Stack.mls"
open Stack.{ ::, Nil }

data class Id(name)
data class Op(left, op, right)
pattern Expr = Id | Op

pattern Reduce =
  | ((("a" ..= "z") as name) :: rest)           => Id(name) :: rest
  | ((Expr as l) :: "+" :: (Expr as r) :: rest) => Op(l, "+", r) :: rest
  | Expr :: "+" :: Reduce
@refocus pattern Parse = Reduce >> Parse | _

let sum = "a" :: "+" :: "b" :: "+" :: "c" :: Nil
if sum is Parse(e :: Nil) then e
// Op(Op(Id("a"), "+", Id("b")), "+", Id("c"))
```

`Reduce` does not meet the conditions above. Its second rule matches a
list that starts with `Id("a") :: "+" :: Id("b")`, in which the recursive
alternative can still find a step after the first `"+"`. The tokens of
`a + b + c` show the difference. After the step that turns `"b"` into
`Id("b")`, a search from the root finds the sum `a + b` at the start of
the list. A loop that continued at `Id("b")` would go on to `"c"` and
build `b + c` first, which gives `a + (b + c)`.

For a step of this kind, the loop goes back towards the root after each
change and searches from there. The compiler works out from the patterns
how far back a rule could match because of the change. Here the loop
goes back over one use of the recursive alternative, to `Id("a")`. Going
back over two would skip four elements, and no rule reads more than
three. The distance depends only on the patterns, not on the length of
the list.

The compiler refocuses a step in this way when all of the following
hold.

* The recursive alternatives have the form given above. They are all
  patterns on the same data class and continue in the same field of it,
  after one or more objects of the class. `Expr :: "+" :: Reduce`
  continues in the rest of the list after two elements.
* At least one rule comes before the last recursive alternative. Each
  rule before it is a pattern on that class too. Along that field, it
  reads one or more objects and then ends in one of three ways: with
  `_`, with a name, as `rest` above, or with a pattern that matches no
  object of the class, as `Nil` does in `(x :: Nil) => x`. The result of
  the rule can use the name.
* A `where` guard on such a rule reads only names from the other
  fields, such as the operator between two operands. It does not read
  a name for the rest of the list or for the whole input of the rule.
* No two recursive alternatives match the same first element. More
  precisely, their patterns for the other fields of the outermost object
  never all match the same values. A rule between two recursive
  alternatives differs from each earlier one in the same way. For
  example, a rule that starts with `"("` can follow a recursive
  alternative that starts with `Expr`.

The rules after the last recursive alternative can be any patterns. As
in a search from the root, the loop tries them on a value only when no
earlier rule matches it and the search inside it finds no step.

```mlscript
pattern Shorten =
  | (0 :: rest)      => 1 :: rest
  | 7 :: Shorten
  | (7 :: 7 :: rest) => 8 :: rest
@refocus pattern Shortened = Shorten >> Shortened | _

Shortened.apply(7 :: 7 :: 0 :: Nil)    // 8 :: 1 :: Nil
```

The last rule matches the whole list `7 :: 7 :: 0 :: Nil`. It comes
after the recursive alternative, so the `0` changes to `1` first. The
rule then runs on `7 :: 7 :: 1 :: Nil`, in which no other step applies.

With rules after the last recursive alternative, the loop remembers
suffixes on which the entire step failed. Before searching a suffix it
checks a fixed number of recent failures. If it finds the same suffix
there, it skips that search. Suppose the earlier rules do not apply to
the input. With `Int :: Step` followed by `(0 :: rest) => 1 :: rest`, the
loop changes the zeros from right to left. After each change it can skip
`rest`, where it already found no step.

Keeping `rest` alone does not guarantee this saving. Suppose the recursive
alternative is `Int :: Int :: Step` and the last rule is
`(0 :: rest) => rest`. The search tries the step at every other position.
Removing one zero shifts the search onto the positions it skipped. On a
list of *n* zeros followed by *n* ones, remembering only the last search
path makes the loop walk the ones after each removal. Earlier rules can
also take the search past a remembered suffix by reading further into
the list.

On JavaScript, when the loop reaches the end of a search without using
the failures from a previous descent, it starts remembering failed steps
on list cells across searches. It uses a weak set local to the match, so
discarded prefixes can be collected. In the example, the loop learns
both sets of positions in the ones and the total search takes linear
time. WebAssembly keeps only the recent path and can take quadratic time
in this example.

Refocusing avoids restarting every search at the root. It does not
change the number of steps or the cost of each rule.

---

#### Compilation Limits

Some patterns need a very large matcher. The compiler reports an error when
building a matcher takes more work than a fixed limit. It never produces a
partial matcher, and it never switches to another way of matching on its own.
Reaching a limit means that the matcher is too costly to build. The pattern
itself can be fine.

`#config` changes the limits. These are the defaults:

```mlscript
#config(patternSpecializationLimit: 1024, stringPatternStateLimit: 8192)
#config(patternCompilationWorkLimit: 2000000, patternMatcherWorkLimit: 2000000)
```

* `patternSpecializationLimit` bounds the number of different uses of
  parametric patterns that one match expands. A use is a definition together
  with its pattern arguments.
* `stringPatternStateLimit` bounds the number of states in each automaton
  for a [string sequence](#string-sequence-patterns) before minimization.
* `patternCompilationWorkLimit` bounds the work of expanding the patterns
  that one match uses, and the work of building the matcher of one string
  sequence.
* `patternMatcherWorkLimit` bounds the work of generating the matcher of one
  compiled match. A fixed-point pattern shares this budget across its
  step, side and post matchers. This includes estimating how many failed
  searches to check for reuse. That analysis counts each specialization
  of a named pattern once, even when several rules use it.

The work limits count compiler operations. The counts can change as
the compiler evolves. Each match site has its own budget.

A parametric pattern that calls itself with a larger pattern argument each
time would never finish expanding. The compiler reports it on its own,
whatever the limits are:

```mlscript
pattern Duplicate(pattern P) = (P ~ Duplicate(P | P)) | ""
"" is Duplicate("a")        // error, recursive specialization grows the arguments of `Duplicate`
```

The compiler checks for growth across mutually recursive definitions too.
It allows passing parameters unchanged, swapping them and replacing them
with fixed patterns. It rejects wrapping a parameter in a larger pattern
on a recursive cycle, even if simplification would remove the wrapper.

## 12. Algebraic Effects and Handlers

MLscript supports algebraic effects and handlers, enabled with `:effectHandlers` directive.

### Defining Effect Classes

Effect classes declare *operations* that can be performed:

```mlscript
abstract class Effect with
  fun perform(arg: Str): Str

abstract class Generator with
  fun produce(result): ()

class Logger with
  fun info(s: Str): ()
```

### Handling Effects

`handle h = EffectClass with { fun op(args)(k) = ... }` creates a handler `h`. The continuation `k` represents the rest of the computation:

```mlscript
handle h = Effect with
  fun perform(arg)(k) = k(arg)   // resume with arg
h.perform("k")
```

Abandoning the continuation (aborting):
```mlscript
handle h = Effect with
  fun perform(arg)(k) = "b"     // discard continuation
h.perform("t")
```

Invoking continuation multiple times (multi-shot):
```mlscript
handle h = Logger with
  fun info(s)(k) =
    print(s)
    k()
    k()         // call continuation twice
h.info("a")
```

### Handler with Body Scope (`in`)

```mlscript
handle h = Effect with
  fun perform(arg)(k) =
    let v = k(arg)
    result = result + arg
    v
in
  h.perform("1")
  h.perform("2")
  h.perform("3")
```

### Performing Effects

```mlscript
h.perform("hello")
```

### Nested Handlers

```mlscript
handle h1 = Effect with
  fun f(x)(k) = ...
handle h2 = Effect with
  fun f(x)(k) = ...
// h1 and h2 are now in scope
g(h1, h2)
```

### Generators (Example)

```mlscript
abstract class Generator with
  fun produce(result): ()

fun permutations_foreach(l, f) =
  handle gen = Generator with
    fun produce(result)(resume) =
      f(result)
      resume(())
  permutations(gen, l)

permutations_foreach([1, 2, 3], print)
```

### Non-Local Returns

```mlscript
fun foo(x) =
  (() => return 100)()
  print("Bad")         // unreachable
foo()
```

`return` inside a lambda captures the enclosing function's return.

---

## 13. Context Parameters (Type Classes)

MLscript has context parameters (`using`) which enable type-class-style programming.

### Introducing Context Instances (`using ... = ...`)

```mlscript
using Int = 42
using Foo[Int] = new IntFoo()
using Str = "hello"
```

### Functions with Context Parameters

```mlscript
module M with
  fun foo(using Int) = use[Int]
  fun bar(using n: Int): Int = n
  fun baz(using foo: Int, bar: Str) = ...
```

### Named Context Parameters

```mlscript
fun f(using someInt: Int) = someInt
using Int as i = 24
```

### Multiple Context Parameter Lists

```mlscript
fun f(using Int)(using Str) = ...
fun g(x: Int)(using Str) = ...
```

### Summon / `use[T]`

Retrieve the current context instance of type `T`:

```mlscript
fun use[T](using instance: T) = instance  // defined in Predef

using Int = 42
use[Int]                  // = 42
use[Str]                  // error if not in scope
```

### Class Context Parameters

Classes can take context parameters:
```mlscript
class Foo(using Int) with
  fun foo = use[Int]
  fun bar = summon

using Int = 99
Foo                       // creates Foo with context Int = 99
Foo.foo                   // = 99
```

Public context field:
```mlscript
class Foo(using val n: Int)
Foo.n      // = the context Int value
```

### Type Class Example (Monoid)

```mlscript
abstract class Monoid[T] with
  fun combine(a: T, b: T): T
  fun empty: T

object IntAddMonoid extends Monoid[Int] with
  fun combine(a: Int, b: Int): Int = a + b
  fun empty: Int = 0

using Monoid[Int] = IntAddMonoid
```

---

## 14. Types and Type Aliases

### Type Aliases

```mlscript
type Foo = Int
type Pair[A, B] = { fst: A, snd: B }
type Option[A] = Some[A] | None
type Result[A, B] = Ok[A] | Error[B]
```

### Union Types

```mlscript
type Expr = Lit | Add | Sub
abstract class Shape: Circle | Rectangle | Triangle
```

### Intersection/Conjunction in Types

```mlscript
type T = A & B
```

### Type Annotations

```mlscript
let x: Int = 42
fun f(x: Int): Str = String(x)
val v: Option[Int] = Some(1)
```


### Spreads

Argument and array spreads follow the JavaScript iteration protocol:
`value[Symbol.iterator]().next().value`. Arrays, strings, native collections,
and user iterables use the same resolution path. Precise tuple spreads
retain their fixed positions.


### Resolution

The resolution pass of the compiler finds targets for names, members, and calls, and catches some obvious mistakes.
It does so by taking into account the declared types of values and parameters
and by tracking the flow of values through the current compilation unit,
stopping at the unit's exposed public interface (to support separate and scalable compilation).
This pass is mandatory and affects the program's runtime behavior,
unlike type checking, which is optional.

**Resolution is a best-effort process, not a replacement for type checking.**
Successful resolution does not establish type safety, even in strict mode.
Type checking is meant to run as a later pass, but is not yet implemented.

Resolution is "loose" and "lenient" by default: while it rejects unresolved references,
it allows references that are ambiguous (see: loose) and uncertain (see: lenient).
Optionally, one can enable
* **strict** resolution, under which all references must be resolved to exactly one source target.
  For example, `(xs: (List | Str)) => xs.length` is rejected:
  while `List` and `Str` both have a `length` member,
  and while that member could be selected dynamically under, eg, JS compilation,
  the two members are unrelated, so the access could not be compiled directly
  with more static backends like WASM.
  On the other hand, `(xs: (Cons | Nil)) => xs.length` works,
  provided that `Cons` and `Nil` are both subtypes of a common abstract class `List` that declares `length`.
* **eager** resolution: unlike lenient resolution, it does not discard receiver shapes that do not have the selected member.
  This moves resolution a bit closer to type checking, but still does not guarantee type safety.
  Resolution is lenient by default because it is quite approximate,
  so it will often get spurious candidate receivers that are only present due to its approximate tracking of flow.

Strict resolution is currently required by backends like WASM,
although smarter compilation strategies could allow more lenient resolution in the future
(an ambiguous selection can often be compiled into a match with unambiguous selections in its branches).

`@annotations.jsSymbol(path)` gives a public method a source name for the JavaScript property
key denoted by `path`. The path must consist of modules and immutable `val`s,
and end in a `val` annotated with `@annotations.fresh`. This marker is a contract
that the val owns a unique symbol; the resolver does not prove freshness.

```mlscript
module Keys {
  @fresh val read = Symbol("read")
}
class Reader {
  @jsSymbol(Keys.read) fun read() = 42
}
```

The method is stored at `Keys.read`, and both `reader.read()` and
`reader.(Keys.read)()` select that property. An override must retain both the
inherited source name and the same key. Giving an inherited key a different
source name is a collision, as is defining two methods with the same key in one
class. Distinct receiver paths are significant for fresh instance fields.

Currently, selecting a member on an escaped instance is unsupported when the
caller cannot access its local key: the compiler needs a runtime witness for
that particular key. Resolution diagnoses such accesses at the use site before
constructing a reference to the unavailable key. Closures that capture the key
remain valid, as do keys available through an imported file, including its
private file-level vals. The key must not be hoisted and shared between factory
invocations. `slop/JsSymbol.mls` records these cases.

A key path that accesses a private member of a class or module in another file
is rejected at the selection site. Such members use private accessor symbols
local to their defining file; they do not use the file-level private export ABI.

Compilation files check that their exposed functions and values do not make a closed-world assumption. A public `fun read(x) = x.a` needs an interface for
`x` even if local callers all provide `{a: 1}`. A private helper can use local
inference, but returning it or storing it in an exposed record or tuple makes its
interface subject to the same check. Callable result annotations provide the
declared parameter interface when checking returned functions.

Every type named in an exposed annotation exposes its public instance operations,
including inherited methods and writes to mutable fields. For example,
`fun make(): Cell` exposes those operations on `Cell`. Both `Box[Cell]` and
`Phantom[Cell]` expose `Cell`, even if `Phantom` never uses its type parameter.
The same rule follows type aliases and the parameter and result types of functions.
For example, when `Reader[T] = T -> Str` and `Box[T]` is generic, `Reader[Box]`
exposes `Box` and admits unknown values for its contents wherever it occurs in
an exposed signature. Writing `Reader[Box[Item]]` specifies the contents.
In a local expression such as `Box(item) as Box`, the contents are inferred from `item`.
The annotation of a value that escapes is exposed too, even when it is written on a private
definition: if `private fun reader(): Box -> Str` is returned by an exported function with
no result annotation, clients can call the result with boxes of unknown contents.
An omitted type argument can also expose an inferred value. For example, if the body of
`fun callbacks(): Box` supplies a function as the box's contents, that function
must also accept external calls.

An exposed operation admits calls or writes to every implementation that overrides
it. An unannotated member also exposes the values its implementations return or
store, including values supplied to a field through a constructor argument or a later write.
Every override must handle the parameter types and arguments its base admits,
even in a private hierarchy. If `Base.read(x)` leaves `x` unannotated, both
`new Base().read(null)` and `p.read(null)` with `p: Base` supply `null` to
the corresponding parameter in the base and every override.
An override that omits a parameter or mutable field annotation inherits the
base member's type for that input. For example, if `Middle[T]` overrides
`Slot[T].item: T` without repeating the annotation, a write through `Middle[Int]`
uses `Int`, and an override of `Middle[Argument]` inherits `Argument`.
If no declaration in the field's override chain supplies a type, writes through
it reach the overriding field even in a private hierarchy. Each field keeps its
own initializer.
If the base parameter has type `Box[Item]` and the override writes `x: Box`,
the overriding body must handle unknown contents even when all local calls
supply boxes of `Item`. Writing `x: Box[Item]` gives the body access to `Item`.

Generic parameters remain opaque regardless of strict mode, visibility, or local
callers. For example, `private fun read[A](x: A) = x.a` is invalid because `A`
does not supply member `a`, even when every call supplies a record with that field.
Explicit and inferred type arguments still substitute into result interfaces:
an identity function with parameter and result type `A` preserves its caller's type.

### Dynamic Values

JavaScript imports (including package imports), `globalThis`, and explicit dynamic
selection or instantiation introduce dynamic values. Ordinary selections and
calls on those values are checked at runtime and produce dynamic values.
Use `value as dyn` for an explicit dynamic result or `fun useValue(x: dyn)`
for a dynamic parameter. Type aliases can also denote `dyn`; dynamic construction
uses `new!`.

These rules apply in both strict and non-strict resolution. A value whose interface
is unknown is not automatically dynamic. If inference includes both a dynamic
candidate and a known candidate with an invalid operation, the known error is
still reported. Dynamic values also do not remove the need for an unambiguous
class or type identity in constructor patterns, class projections, or type references.

### Inferred Runtime Representations

Compilation chooses a runtime *representation* for each slot that holds values: parameters,
results, fields, and variables. On the JavaScript backend, all values share one representation,
so representations mostly matter on the Wasm backend, where an `Int32` is an unboxed `i32` and
a class instance is a reference to the class's struct. A type annotation determines the
representation of its slot. With new resolution (`#lang(0.3.x)`), an unannotated slot takes the
representation of the values that resolution observes flowing into it:

```mlscript
private fun roundtrip(value) = value  // `value` and the result are represented as `Int32`
roundtrip(wasm.i32.const(42))
```

A value is converted to the representation of each slot it flows into. Converting between
unrelated representations is a compilation error, whether the slot's representation is declared
or inferred, and so is a slot whose values have no common representation. This also rejects
programs whose only problem is a misleading annotation, which the JavaScript backend would run:

```mlscript
class Tree
class App(callee: Tree, argument: Tree)
fun mk(t: Tree) = App(t, 1 :: Nil)  // error: a list is used at the representation of `Tree`

let value = wasm.i32.const(1)
set value = wasm.i64.const(2)       // error: `Int32` and `Int64` have no common representation
```

Compilation files check their exported interfaces to allow for arbitrary calls from
unknown compilation units (see [Resolution](#resolution)).
(Worksheet blocks perform this exposure check for their public definitions only with
`#lang(strictResolution: true)`.)
Unannotated parameters exposed by these checks are made to admit unknown (boxed) inputs.
So, a file exporting `fun foo(x) = x` and also containing the code `(n: Int32) => foo(n)`
fails to compile, as `x` is inferred to have an unknown representation.

Worksheet blocks are compiled one after the other, and the representations inferred for a block
are final once it is compiled. Later blocks must use earlier definitions and `let` variables
with their established representations; new uses cannot widen them.

A mutable field holds its initializer and then the values assigned to it, through any receiver that
can be an instance of its class, so an unannotated mutable field takes the representation of all of
them. Other compilation units can assign values to the mutable fields that a compilation unit
exposes, so an unannotated exposed mutable field also admits unknown inputs, like the unannotated
parameter of an exposed function. Declaring its type restricts them:

```mlscript
private class Cell(mut val value)  // `value` is represented as `Int32`
private fun reset(cell) = set cell.value = wasm.i32.const(0)
reset(Cell(wasm.i32.const(1)))

class Counter(mut val count)       // `count` is exposed, so it has an unknown representation
class Tally(mut val count: Int)    // `count` is represented as `Int`
```

Mutable record fields (see Record Literals) can be assigned too, but cannot declare their types:
when exposed, they take the unknown representation. Through a record type declaring a mutable
field, the values it describes can be assigned values of that field's input type, which their own
fields therefore admit. Exposing a record also exposes values stored by assignments, including
through fields copied by a mutable spread: those values can be read by clients just like initializers.

Overrides inherit the representations of the members they override (see Virtual Methods), so an
unannotated member with none to inherit takes the representations of its whole override family.
Its result takes the representation of what the members overriding it return, as calls resolved to
it can dispatch to them: an annotated override contributes its declared result, and an unannotated
one the values that it returns. Each of its parameters takes the representation of the arguments
passed to the unannotated parameters overriding it, which inherit that representation. An annotated
overriding parameter keeps its own representation, which must still accept the inherited one.

```mlscript
private class Visitor() with
  open fun visit(node) = ()       // the result holds `()` and integers: unknown representation
private class Counter() extends Visitor() with
  override fun visit(node) = 1
```

Annotating the overridden member fixes its representations, which its overrides must then fit.

### Generic Type Parameters

A class parameter can give a default for a plain argument in a type expression.

```mlscript
class Container[out A]     // Container[T] means Container[out T]
class Consumer[in A]       // Consumer[T] means Consumer[in T]
class Ref[A]               // Ref[T] means Ref[in T out T]
```

Bounded type parameters:
```mlscript
fun f[A <: Num](x: A): A = x
```

Under new resolution, supplying a type argument affects both inputs and outputs.
For an invariant `Array[A]`, supplying `Int` means that lower bounds of `A` are
checked against `Int`, and upper bounds must accept `Int`. Passing an ordinary
integer value to `x: A` instead contributes only a lower bound; it does not fix
all uses of `A` to `Int`.

A type argument has two parts. Its input is the type of the values that the
program can pass in through the type, such as the values written to a mutable
field. Its output is the type of the values that the program gets out of it:

| Argument | Input | Output |
| --- | --- | --- |
| `S` | `S` | `S` |
| `in T` | `T` | `Any` |
| `out U` | `Nothing` | `U` |
| `in T out U` | `T` | `U` |
| `in out T` | `T` | `T` |

The first row applies to a type parameter declared without `in` or `out`.
For a parameter declared with `out`, a plain argument `S` means `out S`, and
for a parameter declared with `in` it means `in S`. An argument written with
`in` or `out` means what it says whatever the declaration: `in S out T` always
has the input `S` and the output `T`, and `in out T` is short for `in T out T`.
Printed types use `in out T` where a plain `T` would mean `in T` or `out T`.
The bounds of the type parameter apply to both parts of its argument.
The compiler does not check how the class uses a parameter declared with `in`
or `out`. In particular, the following class is valid.

```mlscript
class Box[out A](mut val value: A)
fun read(b: Box[Int]) = b.value
fun put(b: Box[in Int out Num]) = set b.value = 2
let box = new Box[Int](1)
put(box)
read(box)
```

Inside `read`, the annotation means `Box[out Int]`. Its input is `Nothing`,
so even writing `2` through `b` would be an error. Inside `put`, the input is
`Int` and the output is `Num`. The constructor expression `new Box[Int](1)`
specializes the constructor with `Int`, giving the result the exact type
`Box[in out Int]`. Both functions accept that instance.

A construction that leaves the type argument out, such as `Box(1)` or
`new Box(1)`, lets the logic-subtyping checker infer it. The checker infers one
type for the contents of that box, which is both the input and the output of the
argument. This type includes every value that the program stores in the box:
the `1` of the construction, and each value written later through any reference
to the same box. Writing a string to the box is therefore accepted, unless some
part of the program reads the contents as an `Int`. Each construction has its own
inferred type, and so does each call of a function whose result type is written
with a plain argument, such as `Box[A]`. A function whose result type is written
with `out` alone promises only what the program can read from the result.

A member of a class mentions the type parameters of the class. A use of the
member replaces each parameter with one of the two parts of its argument, which
the polarity of the position selects. A position is positive where the member
gives values to the program, as in its result, and negative where the member
takes values from the program, as in its parameters. The output replaces a type
parameter in a positive position, and the input replaces it in a negative one.
The parameter types of a function and the input of a type argument have the
opposite polarity of the type that contains them. Its result type and the output
of a type argument have the same polarity. A plain argument of a parameter declared
without `in` or `out` is both an input and an output, so each of its two parts
is replaced separately. For example, on a receiver of type
`Receiver[in Child out Base]`, a method parameter of type `Ref[T]` has the type
`Ref[in Base out Child]`.

Each explicit generic parameter is instantiated once at the expression that
specializes or invokes its definition: `f[T]`, a by-name reference/selection, or
otherwise the first term application. Stored specializations and later curried
argument lists share that instantiation. A by-name reference invokes its body even
without parentheses, so later uses of its result share any state it created.
An ordinary reference to a function with parameter lists can retain its generic
scheme until specialization or invocation.

Missing parameter/result annotations use inference. Omitted generic arguments
likewise count as inference holes rather than anonymous generic parameters; written
parts continue to restrict the interface. Currently an omitted argument inside a
shared annotation or alias can mix inferred types from different callers. These
annotations therefore do not always preserve the precision of a wholly unannotated
parameter. Concrete type-mismatch diagnostics are also incomplete during the
new-resolution migration.

Type-argument inference approximates a union in an expected type by propagating
constraints into every component. An intersection in an actual type contributes
each component separately: `L1 & L2 <: R` installs both `L1 <: R` and `L2 <: R`.
Resolution uses these approximations to collect member targets without searching
alternative constraint sets. Ordinary member
lookup still combines the fields of record intersections.

A call through an intersection of function types uses the components whose parameter
lists accept its number of arguments, and has the results of these components only.
With `f: (() -> Int) & (Int -> Str)`, `f()` has the members of `Int` and `f(1)` those
of `Str`. Components that accept the same number of arguments all contribute their
results, whatever the types of the arguments. A spread of unknown length selects every
component that some length fits. A call that no component accepts is an error, and
each alternative of a union must accept the call by itself.

### Structural Record Types

```mlscript
type Point = { x: Num, y: Num }
type CursorView = { mut position: in Int out (Int | Str), label: Str }
```

`CursorView` accepts an `Int` on writes to `position` and exposes `Int | Str` on reads.
Its `label` field supplies a read-only `Str`.

As in function signatures, a field type that spells out parameter lists declares a method:
`{ next: () -> Int }` has a method `next` with an empty parameter list, whereas
`{ next: (() -> Int) }` has a field holding a function value. A mutable field cannot be a method,
so its function type must be parenthesized, as in `{ mut f: (Int -> Int) }`.
With `#config(funcToCls: true)`, selecting a structural method such as `next` is a compilation
error when the receiver could supply either a class method or a field holding a function.
Function-to-class conversion calls these two implementations differently.
A mutable record field can use the same forms as a type argument. A plain `T` supplies both bounds,
`in S` has the output bound `Any`, and `out T` has the input bound `Nothing`.
For `type Cell[A] = mut { f: A }`, `Cell[in S out T]` is equivalent to `mut { f: in S out T }`.
An immutable `{ f: U }` has only a read interface.

Field outputs are covariant and field inputs are contravariant. Thus `mut { f: S } <: mut { f: T }`
contributes both `S <: T` for reads and `T <: S` for writes. Substitution interprets the two
positions separately. Enclosing negative positions reverse polarity, as for function inputs.
Intersecting record interfaces intersects their shared fields' output types and unions their
input types. Assigning a callback constrains it against the input type independently of reads.

New resolution propagates these constraints for type-argument inference and callback checking.
It does not perform complete structural subtyping checks; InvalML does not yet support record types.

With new resolution, a record following a base type refines that type's fields.
A plain field such as `position: Int` must name a public member of the base type.
A field written with `val`, `mut` or `fun` can also add a member that the base type does not declare.

```mlscript
open class Buffer(mut val position: Int)
type Labeled = Buffer { mut position: in 1 out Int, val label: Str }
```

The logic-subtyping checker combines the field bounds with those of the base,
including inherited fields after projecting the base's type arguments. A write
through either view must satisfy both read bounds. For example, the base
permits any `Int` in `position`, so changing the refinement's read bound to
`1` would be unsound. A refinement cannot make a declared immutable field
writable. An unannotated mutable field has one inferred storage type per
construction, shared by the instance's methods and its field accesses.

Under new resolution, recursive type aliases must be guarded: every recursive
cycle must pass through a record, tuple, function arrow, or nominal type.
`type Loop = Loop` and `type Choice[A] = A | Choice[A]` are rejected, even when
unused. Alias applications follow the guards in the alias body: a wrapper defined
as `type Wrap[A] = {next: A}` permits `type Loop = Wrap[Loop]`.

Recursive structural types must also have a finite graph representation of their
unfolding. The current check conservatively rejects constructor-bearing cycles
between used type parameters, after alias and union/intersection normalization.
For example:

```mlscript
type Chain[A] = {value: A, next: Chain[A]}
type Reset[A] = {value: A, next: Reset[Array[Int]]}
type Saturating[A] = {value: A, next: Saturating[A | Int]}
type Growing[A] = {value: A, next: Growing[Array[A]]}
```

The first three are supported. `Growing[Int]` would expose `Int`, `Array[Int]`,
`Array[Array[Int]]`, and so on, and is rejected. The check also rejects some finite
types whose regularity depends on variance or relationships between recursive
arguments. Its diagnostic indicates a limitation of the current check.

### Function Types

```mlscript
type Transformer[A, B] = A -> B
type BinOp[A] = (A, A) -> A
type Callback = (Int, Int?) -> Int              // optional parameter
type Labeled = (x: Int, y?: Int) -> Int         // named parameters
type Step = (Int, drop Int) -> Int              // droppable parameter
type Join = (Str, ...Array[Str], Str) -> Str    // variadic parameter
```

Function type parameters follow the rules of
[optional](#optional-parameters), [variadic](#variadic-parameters), and [droppable](#droppable-parameters)
function parameters. Parameter names in function types are labels only: they do not affect compatibility.

A function passed where a function type is expected must accept the arguments that the type passes:
- it may leave out trailing droppable parameters, including a droppable variadic parameter,
  but no other parameters;
- it may not require an argument that the type marks as optional;
- its additional parameters must be optional, and are then `undefined`;
- it may collect several arguments in a variadic parameter.

```mlscript
fun app(f: (Int, Int?) -> Int) = f(1)
app((x, y?) => x)        // ok
app((x, y) => x)         // error: `y` is required, but its argument may be omitted
app(x => x)              // error: the optional parameter is not droppable
```

A separate signature, as in `fun f: (Int, Int?) -> Int` followed by `fun f(x, y?) = x`,
spells out the method parameter lists (see Function Signatures). The implementation must bind
arguments compatibly with those lists under the same positional rules as a method override.

### `forall` (Universal Quantification)

```mlscript
fun id: forall 'a: 'a -> 'a
```

### `declare` Types and Classes

Declare external (JavaScript) types without providing an implementation:

```mlscript
declare type Any
declare type Nothing
declare class Error
declare class Array[T]
declare module Math with
  fun abs: Num -> Num
  val PI: Num
declare fun parseInt(str: Str, radix: Int): Int
```

---

## 15. Modules, Imports, and Namespaces

### Importing Names

`import` takes a selector. An identifier at its root refers to a name in scope.
A string at its root loads a file or host module. In either case, the same rules
govern member selection, aliases, wildcards, and exclusions. For example, these
two statements together

```mlscript
import "./Option.mls" as Opt
import Opt.{ Some as Wrap, None }
```

give `Wrap` and `None` the same meanings as this single statement, which keeps
the intermediate module out of scope.

```mlscript
import "./Option.mls".{ Some as Wrap, None }
```

A file import must occur at the top level. It loads one module even for an empty
group or a group with several members. An MLscript file supplies the definition
named after the file. A bare file import binds it under that name.

```mlscript
import "./Option.mls"
import "./Stack.mls"
import "../../mlscript-compile/Iter.mls"
```

For a JavaScript module, the root denotes its default export if present, even
when that value is `null` or `undefined`. Without a default, the root denotes the
module namespace. Append `/*` inside the path to request the namespace explicitly.

```mlscript
import "./Foo.js".{ greet as hello }
import "./Foo.js/*".{ greet as namedGreeting }
```

If `Foo.js` exports both a default object and a named `greet`, `hello` selects
the object's `greet` and `namedGreeting` selects the named export. Each selection
uses ordinary member lookup on its receiver. An absent member of the default
object does not trigger a second lookup in the namespace.

### Selecting Members

For compatibility, `open` is a synonym for `import` in selector statements.
The examples below also work with `import`. The declaration modifier in
`open class` and the expression syntax `Stack.{ ... }` have separate meanings.

```mlscript
open Option.{ * }
open Stack.{ Cons, Nil }           // selective import
open Iter.{ * }                    // import all members

Stack.{ print(Nil) }               // local import
type AnyList =
  Stack.{ Cons | Nil }
```

Selective imports accept dotted paths and nested groups. Each selected leaf becomes
a binding in the enclosing scope; intermediate path segments do not introduce bindings:

```mlscript
open Foo.Bar.c                    // import c
open Foo.Bar.{ c, d }             // import c and d
open Foo.{ a, b, Bar.{ c, d } }    // import a, b, c, and d
```

Indentation can replace the braces after a dot, including in nested groups:

```mlscript
open Foo.
  a
  b
  Bar.
    c, d
```

Operator names work in either form, including `open Stack.{ :: }` or a lone `::`
on an indented line after `open Stack.`. In dotted lists, a bare `*` selects all
members; `(*)` selects the multiplication operator. These forms work in every
language version:

```mlscript
open M.{ * }                      // wildcard import
open M.{ (*) }                    // import only the * operator
```

Use `as` to rename an imported member or module, and `as _` to hide a member:

```mlscript
open M.m as n
open M as N                       // bind the module itself as N
open M.N.{ m as n, o, p }
open M.{ *, m as _ }              // all members except m
```

Each statement processes its entries from left to right. Renaming or hiding
removes earlier imports of that member from the same statement, including its
earlier wildcards. A later wildcard or explicit import can expose the name again:

```mlscript
open M.{ *, m as n }              // n is available; m is excluded
open M.{ m as n, * }              // both m and n are available
open M.{ *, m as _, * }           // m is available again
```

These exclusions apply to the selected receiver and do not remove lexical bindings
or imports from earlier statements. Hidden names must still exist in the source.

The old `open Foo { a, b }` form, its indentation-only equivalent, and the bare
wildcard form `open Foo` remain supported. From `0.3.2`, they warn and suggest
the dotted forms. Earlier versions also retain `open Foo` for wildcards and treat
`*` as an operator name in undotted selective imports. `open Foo.Bar` imports `Bar` itself.

With `newResolution` enabled, wildcard imports are consulted only when a name has
no explicit binding in the current scope or any enclosing scope. Explicit
bindings include local variables, parameters, member definitions, file imports, and
selective imports such as `open Stack.{ Cons, Nil }`. An inner wildcard import does
not shadow an explicit binding in an outer scope. Moving a wildcard import before
or after an explicit binding does not give it priority over that binding.

For example, inside the function below, `x` refers to the explicitly bound `x`,
even though `M` also provides a member named `x`:

```mlscript
val x = 1
module M { val x = 2; val y = 3 }
fun example() =
  open M.{ * }
  x + y                            // explicit x; y from M
```

When no explicit binding exists, lookup considers the wildcard imports visible at
that occurrence. These rules apply to the name itself, before choosing its term,
class, or pattern interpretation, so an explicit binding also takes precedence
over an overloaded class or function supplied by a wildcard import.

If wildcard lookup finds several distinct members with the requested name, the
reference is ambiguous; the order of the imports does not choose a winner.
Capitalized values first consult their [implicit namespaces](#implicit-namespaces).

### Implicit Namespaces

With `newResolution` enabled, a capitalized name without an explicit binding can
name a member of an *implicit namespace* of the type that its value is required
to have, such as the companion module or object of the class or type alias of that
type. Resolution finds these types by following the flow of the value into parameter,
result, and field annotations, as well as ascriptions.

```mlscript
import "./Option.mls" // type Option[A] = Option.{ Some[A] | None }

fun get(x: Option[Int]) = if x is Option.Some(v) then v else 0
get(Some(1)) // selects Option.Some
get(None)    // selects Option.None
```

The implicit namespaces of a type come from the classes and type aliases that it
names as written, before aliases are expanded:

- A class has its companion module or object, then the module or object declaring
  it, then the namespaces of its parent class.
- A type alias has its companion module or object, then the module or object
  declaring it, then the namespaces of the classes and aliases that its body names.
- The components of a union or an intersection are considered separately.

Each class or alias only contributes the first of its namespaces that defines an
accessible member with the requested name. For instance, where `paint` takes a
`Palette.Hue`, `paint(Red)` selects `Palette.Hue.Red` if the companion module `Hue`
defines `Red`, even if the declaring module `Palette` defines another `Red`; and
where `Bird` extends `Animal` without a companion of its own, a parameter of type
`Bird` makes the members of the companion of `Animal` available.

This applies to values and to the classes instantiated by `new`. As in Swift's
implicit member chains, such a name can also be the root of a chain of selections
and applications; the type required of the result of the chain determines the
namespace. For instance, `Some` in `get(Some(1))`, `Red` in `paint(Red.lighter)`,
and `Hex` in `paint(Hex("f00").lighter)` name members of the namespaces of the
parameter types of `get` and `paint`. Types, their selection paths, and `extends`
clauses only consult explicit bindings and wildcard imports.
So do annotations, which are interpreted as soon as they are elaborated.

In a pattern, the values that reach the scrutinee determine the namespaces of the
head of a constructor pattern, as the type required of a value does. A value of a
declared type has the namespaces of that type, and an instance of a class or object
has those of its class. With `x: Option[Int]`, `if x is Some(v) then v else 0`
tests for `Option.Some`, as does `if Option.Some(1) is Some(v) then v else 0`,
whose class `Some` is declared by module `Option`. Nested patterns observe the
values of the fields that they match. As for values, the head of a pattern can be
a chain of selections whose root names the member, as `Plain` in `t is Plain.Grass`.

A *leading-dot selection* `.name` explicitly requires an implicit namespace: it
never consults the scope where it is written, neither its explicit bindings nor
its wildcard imports, and its name need not be capitalized. For instance, with
`module Color with val red = ...`, `paint(.red)` selects `Color.red`, even where
another `red` is in scope, and `get(.None)` selects `Option.None`. Leading-dot
selections can start chains too, as in `paint(.red.lighter)`, and they can head
constructor patterns, as in `if x is .None then 0 else 1`.

Implicit namespaces take precedence over wildcard imports, but not over explicit
bindings, including selective imports such as `open AltOption.{ Some }`. A name
whose value flows into types whose namespaces provide distinct members, such as
`Option[Int]` and `AltOption[Int]`, is ambiguous.

Resolution looks up implicit namespaces as flow reveals them, immediately
propagating the candidates they supply. It settles each such name once the rest
of its block (a file or a worksheet block) is resolved. If no namespace supplies
a candidate for the name by then, its wildcard imports supply it. Names are settled
in source order, so the definitions
supplied to earlier names can reveal the namespaces of later ones: in
`Wrap(Some(1))`, where a wildcard import supplies `Wrap`, its parameter type can be the
namespace of `Some`. A namespace revealed later, for instance by a later
worksheet block, cannot change the definition already selected; resolution
reports it as an error instead, which qualifying the name resolves.
Names without explicit bindings that are not found at all are reported at the
same point, whether or not they are capitalized.

### Local Import Scope

```mlscript
M.{expr}                     // evaluate expr with M in scope
M.{foo Foo::m()}             // member projection in module scope
```

### Module Declarations

```mlscript
declare module q with
  val x
  fun f: Int -> Int
```

### Member Projections (`::`)

Unbound method reference (like `Class.method` in other languages):

```mlscript
Foo::method                  // unbound method reference
Foo::method(instance, args)  // call with explicit receiver
instance Foo::method(args)   // receiver-first syntax
instance.Foo#method()        // hash syntax (inside a local import)
```

### `open annotations.{ compile }`

Import `compile` from the `annotations` module to use the `@compile` annotation in patterns:

```mlscript
open annotations.{ compile }
fun foo(x) = if x is @compile Box then "yes" else "no"
```

---

## 16. Flow Inference and Leading Dot Access

Flow types (`:flow` mode) enable type inference with a structural/flow-sensitive type system.

### Leading Dot Access (Flow Values)

With `newResolution` enabled, leading-dot selections resolve through
[implicit namespaces](#implicit-namespaces). In the legacy flow mode, a leading dot
creates a *flow value* that resolves its type from context:

```mlscript
:flow

class A with
  fun b = new A

module A with
  fun a = new A

fun f(x: A) = x

f(.a)            // .a resolves to A.a because f expects A
f(.a.b)          // chains: A.a then .b
f(.a.c(1).b)
```

This allows passing module values implicitly when the expected type is known.

---

## 17. Indentation and Block Syntax

MLscript uses indentation to delimit blocks. Rules:

### Indented Block After Expression

An indented continuation after an expression is parsed as part of that expression:

```mlscript
fun foo(x) =
  x + 1           // body of foo

class Foo with
  val x = 1       // field of Foo
  fun f() = x     // method of Foo
```

### Explicit Blocks with `{}`

```mlscript
fun foo(x) = { x + 1 }
class Foo with { val x = 1; fun f() = x }
```

### Keyword Stutters — Multiple Definitions

```mlscript
let
  x = 1
  y = 2

fun
  min(x, y) = if x < y then x else y
  max(x, y) = if x > y then x else y

@inline
fun
  min(x, y) = if x < y then x else y
  max(x, y) = if x > y then x else y

object
  A extends Foo
  B extends Foo

abstract
  class Foo(a)
  class Bar(b)
```

### Operator Continuations

See [Newline Operator Rules](#newline-operator-rules) for the spacing distinction between continuations and new prefix expressions.

```mlscript
2
  + 2             // = 4
```

### Keyword Continuations

A line that starts with an infix keyword, such as `and`, `or`, `then`, `as` or `|`, continues the
expression written before it at the same indentation, and it has to apply to that whole expression.
It is an error when it could only apply to the end of that expression, as `and` does after an `or`,
because `and` binds tighter:

```mlscript
a
or b
and c             // error: this line would only apply to `b`
```

The same holds after the result of a `then` or an `else`, the body of a `=>`, the arguments of
an `of`, and the right side of any other infix keyword. Indent a line further to continue the end
of the line before it, or use parentheses to say what a line applies to:

```mlscript
a
or b
  and c           // a or (b and c)

(a or b)
and c             // (a or b) and c
```

For this reason, the `then` of an `else if` goes on the same line, or on a line indented further:

```mlscript
if a
then 1
else if b
then 2            // error: this line would only apply to `if b`
else 3

if a
then 1
else if b then 2
else 3
```

### Dot Selections on New Lines

```mlscript
[1, 2, 3]
  .map \ _ + 1
  .filter \ _ > 1
```

### `|. ` for piping the first argument

```mlscript
42
  |. inc()          // inc(42)
  |. inc()          // inc(inc(42))

// parses as
((42
  |. inc)()
  |. inc)()
```

### Parenthesis Matching

Closing parenthesis must match the indentation of the opening:

```mlscript
print(
  "A"
)               // OK

print of
  (
    "A"
  )             // OK

print of
  (
    "A"
)               // PARSE ERROR: mismatched closing indent
```

---

## 18. Miscellaneous

### Assertions

```mlscript
assert true
assert xs is Array
```

Adding an `else` clause to `assert` allows a form of early exit (from the enclosing syntactic block):
```mlscript
assert arg is [l, r] else arg

fun foo(x) =
  assert x is Some(value) else None
  // ...
  Some(x + 1)
// equivalent to:
fun foo(x) =
  if x is Some(value) then
    // ...
    Some(x + 1)
  else
    None

fun bar(x) =
  ...
  while ... do
    assert x is Some(value) else return None
  ...
```

### Drop / Do

```mlscript
drop expr           // evaluate and discard the result
do expr             // execute unit-returning expression as a statement
```

### Throw

```mlscript
throw Error("message")
throw new TypeError("bad type")
```

The `(??)` operator from Predef:
```mlscript
(??) "Not implemented"    // throws Error("Not implemented: ...")
```

### Dynamic Instantiation

```mlscript
new! c              // instantiate class value c at runtime
```

### Identifier Escaping

Escape keywords or non-standard identifiers using `id"..."`:

```mlscript
id"fun"             // the identifier `fun` (escaped keyword)
id"with"            // the identifier `with`
```

This is used for interop (e.g., `xs.id"with"(...)` calls the JS method `.with(...)`).

### `set` Inside Pattern Matching

```mlscript
set r.field = v
set xs.[0] = v
set x += 1
```

### Annotations

Annotations start with `@` and precede a definition:

```mlscript
@tailrec fun fact_n(n, acc) = ...
@inline fun f(x) = ...
@Freezed(-273.15) class AbsoluteZero
@inline let x = 0
@Test 1 + 2          // @Test annotates (1 + 2), not 1
```

Multiple annotations:
```mlscript
@inline @tailrec fun fib(n) = ...
```

Annotations on blocks:
```mlscript
@inline
fun
  min(x, y) = if x < y then x else y
  max(x, y) = if x > y then x else y
```

Currently, most user-defined annotations have no effect (they produce a warning). The built-in `@compile`, `@naiveMatching`, `@refocus` and `@unfocused` annotations control pattern compilation.

### The `forall`/`virtual`/`abstract` Modifiers

```mlscript
virtual fun area: Num            // must be overridden
abstract class Shape             // cannot be instantiated
```

### Local Imports (Explicit Selections)

```mlscript
M.{expr}                 // evaluate expr with M's members in scope
```

### Cyclic Value Definitions

Mutually recursive values are supported at the top level (the runtime handles initialization order).

### `source` module

Access current source location at compile time:

```mlscript
source.line
source.name
source.file
```

### The `js` module

Low-level JavaScript operations:
```mlscript
js.bitand(a, b)
js.bitor(a, b)
js.shl(a, b)
js.try_catch(f)
```

---

## 19. Built-in Types and Prelude

### Primitive Types

| Type | Description |
|---|---|
| `Bool` | Boolean (`true` / `false`) |
| `Int` | Integer |
| `Num` | Floating-point number |
| `Str` | String |
| `Any` | Top type |
| `Nothing` | Bottom type |
| `untyped` | Escape hatch for untyped values |

### Standard Classes

| Class | Description |
|---|---|
| `Array[T]` | Mutable array |
| `Set[V]` | Set |
| `Map[K, V]` | Map |
| `Error`, `TypeError`, `RangeError` | Errors |
| `Object` | Base object |
| `Function` | Function |
| `String` | String constructor |
| `Number` | Number constructor |
| `RegExp` | Regular expression |
| `Date` | Date |
| `Promise` | Promise |

### Math Module

```mlscript
Math.PI
Math.abs(x)
Math.floor(x)
Math.ceil(x)
Math.sqrt(x)
Math.pow(x, y)
Math.min(x, y)
Math.max(x, y)
Math.random()
Math.log(x)
Math.sin(x); Math.cos(x); Math.tan(x)
```

### Predef Functions

Imported automatically when `open Predef.{ * }` is used (or when `import "./Predef.mls"` is present):

```mlscript
fun id(x) = x
fun print(...xs) = ...          // prints with rendering
fun tuple(...xs) = xs           // creates array from args
fun mkSet(...xs) = new Set(xs)

// Equality
fun (==) equals(a, b): Bool     // deep structural equality
fun (!=) nequals(a, b): Bool

// Function composition
fun (>>) andThen(f, g)(x) = g(f(x))
fun (<<) compose(f, g)(x) = f(g(x))

// Pipe operators
fun (|>) pipeInto(x, f) = f(x)
fun (<|) pipeFrom(f, x) = f(x)
fun (!>) tap(x, f) = f(x); x
fun (>>=) bind(x, f) = ...  // not in Predef but common pattern

// Context
fun use[T](using instance: T) = instance

// Errors
fun (??) notImplemented(msg) = throw Error("Not implemented: " + msg)

// Effect handler entry
fun enterHandleBlock(handler, body) = ...
```

### List (Stack) Module

```mlscript
import "./Stack.mls"
open Stack.{ * }

type Stack[A] = Cons[A] | Nil
data class (::) Cons[A](head: A, tail: Stack[A])
object Nil

// Constructing:
1 :: 2 :: 3 :: Nil              // Cons(1, Cons(2, Cons(3, Nil)))

// Functions:
Stack.isEmpty(xs)
Stack.reverse(xs)
Stack.fromArray(arr)
Stack.toArray(xs)
Stack.filter(xs, f)
Stack.zip(xs, ys)
xs ::: ys                       // concat
xs :+ y                         // append single element
```

### Option Module

```mlscript
import "./Option.mls"
open Option.{ Some, None }

type Option[A] = Some[A] | None
data class Some[T](value)
object None

Option.isDefined(x)
Option.getOrElse(opt, default)
Option.flatMap(opt, f)
Option.unsafe.get(opt)
```

### Iter Module

The prelude's `Iterator[T]` is a structural interface with a method
`next: () -> ({ value: T, done: Bool })`. Classes can implement it with a method, and records
with a field holding a function, without inheriting from a runtime class. Generator calls expose `Iterator[Any]`;
the resolver does not yet track their yielded element types.

```mlscript
import "./Iter.mls"
open Iter.{ * }

class Iterable(mk)           // wraps an iterator-factory
class Iterator(next)         // wraps a next-function

xs mapping(f)                // lazy map
xs filtering(pred)           // lazy filter
xs toArray()                 // force to array
xs toStack()                 // force to Stack

// Fluent/receiver style:
[1, 2, 3]
  \Iter.mapping(x => x + 1)
  \Iter.toStack()
```

### StrOps Module

```mlscript
import "./StrOps.mls"
open StrOps.{ * }

(~) concat2(a, b)            // string concat with ~ operator
concat(...xs)                // join multiple strings
from(value)                  // convert to string
parenthesizedIf(x, cond)     // wrap in parens if cond
```

---

## 20. Compiler Debugging

The compiler can report what it does in each of its phases, and show the intermediate programs it produces.
This is configured in the source code, either for a whole file with the `#dbg` directive,
or for individual definitions with the `@dbg` annotation.
The output is meant for compiler developers: its format is not stable and may change at any time.

### Debugging Aspects

Each argument of `#dbg` or `@dbg` enables or disables one *aspect*.
The following aspects trace a phase of the compiler:

| Aspect | Traces |
|---|---|
| `elaboration` | elaboration of syntax trees into terms |
| `lowering` | lowering of terms into the intermediate representation (IR) |
| `optimizations` | the optimization passes run on the IR |

With the new name resolution (`#lang(0.3.x)`), names are resolved during elaboration,
so `elaboration` traces name resolution as well.

Parser tracing is available through the diff-test command `:dp`.
Source directives are read after parsing and cannot enable parser tracing.

The following aspects display a program representation, without tracing:

| Aspect | Displays |
|---|---|
| `showParsedTree` | the syntax tree produced by the parser |
| `showElaboratedTree` | the elaborated term, as a tree |
| `showElaboratedTerm` | the elaborated term, in readable form |
| `showLoweredTree` | the IR produced by lowering, as a tree |
| `showIR` | the IR produced by lowering, in readable form |
| `showOptimizedIR` | the IR after optimizations, in readable form |

Finally, `showUids` (enabled by default) controls whether traces show the unique identifiers of symbols.
Disabling it makes traces easier to compare across compiler runs.
UIDs are local to a compilation unit, so imported symbols use disambiguated names without numeric UIDs.

### Syntax

An aspect is enabled by writing its name as a quoted identifier,
or enabled or disabled by giving it a Boolean value:

```mlscript
#dbg('lowering)                         // enable an aspect
#dbg(elaboration: true, showIR: true)   // enable aspects explicitly
#dbg(showUids: false)                   // disable an aspect
```

Unknown aspects and non-Boolean values are reported as errors.

### Output Destination

Debugging output is written to the standard output by default, which `out: StdIO` selects explicitly.
The `out: File(...)` argument writes it to a file instead:

```mlscript
#dbg('lowering, out: File("lowering.log"))
```

As for imports, a relative `File` path is resolved against the directory of the file
in which the `#dbg` directive or `@dbg` annotation is written, and an absolute path is used as is.
The first time the compiler writes to a file during a compilation session, it replaces the file's previous contents;
it then appends all later output, including the output of other files compiled in the same session,
such as imported files.
Output from concurrent compilations to the same file may be interleaved.

Any other destination is reported as an error.

### The `#dbg` Directive

The `#dbg` directive configures debugging for the file in which it appears, and must appear at its top level:

```mlscript
#dbg('elaboration, 'showOptimizedIR, out: File("debug.log"))

fun f(x) = x + 1
```

Several `#dbg` directives may set different aspects.
Currently, debugging settings apply to the whole file regardless of where the directive appears,
so if several directives set the same aspect, the last one takes effect.

### The `@dbg` Annotation

The `@dbg` annotation takes the same arguments as `#dbg`,
but only applies them to the definition it annotates.
It can annotate functions, methods, values, classes, modules, and objects:

```mlscript
@dbg('elaboration, 'showIR, showUids: false)
fun selected(x) = x + 1

fun unrelated(x) = x   // not traced, not displayed
```

Annotations combine with the file's settings:
for example, `@dbg(lowering: false)` stops a lowering trace enabled by `#dbg` for the annotated definition.
They also apply to the definitions nested in the annotated definition,
which can override them with their own `@dbg` annotations:

```mlscript
@dbg('lowering, out: File("lowering.log"))
fun traced() =
  fun helper() = 1                        // traced to lowering.log
  @dbg(lowering: false) fun muted() = 2   // not traced
  helper() + muted()
```

The statements that follow an annotated definition are not affected by its annotation.
The lowering trace of an annotated class also covers the evaluation of its superclass, if any,
and its companion module, if any, which is compiled together with the class.

The `optimizations` aspect cannot be selected per definition, as optimization passes process whole files.
Setting it in `@dbg` produces a warning and has no effect; use `#dbg` instead.

Currently, the destination selected by an enclosing `@dbg` annotation only applies to traces:
the displays requested by the annotation of a nested definition use the file's destination.

---

## Appendix: Grammar Summary

```
program   ::= stmt*
stmt      ::= def | expr | import | open
def       ::= val_def | fun_def | class_def | obj_def | mod_def | type_def | pattern_def | decl
val_def   ::= ['mut'] 'val' name ['=' expr]
fun_def   ::= 'fun' [annot] ['(' op ')'] name params* [':' type] '=' expr
class_def ::= ['abstract'|'data'] 'class' name typarams? params* ['extends' ...] ['with' block]
obj_def   ::= 'object' name ['extends' ...] ['with' block]
mod_def   ::= 'module' name ['with' block | '...']
type_def  ::= 'type' name typarams? '=' type
pattern   ::= 'pattern' name '=' pat ['=> expr']
decl      ::= 'declare' def

expr      ::= literal | name | app | lambda | if | case | while
            | let | set | 'return' | 'throw' | 'drop' | 'do'
            | 'new' [mut] class args | 'handle' | 'using'
            | annotation expr | prefix | infix | block

if        ::= 'if' scrutinee? branches
branches  ::= branch+
branch    ::= pattern ('then'|'do') expr

case      ::= 'case' branches
while     ::= 'while' cond_branches 'do' body

pattern   ::= '_' | literal | name | ctor_pat | tuple_pat | record_pat
            | pat '&' pat | pat '|' pat | pat 'as' name | pat 'where' expr
```

---

*This reference is derived from the MLscript (hkmc2) test files. For the most up-to-date information, see the test files in `hkmc2/shared/src/test/mlscript/`.*
