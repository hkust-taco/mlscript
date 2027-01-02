# MLscript Style Guide

This guide describes how to write MLscript code in this repository,
including library code, diff tests, and documentation examples.
It applies to new and modified code.
Do not rewrite existing code only to follow it, unless asked to.


## Braces Around Nontrivial Scopes

Use braces around nontrivial scopes, rather than `with` and indentation.
This includes the bodies of classes, objects, and modules:

```mlscript
// write
class Counter(start) {
  mut val count = start
  fun increment() = set count += 1
}
// instead of
class Counter(start) with
  mut val count = start
  fun increment() = set count += 1
```

This also includes blocks with mutually-recursive definitions:

```mlscript
fun parity(n) = {
  fun isEven(n) = if n == 0 then true else isOdd(n - 1)
  fun isOdd(n) = if n == 0 then false else isEven(n - 1)
  isEven(n)
}
```


## Tick-Quoted String Literals

Write a short string literal that is a valid identifier with the `'ident` shorthand,
unless it appears in the same context as other string data written with `"`:

```mlscript
// write
print('done)
// but keep the quotes of related string data consistent
["done", "not started", "in progress"]
```


## No Trailing Commas in Same-Indentation Blocks

Do not end the lines of a block whose elements are each on their own line, at the same indentation,
with commas: they are unnecessary.

```mlscript
// write
tuple(
  1
  2
)
// instead of
tuple(
  1,
  2,
)
// or (even worse)
tuple(
  1,
  2
)
```


## Selecting on New Instances

Write `new C().x` rather than `(new C).x`.
The parentheses only guard against `new C.x`, which parses as `new (C.x)`,
and the explicit `()` argument list makes them unnecessary.


## Pattern Transformations

Omit parentheses around a transformation when the surrounding syntax already
delimits it, as in `[0 => 5, ...Duplicate, 9 => 4]`, `Box(1 => 2)`, and
`0 => false | 1 => true`. Keep them where they determine what the transformation
matches, as in `(Int as x) => x + 1`.


## Chaining and Binding Patterns

Write `P >> Q` when `Q` tests or transforms the result of `P`. Use `P as name`
to bind the result. Keep `as` for destructuring when you expect every successful
result of `P` to have that shape.

Judge a destructuring pattern by what it does in context. If `Split` always
produces a pair, `Split as [x, y]` unpacks it. Use `Split >> [0, y]` when
the first element must be zero for the match to succeed.

```mlscript
pattern Quarter = Half >> Half
pattern Steps = Step >> Steps | _
if 12 is Half >> Half as result then result
```

`>>` binds more tightly than `as`, `&` and `|`. Write `(P | Q) >> R` to
chain both alternatives into `R`, and `P >> (x => f(x))` to put a
transformation on the right.
