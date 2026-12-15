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


## Braces to Avoid Nested Parentheses

For readability, prefer braces when they can avoid nested parentheses, eg,

```mlscript
// write
foo{as Seq}.map(f){as List}.length
// instead of
((foo as Seq).map(f) as List).length

// write
xs{++ ys}.size{+ 1}.toString
// instead of
((xs ++ ys).size + 1).toString
```


## Other Ways of Avoiding Nested Parentheses

```mlscript
// write
print(f of g of x, y)
// instead of
print(f(g(x, y)))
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
