const RuntimeJS = {
  // A derived class initializes its fields on the returned function. Native apply,
  // bind and foreign callbacks enter the same generated call method as MLscript.
  Callable: class extends Function {
    constructor() {
      const callable = function anonymous(...args) { return callable.call(this, ...args) }
      return Object.setPrototypeOf(callable, new.target.prototype)
    }
  },
  bitand(lhs, rhs) {
    return lhs & rhs;
  },
  bitnot(v) {
    return ~v;
  },
  bitor(lhs, rhs) {
    return lhs | rhs;
  },
  shl(v, sh) {
    return v << sh;
  },
  try_catch(computation, onError) {
    try { return computation() }
    catch (error) { return onError(error) }
  },
  symbols: {
    definitionMetadata: Symbol.for("mlscript.definitionMetadata"),
    prettyPrint: Symbol.for("mlscript.prettyPrint")
  },
  short_and(lhs, rhs) {
    return lhs && rhs();
  },
  short_or(lhs, rhs) {
    return lhs || rhs();
  }
}

export default RuntimeJS;

