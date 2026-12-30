const definitionMetadata = globalThis.Symbol.for("mlscript.definitionMetadata");
const prettyPrint = globalThis.Symbol.for("mlscript.prettyPrint");
import runtime from "./Runtime.mjs";
import * as RuntimeJS from "./RuntimeJS.mjs";
import * as Rendering from "./Rendering.mjs";
import * as LazyFingerTree from "./LazyFingerTree.mjs";
import * as Iter from "./Iter.mjs";
let forceTo, continuation, Runtime1, lambda, lambda1, lambda2, lambda3, lambda4, lambda5, lambda6, lambda7, lambda8, lambda9, lambda10, lambda11, lambda12, lambda13, lambda14, output, lambda15, lambda16, lambda$, lambda$1, Capture$scope411, lambda$2, Capture$scope431, lambda$3, output$, lambda$4, lambda$5, Capture$scope531, lambda$6, lambda$7, lambda$8, lambda$9, lambda$10, lambda$11, lambda$12, Capture$scope911, lambda$13, Capture$scope931, lambda$14, lambda$15, continuation$;
continuation$ = function continuation$(Runtime2, resume) {
  return (value) => {
    return continuation(Runtime2, resume, value)
  }
};
continuation = function continuation(Runtime2, resume, value) {
  let r, scrut;
  r = runtime.safeCall(resume(value));
  scrut = Runtime2.curEffect !== null;
  if (scrut === true) {
    Runtime2.illegalEffect("in exported async function");
    return r
  }
  return r;
};
lambda$15 = (undefined, function (Runtime2, promise) {
  return (resume) => {
    let continuation$here;
    continuation$here = continuation$(Runtime2, resume);
    return runtime.safeCall(promise.then(continuation$here))
  }
});
lambda3 = (undefined, function (Runtime2, promise, resume) {
  let continuation$here;
  continuation$here = continuation$(Runtime2, resume);
  return runtime.safeCall(promise.then(continuation$here))
});
(class Capture$scope93 {
  static {
    Capture$scope931 = this
  }
  constructor(result$0) {
    this.result$0 = result$0;
  }
  toString() { return runtime.render(this); }
  static [definitionMetadata] = ["class", "Capture$scope93"];
});
lambda$14 = (undefined, function (scope93$cap, cont) {
  return (m, marker, ..._) => {
    return lambda2(scope93$cap, cont, m, marker, ..._)
  }
});
lambda2 = (undefined, function (scope93$cap, cont, m, marker, ..._) {
  let scrut, tmp, tmp1;
  scrut = runtime.safeCall(m.has(cont));
  if (scrut === true) {
    tmp = ", " + marker;
    tmp1 = scope93$cap.result$0 + tmp;
    scope93$cap.result$0 = tmp1;
    return runtime.Unit
  }
  return runtime.Unit;
});
(class Capture$scope91 {
  static {
    Capture$scope911 = this
  }
  constructor(result$0) {
    this.result$0 = result$0;
  }
  toString() { return runtime.render(this); }
  static [definitionMetadata] = ["class", "Capture$scope91"];
});
lambda$13 = (undefined, function (scope91$cap, cont) {
  return (m, marker, ..._) => {
    return lambda1(scope91$cap, cont, m, marker, ..._)
  }
});
lambda1 = (undefined, function (scope91$cap, cont, m, marker, ..._) {
  let scrut, tmp, tmp1;
  scrut = runtime.safeCall(m.has(cont));
  if (scrut === true) {
    tmp = ", " + marker;
    tmp1 = scope91$cap.result$0 + tmp;
    scope91$cap.result$0 = tmp1;
    return runtime.Unit
  }
  return runtime.Unit;
});
lambda = (undefined, function (l, ..._) {
  let tmp, tmp1;
  tmp = l.localName + "=";
  tmp1 = runtime.safeCall(("default" in Rendering ? Rendering.default : Rendering).render(l.value));
  return tmp + tmp1
});
lambda$12 = (undefined, function (Runtime2) {
  return (k) => {
    Runtime2.stackResume = k;
    return runtime.Unit
  }
});
lambda12 = (undefined, function (Runtime2, k) {
  Runtime2.stackResume = k;
  return runtime.Unit
});
(class Capture$scope53 {
  static {
    Capture$scope531 = this
  }
  constructor(cur$0, pos$1, remStart$2) {
    this.remStart$2 = remStart$2;
    this.pos$1 = pos$1;
    this.cur$0 = cur$0;
  }
  toString() { return runtime.render(this); }
  static [definitionMetadata] = ["class", "Capture$scope53"];
});
lambda$11 = (undefined, function (bindings) {
  return (slot, overlay) => {
    return lambda6(bindings, slot, overlay)
  }
});
lambda$10 = (undefined, function (scope53$cap, StrPat1, actions, input, valStack, markStack, bindings, readSlot) {
  return (ops, k, overlay) => {
    return lambda7(scope53$cap, StrPat1, actions, input, valStack, markStack, bindings, readSlot, ops, k, overlay)
  }
});
lambda$9 = (undefined, function (execValueOp) {
  return (ops, overlay) => {
    return lambda8(execValueOp, ops, overlay)
  }
});
lambda$8 = (undefined, function (prog, bindings, execValueOp, runFrameOps, frames) {
  return (opsId) => {
    return lambda9(prog, bindings, execValueOp, runFrameOps, frames, opsId)
  }
});
lambda$7 = (undefined, function (scope53$cap, parentState, parentOps, runOps) {
  return (state) => {
    return lambda10(scope53$cap, parentState, parentOps, runOps, state)
  }
});
lambda$6 = (undefined, function (prog) {
  return (stack, state) => {
    return lambda11(prog, stack, state)
  }
});
lambda6 = (undefined, function (bindings, slot, overlay) {
  let scrut;
  if (overlay === null) {
    return runtime.safeCall(bindings.get(slot))
  }
  scrut = runtime.safeCall(overlay.has(slot));
  if (scrut === true) {
    return runtime.safeCall(overlay.get(slot))
  }
  return runtime.safeCall(bindings.get(slot));
});
lambda7 = (undefined, function (scope53$cap, StrPat1, actions, input, valStack, markStack, bindings, readSlot, ops, k, overlay) {
  let op, b, a, actionId, argCount, args, j, j1, tmp, tmp1, tmp2, tmp3, tmp4, tmp5, tmp6, tmp7, tmp8, tmp9, actionId1, argCount1, args1, j2, j3, tmp10, tmp11, tmp12, tmp13, tmp14;
  op = ops.at(k);
  switch (op) {
    case 0:
      runtime.safeCall(markStack.push(scope53$cap.pos$1));
      return k + 1;
    case 1:
      tmp = runtime.safeCall(markStack.pop());
      tmp1 = runtime.safeCall(input.slice(tmp, scope53$cap.pos$1));
      runtime.safeCall(valStack.push(tmp1));
      return k + 1;
    case 2:
      b = runtime.safeCall(valStack.pop());
      a = runtime.safeCall(valStack.pop());
      tmp2 = [
        a,
        b
      ];
      tmp3 = StrPat1.Pending(null, tmp2);
      runtime.safeCall(valStack.push(tmp3));
      return k + 1;
    case 3:
      runtime.safeCall(valStack.pop());
      return k + 1;
    case 4:
      tmp4 = k + 1;
      tmp5 = valStack.length - 1;
      runtime.safeCall(bindings.set(ops.at(tmp4), valStack.at(tmp5)));
      return k + 2;
    case 5:
      tmp6 = k + 1;
      actionId = ops.at(tmp6);
      tmp7 = k + 2;
      argCount = ops.at(tmp7);
      args = [];
      if (op === 5) {
        j = 0;
        lbl: while (true) {
          let scrut, tmp15, tmp16, tmp17, tmp18;
          scrut = j < argCount;
          if (scrut === true) {
            tmp15 = k + 3;
            tmp16 = tmp15 + j;
            tmp17 = runtime.safeCall(readSlot(ops.at(tmp16), overlay));
            runtime.safeCall(args.push(tmp17));
            tmp18 = j + 1;
            j = tmp18;
            continue lbl
          }
          break;
        }
      } else {
        j1 = argCount;
        lbl1: while (true) {
          let scrut, tmp15, tmp16;
          scrut = j1 > 0;
          if (scrut === true) {
            tmp15 = j1 - 1;
            j1 = tmp15;
            tmp16 = runtime.safeCall(valStack.pop());
            args[tmp15] = tmp16;
            continue lbl1
          }
          break;
        }
      }
      tmp8 = StrPat1.Pending(actions.at(actionId), args);
      runtime.safeCall(valStack.push(tmp8));
      if (op === 5) {
        tmp9 = k + 3;
        return tmp9 + argCount
      }
      return k + 3;
    case 10:
      tmp10 = k + 1;
      actionId1 = ops.at(tmp10);
      tmp11 = k + 2;
      argCount1 = ops.at(tmp11);
      args1 = [];
      if (op === 5) {
        j2 = 0;
        lbl2: while (true) {
          let scrut, tmp15, tmp16, tmp17, tmp18;
          scrut = j2 < argCount1;
          if (scrut === true) {
            tmp15 = k + 3;
            tmp16 = tmp15 + j2;
            tmp17 = runtime.safeCall(readSlot(ops.at(tmp16), overlay));
            runtime.safeCall(args1.push(tmp17));
            tmp18 = j2 + 1;
            j2 = tmp18;
            continue lbl2
          }
          break;
        }
      } else {
        j3 = argCount1;
        lbl3: while (true) {
          let scrut, tmp15, tmp16;
          scrut = j3 > 0;
          if (scrut === true) {
            tmp15 = j3 - 1;
            j3 = tmp15;
            tmp16 = runtime.safeCall(valStack.pop());
            args1[tmp15] = tmp16;
            continue lbl3
          }
          break;
        }
      }
      tmp12 = StrPat1.Pending(actions.at(actionId1), args1);
      runtime.safeCall(valStack.push(tmp12));
      if (op === 5) {
        tmp13 = k + 3;
        return tmp13 + argCount1
      }
      return k + 3;
    case 8:
      scope53$cap.remStart$2 = scope53$cap.pos$1;
      return k + 1;
  }
  tmp14 = "StrPat: malformed operation " + op;
  throw runtime.safeCall(globalThis.Error(tmp14))
});
lambda8 = (undefined, function (execValueOp, ops, overlay) {
  let k;
  k = 0;
  lbl: while (true) {
    let scrut, tmp;
    scrut = k < ops.length;
    if (scrut === true) {
      tmp = runtime.safeCall(execValueOp(ops, k, overlay));
      k = tmp;
      continue lbl
    }
    break;
  }
  return runtime.Unit
});
lambda9 = (undefined, function (prog, bindings, execValueOp, runFrameOps, frames, opsId) {
  let ops, k;
  ops = prog.opsPool.at(opsId);
  k = 0;
  lbl: while (true) {
    let scrut, op, frame, deferredOps, capCount, captures, j, tmp, tmp1, tmp2, tmp3, tmp4, tmp5, tmp6, tmp7;
    scrut = k < ops.length;
    if (scrut === true) {
      op = ops.at(k);
      switch (op) {
        case 6:
          runtime.safeCall(frames.push(null));
          tmp = k + 1;
          k = tmp;
          continue lbl;
        case 7:
          frame = runtime.safeCall(frames.pop());
          lbl1: while (true) {
            let scrut1, opsId1, captures1, element1$, element0$, tmp8;
            scrut1 = frame !== null;
            if (scrut1 === true) {
              if (runtime.Tuple.isArrayLike(frame) && frame.length === 2) {
                element0$ = runtime.Tuple.get(frame, 0);
                element1$ = runtime.Tuple.get(frame, 1);
                captures1 = element1$;
                opsId1 = element0$;
                runtime.safeCall(runFrameOps(prog.opsPool.at(opsId1), captures1));
                tmp8 = runtime.safeCall(frames.pop());
                frame = tmp8;
                continue lbl1
              }
              throw runtime.safeCall(globalThis.Error("StrPat: missing recursive frame sentinel (this is a compiler bug)"));
            }
            break;
          }
          tmp1 = k + 1;
          k = tmp1;
          continue lbl;
        case 9:
          tmp2 = k + 1;
          deferredOps = ops.at(tmp2);
          tmp3 = k + 2;
          capCount = ops.at(tmp3);
          captures = globalThis.Object.freeze(new globalThis.Map(undefined));
          j = 0;
          lbl2: while (true) {
            let scrut1, slot, tmp8, tmp9, tmp10, tmp11;
            scrut1 = j < capCount;
            if (scrut1 === true) {
              tmp8 = k + 3;
              tmp9 = tmp8 + j;
              slot = ops.at(tmp9);
              tmp10 = runtime.safeCall(bindings.get(slot));
              runtime.safeCall(captures.set(slot, tmp10));
              tmp11 = j + 1;
              j = tmp11;
              continue lbl2
            }
            break;
          }
          tmp4 = globalThis.Object.freeze([
            deferredOps,
            captures
          ]);
          runtime.safeCall(frames.push(tmp4));
          tmp5 = 3 + capCount;
          tmp6 = k + tmp5;
          k = tmp6;
          continue lbl;
      }
      tmp7 = runtime.safeCall(execValueOp(ops, k, null));
      k = tmp7;
      continue lbl
    }
    break;
  }
  return runtime.Unit
});
lambda10 = (undefined, function (scope53$cap, parentState, parentOps, runOps, state) {
  let chain, w, idx;
  chain = [];
  w = state;
  lbl: while (true) {
    let scrut, opsId, scrut1, tmp;
    scrut = w !== scope53$cap.cur$0;
    if (scrut === true) {
      opsId = runtime.safeCall(parentOps.get(w));
      scrut1 = opsId !== -1;
      if (scrut1 === true) {
        runtime.safeCall(chain.push(opsId));
      }
      tmp = runtime.safeCall(parentState.get(w));
      w = tmp;
      continue lbl
    }
    break;
  }
  idx = chain.length - 1;
  lbl1: while (true) {
    let scrut, tmp;
    scrut = idx >= 0;
    if (scrut === true) {
      runtime.safeCall(runOps(chain.at(idx)));
      tmp = idx - 1;
      idx = tmp;
      continue lbl1
    }
    break;
  }
  return runtime.Unit
});
lambda11 = (undefined, function (prog, stack, state) {
  let edges, i;
  edges = prog.states.at(state);
  i = edges.length - 1;
  lbl: while (true) {
    let scrut, tmp, tmp1;
    scrut = i >= 0;
    if (scrut === true) {
      tmp = globalThis.Object.freeze([
        state,
        edges.at(i)
      ]);
      runtime.safeCall(stack.push(tmp));
      tmp1 = i - 1;
      i = tmp1;
      continue lbl
    }
    break;
  }
  return runtime.Unit
});
lambda$5 = (undefined, function (value) {
  return () => {
    return value
  }
});
lambda16 = (undefined, function (value) {
  return value
});
lambda$4 = (undefined, function (StrPat1, node) {
  return () => {
    return StrPat1.force(node)
  }
});
lambda15 = (undefined, function (StrPat1, node) {
  return StrPat1.force(node)
});
(class Capture$scope43 {
  static {
    Capture$scope431 = this
  }
  constructor(done$0, value$1, previous$2) {
    this.previous$2 = previous$2;
    this.value$1 = value$1;
    this.done$0 = done$0;
  }
  toString() { return runtime.render(this); }
  static [definitionMetadata] = ["class", "Capture$scope43"];
});
output$ = function output$(scope43$cap, StrPat1, seed, step, depth) {
  return () => {
    return forceTo(scope43$cap, StrPat1, seed, step, depth)
  }
};
lambda$3 = (undefined, function (scope43$cap, StrPat1, seed, step, depth) {
  return () => {
    return lambda5(scope43$cap, StrPat1, seed, step, depth)
  }
});
forceTo = function forceTo(scope43$cap, StrPat1, seed, step, limit) {
  let scrut, scrut1, tmp, tmp1, tmp2;
  scrut = scope43$cap.done$0 < 0;
  if (scrut === true) {
    tmp = [];
    tmp1 = runtime.safeCall(seed.apply(null, tmp));
    tmp2 = StrPat1.checkedResult(tmp1);
    scope43$cap.value$1 = tmp2;
    scope43$cap.done$0 = 0;
  }
  lbl: while (true) {
    let scrut2, next, tmp3, tmp4, tmp5;
    scrut2 = scope43$cap.done$0 < limit;
    if (scrut2 === true) {
      tmp3 = [
        scope43$cap.value$1
      ];
      tmp4 = runtime.safeCall(step.apply(null, tmp3));
      next = StrPat1.checkedResult(tmp4);
      scope43$cap.previous$2 = scope43$cap.value$1;
      scope43$cap.value$1 = next;
      tmp5 = scope43$cap.done$0 + 1;
      scope43$cap.done$0 = tmp5;
      continue lbl
    }
    break;
  }
  scrut1 = scope43$cap.done$0 == limit;
  if (scrut1 === true) {
    return scope43$cap.value$1
  }
  return scope43$cap.previous$2;
};
output = function output(scope43$cap, StrPat1, seed, step, depth) {
  return forceTo(scope43$cap, StrPat1, seed, step, depth)
};
lambda5 = (undefined, function (scope43$cap, StrPat1, seed, step, depth) {
  let scrut, tmp;
  scrut = depth == 0;
  if (scrut === true) {
    return runtime.Unit
  }
  tmp = depth - 1;
  return forceTo(scope43$cap, StrPat1, seed, step, tmp);
});
(class Capture$scope41 {
  static {
    Capture$scope411 = this
  }
  constructor(ready$0, result$1) {
    this.result$1 = result$1;
    this.ready$0 = ready$0;
  }
  toString() { return runtime.render(this); }
  static [definitionMetadata] = ["class", "Capture$scope41"];
});
lambda$2 = (undefined, function (scope41$cap, StrPat1, action, args) {
  return () => {
    return lambda14(scope41$cap, StrPat1, action, args)
  }
});
lambda14 = (undefined, function (scope41$cap, StrPat1, action, args) {
  let tmp, tmp1;
  if (scope41$cap.ready$0 === false) {
    tmp = runtime.safeCall(action.apply(null, args));
    tmp1 = StrPat1.checkedResult(tmp);
    scope41$cap.result$1 = tmp1;
    scope41$cap.ready$0 = true;
    return scope41$cap.result$1
  }
  return scope41$cap.result$1;
});
lambda$1 = (undefined, function (Pattern1) {
  return (_0) => {
    return Pattern1.apply(_0)
  }
});
lambda13 = (undefined, function (Pattern1, _0) {
  return Pattern1.apply(_0)
});
lambda$ = (undefined, function (Runtime2, EffectHandle1, value) {
  return () => {
    return Runtime2.resume(EffectHandle1.reified.contTrace)(value)
  }
});
lambda4 = (undefined, function (Runtime2, EffectHandle1, value) {
  return Runtime2.resume(EffectHandle1.reified.contTrace)(value)
});
(class Runtime {
  static {
    Runtime1 = this
  }
  static #curEffect;
  static #resumeValue;
  static #resumeArr;
  static #resumeIdx;
  static #resumePc;
  static #stackLimit;
  static #stackDepth;
  static #stackHandler;
  static #stackResume;
  static get curEffect() { return Runtime.#curEffect; }
  static set curEffect(value) { Runtime.#curEffect = value; }
  static get resumeValue() { return Runtime.#resumeValue; }
  static set resumeValue(value) { Runtime.#resumeValue = value; }
  static get resumeArr() { return Runtime.#resumeArr; }
  static set resumeArr(value) { Runtime.#resumeArr = value; }
  static get resumeIdx() { return Runtime.#resumeIdx; }
  static set resumeIdx(value) { Runtime.#resumeIdx = value; }
  static get resumePc() { return Runtime.#resumePc; }
  static set resumePc(value) { Runtime.#resumePc = value; }
  static get stackLimit() { return Runtime.#stackLimit; }
  static set stackLimit(value) { Runtime.#stackLimit = value; }
  static get stackDepth() { return Runtime.#stackDepth; }
  static set stackDepth(value) { Runtime.#stackDepth = value; }
  static get stackHandler() { return Runtime.#stackHandler; }
  static set stackHandler(value) { Runtime.#stackHandler = value; }
  static get stackResume() { return Runtime.#stackResume; }
  static set stackResume(value) { Runtime.#stackResume = value; }
  static {
    (class Unit {
      static {
        globalThis.Object.freeze(new this)
      }
      constructor() {
        Runtime.Unit = this;
        Object.defineProperty(this, "class", {
          value: Unit
        });
      }
      toString() {
        return "()"
      }
      [prettyPrint]() { return this.toString(); }
      static [definitionMetadata] = ["object", "Unit"];
    });
    (class Continue {
      static {
        globalThis.Object.freeze(new this)
      }
      constructor() {
        Runtime.Continue = this;
        Object.defineProperty(this, "class", {
          value: Continue
        });
      }
      toString() { return runtime.render(this); }
      static [definitionMetadata] = ["object", "Continue"];
    });
    (class LoopEnd {
      static {
        globalThis.Object.freeze(new this)
      }
      constructor() {
        Runtime.LoopEnd = this;
        Object.defineProperty(this, "class", {
          value: LoopEnd
        });
      }
      toString() { return runtime.render(this); }
      static [definitionMetadata] = ["object", "LoopEnd"];
    });
    Runtime.short_and = ("default" in RuntimeJS ? RuntimeJS.default : RuntimeJS).short_and;
    Runtime.short_or = ("default" in RuntimeJS ? RuntimeJS.default : RuntimeJS).short_or;
    Runtime.bitand = ("default" in RuntimeJS ? RuntimeJS.default : RuntimeJS).bitand;
    Runtime.bitnot = ("default" in RuntimeJS ? RuntimeJS.default : RuntimeJS).bitnot;
    Runtime.bitor = ("default" in RuntimeJS ? RuntimeJS.default : RuntimeJS).bitor;
    Runtime.shl = ("default" in RuntimeJS ? RuntimeJS.default : RuntimeJS).shl;
    Runtime.try_catch = ("default" in RuntimeJS ? RuntimeJS.default : RuntimeJS).try_catch;
    Runtime.EffectHandle = function EffectHandle(_reified) {
      return globalThis.Object.freeze(new EffectHandle.class(_reified));
    };
    (class EffectHandle {
      static {
        Runtime.EffectHandle.class = this
      }
      constructor(_reified) {
        this.#_reified = _reified;
        this.reified = this.#_reified;
      }
      #_reified;
      resumeWith(value) {
        let lambda$here;
        lambda$here = lambda$(Runtime, this, value);
        return Runtime._try(lambda$here)
      }
      raise() {
        Runtime.curEffect = this.reified;
        return runtime.Unit
      }
      toString() { return runtime.render(this); }
      static [definitionMetadata] = ["class", "EffectHandle", [null]];
    });
    Runtime.MatchSuccess = function MatchSuccess(output1, bindings) {
      return globalThis.Object.freeze(new MatchSuccess.class(output1, bindings));
    };
    (class MatchSuccess {
      static {
        Runtime.MatchSuccess.class = this
      }
      constructor(output1, bindings) {
        this.output = output1;
        this.bindings = bindings;
      }
      toString() { return runtime.render(this); }
      static [definitionMetadata] = ["class", "MatchSuccess", ["output", "bindings"]];
    });
    Runtime.MatchFailure = function MatchFailure(errors) {
      return globalThis.Object.freeze(new MatchFailure.class(errors));
    };
    (class MatchFailure {
      static {
        Runtime.MatchFailure.class = this
      }
      constructor(errors) {
        this.errors = errors;
      }
      toString() { return runtime.render(this); }
      static [definitionMetadata] = ["class", "MatchFailure", ["errors"]];
    });
    (class Pattern {
      static {
        Runtime.Pattern = this
      }
      apply(input) {
        let scrut, arg$MatchSuccess$0$;
        scrut = runtime.safeCall(this.unapply(input));
        if (scrut instanceof Runtime.MatchSuccess.class) {
          arg$MatchSuccess$0$ = scrut.output;
          return arg$MatchSuccess$0$
        }
        throw globalThis.Object.freeze(new globalThis.Error("match error"));
      }
      get lift() {
        return lambda$1(this);
      }
      toString() { return runtime.render(this); }
      static [definitionMetadata] = ["class", "Pattern"];
    });
    (class Tuple {
      static {
        Runtime.Tuple = this
      }
      static {
        Tuple.split = ("default" in LazyFingerTree ? LazyFingerTree.default : LazyFingerTree).__split;
      }
      static slice(xs, i, j) {
        let tmp;
        tmp = xs.length - j;
        return runtime.safeCall(xs.slice(i, tmp))
      }
      static sliceArray(xs, i, j) {
        let tmp;
        tmp = xs.length - j;
        return runtime.safeCall(xs.slice(i, tmp))
      }
      static lazySlice(xs, i, j) {
        let arr, scrut, tmp;
        if (xs instanceof globalThis.Array) {
          arr = xs;
          scrut = arr.length <= 8192;
          if (scrut === true) {
            tmp = arr.length - j;
            return runtime.safeCall(arr.slice(i, tmp))
          }
          return runtime.safeCall(("default" in LazyFingerTree ? LazyFingerTree.default : LazyFingerTree).__slice(xs, i, j));
        }
        return runtime.safeCall(("default" in LazyFingerTree ? LazyFingerTree.default : LazyFingerTree).__slice(xs, i, j));
      }
      static lazyConcat(...args) {
        return runtime.safeCall(("default" in LazyFingerTree ? LazyFingerTree.default : LazyFingerTree).__concat(...args))
      }
      static get(xs, i) {
        let scrut, scrut1, tmp;
        scrut = i >= xs.length;
        if (scrut === true) {
          throw runtime.safeCall(globalThis.RangeError("Tuple.get: index out of bounds"))
        }
        tmp = - xs.length;
        scrut1 = i < tmp;
        if (scrut1 === true) {
          throw runtime.safeCall(globalThis.RangeError("Tuple.get: negative index out of bounds"))
        }
        return xs.at(i);
      }
      static isArrayLike(xs) {
        return runtime.safeCall(("default" in Iter ? Iter.default : Iter).isArrayLike(xs))
      }
      toString() { return runtime.render(this); }
      static [definitionMetadata] = ["class", "Tuple"];
    });
    (class StrOps {
      static {
        Runtime.StrOps = this
      }
      static startsWith(string, prefix) {
        return runtime.safeCall(string.startsWith(prefix))
      }
      static get(string, i) {
        let scrut;
        scrut = i >= string.length;
        if (scrut === true) {
          throw runtime.safeCall(globalThis.RangeError("Str.get: index out of bounds"))
        }
        return runtime.safeCall(string.at(i));
      }
      static take(string, n) {
        return runtime.safeCall(string.slice(0, n))
      }
      static leaveOut(string, n) {
        return runtime.safeCall(string.slice(n))
      }
      toString() { return runtime.render(this); }
      static [definitionMetadata] = ["class", "StrOps"];
    });
    (class StrPat {
      static {
        Runtime.StrPat = this
      }
      static {
        let tmp, tmp1;
        StrPat.Program = function Program(stateCount, start, accept, slotCount, classCount, seedRev, bounds, states, opsPool, revTrans, viability, prefixLimit) {
          return globalThis.Object.freeze(new Program.class(stateCount, start, accept, slotCount, classCount, seedRev, bounds, states, opsPool, revTrans, viability, prefixLimit));
        };
        (class Program {
          static {
            StrPat.Program.class = this
          }
          constructor(stateCount, start, accept, slotCount, classCount, seedRev, bounds, states, opsPool, revTrans, viability, prefixLimit) {
            this.stateCount = stateCount;
            this.start = start;
            this.accept = accept;
            this.slotCount = slotCount;
            this.classCount = classCount;
            this.seedRev = seedRev;
            this.bounds = bounds;
            this.states = states;
            this.opsPool = opsPool;
            this.revTrans = revTrans;
            this.viability = viability;
            this.prefixLimit = prefixLimit;
          }
          toString() { return runtime.render(this); }
          static [definitionMetadata] = ["class", "Program", ["stateCount", "start", "accept", "slotCount", "classCount", "seedRev", "bounds", "states", "opsPool", "revTrans", "viability", "prefixLimit"]];
        });
        StrPat.Matcher = function Matcher(classCount, seedRev, bounds, revTrans, starts) {
          return globalThis.Object.freeze(new Matcher.class(classCount, seedRev, bounds, revTrans, starts));
        };
        (class Matcher {
          static {
            StrPat.Matcher.class = this
          }
          constructor(classCount, seedRev, bounds, revTrans, starts) {
            this.classCount = classCount;
            this.seedRev = seedRev;
            this.bounds = bounds;
            this.revTrans = revTrans;
            this.starts = starts;
          }
          toString() { return runtime.render(this); }
          static [definitionMetadata] = ["class", "Matcher", ["classCount", "seedRev", "bounds", "revTrans", "starts"]];
        });
        tmp = globalThis.Object.freeze(new globalThis.Map(undefined));
        StrPat.programs = tmp;
        tmp1 = globalThis.Object.freeze(new globalThis.Map(undefined));
        StrPat.matchers = tmp1;
        StrPat.Pending = function Pending(action, args) {
          return globalThis.Object.freeze(new Pending.class(action, args));
        };
        (class Pending {
          static {
            StrPat.Pending.class = this
          }
          constructor(action, args) {
            this.action = action;
            this.args = args;
            this.#next = 0;
            this.#result = null;
          }
          #next;
          #result;
          get next() { return this.#next; }
          set next(value) { this.#next = value; }
          get result() { return this.#result; }
          set result(value) { this.#result = value; }
          toString() { return runtime.render(this); }
          static [definitionMetadata] = ["class", "Pending", ["action", "args"]];
        });
      }
      static decodeInts(s) {
        let values, value, shift, i;
        values = [];
        value = 0;
        shift = 1;
        i = 0;
        lbl: while (true) {
          let scrut, d, scrut1, tmp, tmp1, tmp2, tmp3, tmp4, tmp5, tmp6, tmp7;
          scrut = i < s.length;
          if (scrut === true) {
            tmp = runtime.safeCall(s.charCodeAt(i));
            d = StrPat.sextet(tmp);
            scrut1 = d >= 32;
            if (scrut1 === true) {
              tmp1 = d - 32;
              tmp2 = tmp1 * shift;
              tmp3 = value + tmp2;
              value = tmp3;
              tmp4 = shift * 32;
              shift = tmp4;
            } else {
              tmp5 = d * shift;
              tmp6 = value + tmp5;
              runtime.safeCall(values.push(tmp6));
              value = 0;
              shift = 1;
            }
            tmp7 = i + 1;
            i = tmp7;
            continue lbl
          }
          break;
        }
        return values
      }
      static sextet(code) {
        let scrut, scrut1, scrut2, scrut3;
        scrut = code >= 97;
        if (scrut === true) {
          return code - 71
        }
        scrut1 = code >= 65;
        if (scrut1 === true) {
          return code - 65
        }
        scrut2 = code >= 48;
        if (scrut2 === true) {
          return code + 4
        }
        scrut3 = code === 43;
        if (scrut3 === true) {
          return 62
        }
        return 63;
      }
      static decodeBits(packed) {
        let thresholds, bits, i;
        thresholds = globalThis.Object.freeze([
          32,
          16,
          8,
          4,
          2,
          1
        ]);
        bits = [];
        i = 0;
        lbl: while (true) {
          let scrut, v, j, tmp, tmp1;
          scrut = i < packed.length;
          if (scrut === true) {
            tmp = runtime.safeCall(packed.charCodeAt(i));
            v = StrPat.sextet(tmp);
            j = 0;
            lbl1: while (true) {
              let scrut1, scrut2, tmp2, tmp3;
              scrut1 = j < 6;
              if (scrut1 === true) {
                scrut2 = v >= thresholds.at(j);
                if (scrut2 === true) {
                  runtime.safeCall(bits.push(true));
                  tmp2 = v - thresholds.at(j);
                  v = tmp2;
                } else {
                  runtime.safeCall(bits.push(false));
                }
                tmp3 = j + 1;
                j = tmp3;
                continue lbl1
              }
              break;
            }
            tmp1 = i + 1;
            i = tmp1;
            continue lbl
          }
          break;
        }
        return bits
      }
      static decodeProgram(table) {
        let sections, header, stateCount, nfaInts, cursor, opsInts, opsPool, opsCount, scrut, states, tmp, tmp1, tmp2, tmp3;
        sections = runtime.safeCall(table.split(";"));
        header = StrPat.decodeInts(sections.at(0));
        stateCount = header.at(0);
        nfaInts = StrPat.decodeInts(sections.at(2));
        states = [];
        cursor = 0;
        lbl: while (true) {
          let scrut1, edgeCount, edges, tmp4;
          scrut1 = states.length < stateCount;
          if (scrut1 === true) {
            edgeCount = nfaInts.at(cursor);
            edges = [];
            tmp4 = cursor + 1;
            cursor = tmp4;
            lbl1: while (true) {
              let scrut2, kind, target, scrut3, rangeCount, tmp5, tmp6, tmp7, tmp8, tmp9, tmp10, tmp11, tmp12, tmp13, tmp14, tmp15, tmp16, tmp17, tmp18, tmp19;
              scrut2 = edges.length < edgeCount;
              if (scrut2 === true) {
                kind = nfaInts.at(cursor);
                tmp5 = cursor + 1;
                target = nfaInts.at(tmp5);
                scrut3 = kind === 0;
                if (scrut3 === true) {
                  tmp6 = cursor + 2;
                  rangeCount = nfaInts.at(tmp6);
                  tmp7 = cursor + 3;
                  tmp8 = cursor + 3;
                  tmp9 = rangeCount * 2;
                  tmp10 = tmp8 + tmp9;
                  tmp11 = runtime.safeCall(nfaInts.slice(tmp7, tmp10));
                  tmp12 = globalThis.Object.freeze([
                    0,
                    target,
                    tmp11
                  ]);
                  runtime.safeCall(edges.push(tmp12));
                  tmp13 = rangeCount * 2;
                  tmp14 = 3 + tmp13;
                  tmp15 = cursor + tmp14;
                  cursor = tmp15;
                  continue lbl1
                }
                tmp16 = cursor + 2;
                tmp17 = nfaInts.at(tmp16) - 1;
                tmp18 = globalThis.Object.freeze([
                  1,
                  target,
                  tmp17
                ]);
                runtime.safeCall(edges.push(tmp18));
                tmp19 = cursor + 3;
                cursor = tmp19;
                continue lbl1;
              }
              break;
            }
            runtime.safeCall(states.push(edges));
            continue lbl
          }
          break;
        }
        opsInts = StrPat.decodeInts(sections.at(3));
        opsPool = [];
        opsCount = opsInts.at(0);
        cursor = 1;
        lbl1: while (true) {
          let scrut1, len, tmp4, tmp5, tmp6, tmp7, tmp8, tmp9;
          scrut1 = opsPool.length < opsCount;
          if (scrut1 === true) {
            len = opsInts.at(cursor);
            tmp4 = cursor + 1;
            tmp5 = cursor + 1;
            tmp6 = tmp5 + len;
            tmp7 = runtime.safeCall(opsInts.slice(tmp4, tmp6));
            runtime.safeCall(opsPool.push(tmp7));
            tmp8 = 1 + len;
            tmp9 = cursor + tmp8;
            cursor = tmp9;
            continue lbl1
          }
          break;
        }
        tmp = StrPat.decodeInts(sections.at(1));
        tmp1 = StrPat.decodeInts(sections.at(4));
        tmp2 = StrPat.decodeBits(sections.at(5));
        scrut = header.length > 7;
        if (scrut === true) {
          tmp3 = header.at(7);
          return StrPat.Program(stateCount, header.at(1), header.at(2), header.at(3), header.at(4), header.at(6), tmp, states, opsPool, tmp1, tmp2, tmp3)
        }
        return StrPat.Program(stateCount, header.at(1), header.at(2), header.at(3), header.at(4), header.at(6), tmp, states, opsPool, tmp1, tmp2, -1);
      }
      static getProgram(table) {
        let scrut, prog;
        scrut = runtime.safeCall(StrPat.programs.has(table));
        if (scrut === true) {
          return runtime.safeCall(StrPat.programs.get(table))
        }
        prog = StrPat.decodeProgram(table);
        runtime.safeCall(StrPat.programs.set(table, prog));
        return prog;
      }
      static decodeMatcher(table) {
        let sections, header, tmp, tmp1;
        sections = runtime.safeCall(table.split(";"));
        header = StrPat.decodeInts(sections.at(0));
        tmp = StrPat.decodeInts(sections.at(1));
        tmp1 = StrPat.decodeInts(sections.at(2));
        return StrPat.Matcher(header.at(0), header.at(1), tmp, tmp1, sections.at(3))
      }
      static getMatcher(table) {
        let scrut, matcher;
        scrut = runtime.safeCall(StrPat.matchers.has(table));
        if (scrut === true) {
          return runtime.safeCall(StrPat.matchers.get(table))
        }
        matcher = StrPat.decodeMatcher(table);
        runtime.safeCall(StrPat.matchers.set(table, matcher));
        return matcher;
      }
      static classOf(prog, unit) {
        let bounds, i;
        bounds = prog.bounds;
        i = 0;
        lbl: while (true) {
          let tmp, tmp1, tmp2;
          tmp = i < bounds.length;
          if (tmp === true) {
            tmp1 = bounds.at(i) <= unit;
            if (tmp1 === true) {
              tmp2 = i + 1;
              i = tmp2;
              continue lbl
            }
          }
          break;
        }
        return i
      }
      static viable(prog, revState, state) {
        let tmp, tmp1;
        tmp = revState * prog.stateCount;
        tmp1 = tmp + state;
        return prog.viability.at(tmp1)
      }
      static unitInRanges(ranges, unit) {
        let i;
        i = 0;
        lbl: while (true) {
          let scrut, tmp, tmp1, tmp2, tmp3;
          scrut = i < ranges.length;
          if (scrut === true) {
            tmp = ranges.at(i) <= unit;
            if (tmp === true) {
              tmp2 = i + 1;
              tmp1 = unit <= ranges.at(tmp2);
              if (tmp1 === true) {
                return true
              }
              tmp3 = i + 2;
              i = tmp3;
              continue lbl;
            }
            tmp3 = i + 2;
            i = tmp3;
            continue lbl;
          }
          break;
        }
        return false
      }
      static matchWhole(table, input) {
        let tmp;
        tmp = StrPat.getMatcher(table);
        return StrPat.matchDecoded(tmp, input)
      }
      static matchDecoded(matcher, input) {
        let rev, i, tmp;
        rev = matcher.seedRev;
        i = input.length - 1;
        lbl: while (true) {
          let scrut, tmp1, tmp2, tmp3, tmp4, tmp5;
          scrut = i >= 0;
          if (scrut === true) {
            tmp1 = rev * matcher.classCount;
            tmp2 = runtime.safeCall(input.charCodeAt(i));
            tmp3 = StrPat.classOf(matcher, tmp2);
            tmp4 = tmp1 + tmp3;
            rev = matcher.revTrans.at(tmp4);
            tmp5 = i - 1;
            i = tmp5;
            continue lbl
          }
          break;
        }
        tmp = runtime.safeCall(matcher.starts.charCodeAt(rev));
        return tmp === 49
      }
      static checkedResult(value) {
        let scrut;
        scrut = Runtime.curEffect !== null;
        if (scrut === true) {
          Runtime.curEffect = null;
          throw runtime.safeCall(globalThis.Error("Effects cannot escape a compiled string pattern transform."))
        }
        return value;
      }
      static suspendCall(action, args) {
        let scope41$cap;
        scope41$cap = new Capture$scope411(undefined, undefined);
        scope41$cap.ready$0 = false;
        scope41$cap.result$1 = null;
        return lambda$2(scope41$cap, StrPat, action, args)
      }
      static suspendFold(seed, step, depth, remaining) {
        let output1, binding, scope43$cap;
        scope43$cap = new Capture$scope431(undefined, undefined, undefined);
        scope43$cap.done$0 = -1;
        scope43$cap.value$1 = null;
        scope43$cap.previous$2 = runtime.Unit;
        output1 = output$(scope43$cap, StrPat, seed, step, depth);
        binding = lambda$3(scope43$cap, StrPat, seed, step, depth);
        if (remaining === null) {
          return [
            output1,
            binding
          ]
        }
        return [
          output1,
          remaining,
          binding
        ];
      }
      static force(root) {
        let stack;
        stack = [
          root
        ];
        lbl: while (true) {
          let scrut, node, i, args, scrut1, scrut2, scrut3, child, scrut4, action, tmp, tmp1, tmp2, tmp3, tmp4;
          scrut = stack.length > 0;
          if (scrut === true) {
            tmp = stack.length - 1;
            node = stack.at(tmp);
            i = node.next;
            args = node.args;
            scrut1 = i < 0;
            if (scrut1 === true) {
              runtime.safeCall(stack.pop());
              continue lbl
            }
            scrut2 = i < args.length;
            if (scrut2 === true) {
              scrut3 = args.at(i);
              if (scrut3 instanceof StrPat.Pending.class) {
                child = scrut3;
                scrut4 = child.next < 0;
                if (scrut4 === true) {
                  args[i] = child.result;
                  tmp1 = node.next + 1;
                  node.next = tmp1;
                  continue lbl
                }
                runtime.safeCall(stack.push(child));
                continue lbl;
              }
              tmp2 = node.next + 1;
              node.next = tmp2;
              continue lbl;
            }
            action = node.action;
            if (action === null) {
              tmp3 = args.at(0) + args.at(1);
            } else {
              tmp3 = runtime.safeCall(action.apply(null, args));
            }
            tmp4 = StrPat.checkedResult(tmp3);
            node.result = tmp4;
            node.next = -1;
            runtime.safeCall(stack.pop());
            continue lbl;
          }
          break;
        }
        return root.result
      }
      static suspendValue(value) {
        let node;
        if (value instanceof StrPat.Pending.class) {
          node = value;
          return lambda$4(StrPat, node)
        }
        return lambda$5(value);
      }
      static parseRun(table, actions, input, prefix) {
        let tmp;
        tmp = StrPat.getProgram(table);
        return StrPat.parseDecoded(tmp, actions, input, prefix)
      }
      static parseDecoded(prog, actions, input, prefix) {
        let revArr, rev, i, scrut, gen, visited, parentState, parentOps, valStack, markStack, bindings, readSlot, execValueOp, runFrameOps, scrut1, result, s, frames, tmp, tmp1, tmp2, tmp3, tmp4, tmp5, scope53$cap;
        scope53$cap = new Capture$scope531(undefined, undefined, undefined);
        if (prefix === true) {
          tmp = prog.prefixLimit >= 0;
          if (tmp === true) {
            tmp1 = prog.prefixLimit < input.length;
            if (tmp1 === true) {
              tmp2 = prog.prefixLimit;
            } else {
              tmp2 = input.length;
            }
          } else {
            tmp1 = false;
            tmp2 = input.length;
          }
        } else {
          tmp2 = input.length;
        }
        revArr = [];
        rev = prog.seedRev;
        runtime.safeCall(revArr.push(rev));
        i = tmp2 - 1;
        lbl: while (true) {
          let scrut2, tmp6, tmp7, tmp8, tmp9, tmp10;
          scrut2 = i >= 0;
          if (scrut2 === true) {
            tmp6 = rev * prog.classCount;
            tmp7 = runtime.safeCall(input.charCodeAt(i));
            tmp8 = StrPat.classOf(prog, tmp7);
            tmp9 = tmp6 + tmp8;
            rev = prog.revTrans.at(tmp9);
            runtime.safeCall(revArr.push(rev));
            tmp10 = i - 1;
            i = tmp10;
            continue lbl
          }
          break;
        }
        scrut = StrPat.viable(prog, revArr.at(tmp2), prog.start);
        if (scrut === false) {
          return null
        }
        scope53$cap.cur$0 = prog.start;
        scope53$cap.pos$1 = 0;
        gen = 0;
        visited = globalThis.Object.freeze(new globalThis.Map(undefined));
        parentState = globalThis.Object.freeze(new globalThis.Map(undefined));
        parentOps = globalThis.Object.freeze(new globalThis.Map(undefined));
        valStack = [];
        markStack = [];
        frames = [];
        bindings = globalThis.Object.freeze(new globalThis.Map(undefined));
        scope53$cap.remStart$2 = tmp2;
        readSlot = lambda$11(bindings);
        execValueOp = lambda$10(scope53$cap, StrPat, actions, input, valStack, markStack, bindings, readSlot);
        runFrameOps = lambda$9(execValueOp);
        lbl1: while (true) {
          let scrut2, committed, stack, tmp6;
          scrut2 = scope53$cap.cur$0 !== prog.accept;
          if (scrut2 === true) {
            let state;
            tmp6 = gen + 1;
            gen = tmp6;
            runtime.safeCall(visited.set(scope53$cap.cur$0, tmp6));
            stack = [];
            state = scope53$cap.cur$0;
            lambda11(prog, stack, state);
            committed = false;
            lbl2: while (true) {
              let scrut3, item, source, edge, scrut4, target, scrut5, tmp7, tmp8, tmp9, tmp10, tmp11, tmp12, tmp13, tmp14, tmp15, tmp16, tmp17, tmp18, tmp19;
              if (committed === false) {
                scrut3 = stack.length === 0;
                if (scrut3 === true) {
                  throw runtime.safeCall(globalThis.Error("StrPat: no viable transition (this is a compiler bug)"))
                }
                tmp7 = stack.length - 1;
                item = stack.at(tmp7);
                runtime.safeCall(stack.pop());
                source = item.at(0);
                edge = item.at(1);
                scrut4 = edge.at(0) === 0;
                if (scrut4 === true) {
                  tmp8 = scope53$cap.pos$1 < tmp2;
                  if (tmp8 === true) {
                    tmp10 = runtime.safeCall(input.charCodeAt(scope53$cap.pos$1));
                    tmp9 = StrPat.unitInRanges(edge.at(2), tmp10);
                    if (tmp9 === true) {
                      tmp12 = scope53$cap.pos$1 + 1;
                      tmp13 = tmp2 - tmp12;
                      tmp11 = StrPat.viable(prog, revArr.at(tmp13), edge.at(1));
                      if (tmp11 === true) {
                        let runOps;
                        runOps = lambda$8(prog, bindings, execValueOp, runFrameOps, frames);
                        lambda10(scope53$cap, parentState, parentOps, runOps, source);
                        scope53$cap.cur$0 = edge.at(1);
                        tmp14 = scope53$cap.pos$1 + 1;
                        scope53$cap.pos$1 = tmp14;
                        committed = true;
                        continue lbl2
                      }
                      continue lbl2;
                    }
                    continue lbl2;
                  }
                  continue lbl2;
                }
                target = edge.at(1);
                scrut5 = target === prog.accept;
                if (scrut5 === true) {
                  if (prefix === false) {
                    tmp15 = scope53$cap.pos$1 === tmp2;
                    if (tmp15 === true) {
                      let runOps;
                      runtime.safeCall(parentState.set(target, source));
                      runtime.safeCall(parentOps.set(target, edge.at(2)));
                      runOps = lambda$8(prog, bindings, execValueOp, runFrameOps, frames);
                      lambda10(scope53$cap, parentState, parentOps, runOps, target);
                      scope53$cap.cur$0 = target;
                      committed = true;
                      continue lbl2
                    }
                    continue lbl2;
                  }
                  {
                    let runOps;
                    runtime.safeCall(parentState.set(target, source));
                    runtime.safeCall(parentOps.set(target, edge.at(2)));
                    runOps = lambda$8(prog, bindings, execValueOp, runFrameOps, frames);
                    lambda10(scope53$cap, parentState, parentOps, runOps, target);
                    scope53$cap.cur$0 = target;
                    committed = true;
                    continue lbl2;
                  }
                }
                tmp16 = runtime.safeCall(visited.get(target));
                tmp17 = tmp16 !== tmp6;
                if (tmp17 === true) {
                  tmp19 = tmp2 - scope53$cap.pos$1;
                  tmp18 = StrPat.viable(prog, revArr.at(tmp19), target);
                  if (tmp18 === true) {
                    runtime.safeCall(visited.set(target, tmp6));
                    runtime.safeCall(parentState.set(target, source));
                    runtime.safeCall(parentOps.set(target, edge.at(2)));
                    lambda11(prog, stack, target);
                    continue lbl2
                  }
                  continue lbl2;
                }
                continue lbl2;
              }
              break;
            }
            continue lbl1
          }
          break;
        }
        scrut1 = valStack.length > 0;
        if (scrut1 === true) {
          tmp3 = runtime.safeCall(valStack.pop());
        } else {
          tmp3 = input;
        }
        result = [];
        tmp4 = StrPat.suspendValue(tmp3);
        runtime.safeCall(result.push(tmp4));
        if (prefix === true) {
          tmp5 = runtime.safeCall(input.slice(scope53$cap.remStart$2));
          runtime.safeCall(result.push(tmp5));
        }
        s = 0;
        lbl2: while (true) {
          let scrut2, tmp6, tmp7, tmp8;
          scrut2 = s < prog.slotCount;
          if (scrut2 === true) {
            tmp6 = runtime.safeCall(bindings.get(s));
            tmp7 = StrPat.suspendValue(tmp6);
            runtime.safeCall(result.push(tmp7));
            tmp8 = s + 1;
            s = tmp8;
            continue lbl2
          }
          break;
        }
        return result;
      }
      static parseWhole(table, actions, input) {
        return StrPat.parseRun(table, actions, input, false)
      }
      static parsePrefix(table, actions, input) {
        return StrPat.parseRun(table, actions, input, true)
      }
      toString() { return runtime.render(this); }
      static [definitionMetadata] = ["class", "StrPat"];
    });
    Runtime.render = ("default" in Rendering ? Rendering.default : Rendering).render;
    (class TraceLogger {
      static {
        Runtime.TraceLogger = this
      }
      static #enabled;
      static #indentLvl;
      static get enabled() { return TraceLogger.#enabled; }
      static set enabled(value) { TraceLogger.#enabled = value; }
      static get indentLvl() { return TraceLogger.#indentLvl; }
      static set indentLvl(value) { TraceLogger.#indentLvl = value; }
      static {
        TraceLogger.#enabled = false;
        TraceLogger.#indentLvl = 0;
      }
      static indent() {
        let scrut, prev, tmp;
        scrut = TraceLogger.enabled;
        if (scrut === true) {
          prev = TraceLogger.indentLvl;
          tmp = prev + 1;
          TraceLogger.indentLvl = tmp;
          return prev
        }
        return runtime.Unit;
      }
      static resetIndent(n) {
        let scrut;
        scrut = TraceLogger.enabled;
        if (scrut === true) {
          TraceLogger.indentLvl = n;
          return runtime.Unit
        }
        return runtime.Unit;
      }
      static log(msg) {
        let scrut, tmp, tmp1, tmp2, tmp3, tmp4;
        scrut = TraceLogger.enabled;
        if (scrut === true) {
          tmp = runtime.safeCall(("| ").repeat(TraceLogger.indentLvl));
          tmp1 = runtime.safeCall(("  ").repeat(TraceLogger.indentLvl));
          tmp2 = "\n" + tmp1;
          tmp3 = runtime.safeCall(msg.replaceAll("\n", tmp2));
          tmp4 = tmp + tmp3;
          return runtime.safeCall(globalThis.console.log(tmp4))
        }
        return runtime.Unit;
      }
      toString() { return runtime.render(this); }
      static [definitionMetadata] = ["class", "TraceLogger"];
    });
    Runtime.#curEffect = null;
    Runtime.#resumeValue = null;
    Runtime.#resumeArr = null;
    Runtime.#resumeIdx = null;
    Runtime.#resumePc = -1;
    (class FatalEffect {
      static {
        globalThis.Object.freeze(new this)
      }
      constructor() {
        Runtime.FatalEffect = this;
        Object.defineProperty(this, "class", {
          value: FatalEffect
        });
      }
      toString() { return runtime.render(this); }
      static [definitionMetadata] = ["object", "FatalEffect"];
    });
    (class PrintStackEffect {
      static {
        globalThis.Object.freeze(new this)
      }
      constructor() {
        Runtime.PrintStackEffect = this;
        Object.defineProperty(this, "class", {
          value: PrintStackEffect
        });
      }
      toString() { return runtime.render(this); }
      static [definitionMetadata] = ["object", "PrintStackEffect"];
    });
    Runtime.FunctionContFrame = function FunctionContFrame(next, saved) {
      return globalThis.Object.freeze(new FunctionContFrame.class(next, saved));
    };
    (class FunctionContFrame {
      static {
        Runtime.FunctionContFrame.class = this
      }
      constructor(next, saved) {
        this.next = next;
        this.saved = saved;
      }
      resume(value) {
        let i, f, argListsLength, currentArgList, scrut, argListLength, tmp, tmp1, tmp2, tmp3, tmp4, tmp5;
        i = 0;
        f = this.saved.at(0);
        argListsLength = this.saved.at(5);
        currentArgList = 6;
        Runtime.resumeValue = value;
        Runtime.resumeArr = this.saved;
        Runtime.resumePc = this.saved.at(1);
        scrut = argListsLength === 0;
        if (scrut === true) {
          runtime.safeCall(globalThis.console.log("cannot resume getters"));
        }
        lbl: while (true) {
          let scrut1, argListLength1, tmp6, tmp7, tmp8, tmp9, tmp10, tmp11, tmp12, tmp13, tmp14;
          tmp6 = argListsLength - 1;
          scrut1 = i < tmp6;
          if (scrut1 === true) {
            argListLength1 = this.saved.at(currentArgList);
            tmp7 = currentArgList + 1;
            tmp8 = currentArgList + 1;
            tmp9 = tmp8 + argListLength1;
            tmp10 = runtime.safeCall(this.saved.slice(tmp7, tmp9));
            tmp11 = runtime.safeCall(f.apply(this.saved.at(4), tmp10));
            f = tmp11;
            tmp12 = argListLength1 + 1;
            tmp13 = currentArgList + tmp12;
            currentArgList = tmp13;
            tmp14 = i + 1;
            i = tmp14;
            continue lbl
          }
          break;
        }
        argListLength = this.saved.at(currentArgList);
        tmp = currentArgList + argListLength;
        tmp1 = tmp + 2;
        Runtime.resumeIdx = tmp1;
        tmp2 = currentArgList + 1;
        tmp3 = currentArgList + 1;
        tmp4 = tmp3 + argListLength;
        tmp5 = runtime.safeCall(this.saved.slice(tmp2, tmp4));
        return runtime.safeCall(f.apply(this.saved.at(4), tmp5))
      }
      get getLocals() {
        let debugInfo, i, cur, res, i1;
        debugInfo = this.saved.at(3);
        i = 0;
        cur = 6;
        lbl: while (true) {
          let scrut, tmp, tmp1, tmp2;
          scrut = i < this.saved.at(5);
          if (scrut === true) {
            tmp = this.saved.at(cur) + 1;
            tmp1 = cur + tmp;
            cur = tmp1;
            tmp2 = i + 1;
            i = tmp2;
            continue lbl
          }
          break;
        }
        res = [];
        i1 = 1;
        lbl1: while (true) {
          let scrut, tmp, tmp1, tmp2, tmp3, tmp4;
          scrut = i1 < debugInfo.length;
          if (scrut === true) {
            tmp = i1 + 1;
            tmp1 = cur + 1;
            tmp2 = tmp1 + debugInfo.at(i1);
            tmp3 = globalThis.Object.freeze(new Runtime.LocalVarInfo.class(debugInfo.at(tmp), this.saved.at(tmp2)));
            runtime.safeCall(res.push(tmp3));
            tmp4 = i1 + 2;
            i1 = tmp4;
            continue lbl1
          }
          break;
        }
        return res;
      }
      get getNme() {
        return this.saved.at(3).at(0);
      }
      get getLoc() {
        let loc;
        loc = this.saved.at(2);
        if (loc === null) {
          return "pc=" + this.saved.at(1)
        }
        return loc;
      }
      toString() { return runtime.render(this); }
      static [definitionMetadata] = ["class", "FunctionContFrame", ["next", "saved"]];
    });
    Runtime.HandlerContFrame = function HandlerContFrame(next, nextHandler, handler) {
      return globalThis.Object.freeze(new HandlerContFrame.class(next, nextHandler, handler));
    };
    (class HandlerContFrame {
      static {
        Runtime.HandlerContFrame.class = this
      }
      constructor(next, nextHandler, handler) {
        this.next = next;
        this.nextHandler = nextHandler;
        this.handler = handler;
      }
      toString() { return runtime.render(this); }
      static [definitionMetadata] = ["class", "HandlerContFrame", ["next", "nextHandler", "handler"]];
    });
    Runtime.ContTrace = function ContTrace(next, last, nextHandler, lastHandler, resumed) {
      return globalThis.Object.freeze(new ContTrace.class(next, last, nextHandler, lastHandler, resumed));
    };
    (class ContTrace {
      static {
        Runtime.ContTrace.class = this
      }
      constructor(next, last, nextHandler, lastHandler, resumed) {
        this.next = next;
        this.last = last;
        this.nextHandler = nextHandler;
        this.lastHandler = lastHandler;
        this.resumed = resumed;
      }
      toString() { return runtime.render(this); }
      static [definitionMetadata] = ["class", "ContTrace", ["next", "last", "nextHandler", "lastHandler", "resumed"]];
    });
    Runtime.EffectSig = function EffectSig(contTrace, handler, handlerFun) {
      return globalThis.Object.freeze(new EffectSig.class(contTrace, handler, handlerFun));
    };
    (class EffectSig {
      static {
        Runtime.EffectSig.class = this
      }
      constructor(contTrace, handler, handlerFun) {
        this.contTrace = contTrace;
        this.handler = handler;
        this.handlerFun = handlerFun;
      }
      toString() { return runtime.render(this); }
      static [definitionMetadata] = ["class", "EffectSig", ["contTrace", "handler", "handlerFun"]];
    });
    (class NonLocalReturn {
      static {
        Runtime.NonLocalReturn = this
      }
      toString() { return runtime.render(this); }
      static [definitionMetadata] = ["class", "NonLocalReturn"];
    });
    Runtime.FnLocalsInfo = function FnLocalsInfo(fnName, locals) {
      return globalThis.Object.freeze(new FnLocalsInfo.class(fnName, locals));
    };
    (class FnLocalsInfo {
      static {
        Runtime.FnLocalsInfo.class = this
      }
      constructor(fnName, locals) {
        this.fnName = fnName;
        this.locals = locals;
      }
      toString() { return runtime.render(this); }
      static [definitionMetadata] = ["class", "FnLocalsInfo", ["fnName", "locals"]];
    });
    Runtime.LocalVarInfo = function LocalVarInfo(localName, value) {
      return globalThis.Object.freeze(new LocalVarInfo.class(localName, value));
    };
    (class LocalVarInfo {
      static {
        Runtime.LocalVarInfo.class = this
      }
      constructor(localName, value) {
        this.localName = localName;
        this.value = value;
      }
      toString() { return runtime.render(this); }
      static [definitionMetadata] = ["class", "LocalVarInfo", ["localName", "value"]];
    });
    Runtime.CustomStackError = function CustomStackError(stack) {
      return globalThis.Object.freeze(new CustomStackError.class(stack));
    };
    (class CustomStackError {
      static {
        Runtime.CustomStackError.class = this
      }
      constructor(stack) {
        this.stack = stack;
      }
      toString() {
        return this.stack
      }
      [prettyPrint]() { return this.toString(); }
      static [definitionMetadata] = ["class", "CustomStackError", ["stack"]];
    });
    (class AsyncEffectMarker {
      static {
        globalThis.Object.freeze(new this)
      }
      constructor() {
        Runtime.AsyncEffectMarker = this;
        Object.defineProperty(this, "class", {
          value: AsyncEffectMarker
        });
      }
      toString() { return runtime.render(this); }
      static [definitionMetadata] = ["object", "AsyncEffectMarker"];
    });
    Runtime.#stackLimit = 0;
    Runtime.#stackDepth = 0;
    Runtime.#stackHandler = null;
    Runtime.#stackResume = null;
    (class StackDelayHandler {
      static {
        globalThis.Object.freeze(new this)
      }
      constructor() {
        Runtime.StackDelayHandler = this;
        Object.defineProperty(this, "class", {
          value: StackDelayHandler
        });
      }
      delay() {
        let lambda$here;
        lambda$here = lambda$12(Runtime);
        return Runtime.mkEffect(this, lambda$here)
      }
      toString() { return runtime.render(this); }
      static [definitionMetadata] = ["object", "StackDelayHandler"];
    });
    Runtime.Int31 = function Int31(v) {
      return globalThis.Object.freeze(new Int31.class(v));
    };
    (class Int31 {
      static {
        Runtime.Int31.class = this
      }
      constructor(v) {
        this.#v = v;
      }
      #v;
      zext() {
        let tmp, tmp1;
        tmp = runtime.safeCall(Runtime.shl(1, 31));
        tmp1 = runtime.safeCall(Runtime.bitnot(tmp));
        return runtime.safeCall(Runtime.bitand(this.#v, tmp1))
      }
      sext() {
        let tmp;
        tmp = runtime.safeCall(Runtime.shl(1, 31));
        return runtime.safeCall(Runtime.bitor(this.#v, tmp))
      }
      toString() { return runtime.render(this); }
      static [definitionMetadata] = ["class", "Int31", [null]];
    });
  }
  static get unreachable() {
    throw runtime.safeCall(globalThis.Error("unreachable"));
  }
  static assertFail(file, line) {
    let tmp, tmp1, tmp2, tmp3;
    tmp = "Assertion failed (" + file;
    tmp1 = tmp + ":";
    tmp2 = tmp1 + line;
    tmp3 = tmp2 + ")";
    throw runtime.safeCall(globalThis.Error(tmp3))
  }
  static checkArgs(functionName, expected, got) {
    let scrut, scrut1, scrut2, tmp, tmp1, tmp2, tmp3, tmp4, tmp5, tmp6, tmp7, tmp8, tmp9;
    scrut = got < expected;
    if (scrut === true) {
      scrut1 = functionName.length > 0;
      if (scrut1 === true) {
        tmp = " '" + functionName;
        tmp1 = tmp + "'";
      } else {
        tmp1 = "";
      }
      tmp2 = "Function" + tmp1;
      tmp3 = tmp2 + " expected at least ";
      tmp4 = tmp3 + expected;
      tmp5 = tmp4 + " argument";
      scrut2 = expected === 1;
      if (scrut2 === true) {
        tmp6 = "";
      } else {
        tmp6 = "s";
      }
      tmp7 = tmp5 + tmp6;
      tmp8 = tmp7 + " but got ";
      tmp9 = tmp8 + got;
      throw runtime.safeCall(globalThis.Error(tmp9))
    }
    return runtime.Unit;
  }
  static checkVariadicArgs(functionName, expected, leading, args) {
    let tmp;
    tmp = leading + args.length;
    return Runtime.checkArgs(functionName, expected, tmp)
  }
  static checkSelect(sel, nme, qual) {
    let scrut, tmp, tmp1, tmp2;
    scrut = sel === undefined;
    if (scrut === true) {
      tmp = "Access to required field '" + nme;
      tmp1 = tmp + "' yielded 'undefined'";
      throw runtime.safeCall(globalThis.Error(tmp1))
    }
    tmp2 = nme + "$__checkNotMethod";
    qual[tmp2];
    return sel;
  }
  static safeCall(x) {
    if (x === undefined) {
      return runtime.Unit
    }
    return x;
  }
  static checkCall(x) {
    if (x === undefined) {
      throw runtime.safeCall(globalThis.Error("MLscript call unexpectedly returned `undefined`, the forbidden value."))
    }
    return x;
  }
  static deboundMethod(mtdName, clsName) {
    let tmp, tmp1, tmp2, tmp3;
    tmp = "[debinding error] Method '" + mtdName;
    tmp1 = tmp + "' of class '";
    tmp2 = tmp1 + clsName;
    tmp3 = tmp2 + "' was accessed without being called.";
    throw runtime.safeCall(globalThis.Error(tmp3))
  }
  static _try(f) {
    let res, scrut, tmp;
    res = runtime.safeCall(f());
    scrut = Runtime.curEffect !== null;
    if (scrut === true) {
      tmp = Runtime.curEffect;
      Runtime.curEffect = null;
      return Runtime.EffectHandle(tmp)
    }
    return res;
  }
  static printRaw(x) {
    let rcd, tmp;
    rcd = globalThis.Object.freeze({
      indent: 2,
      breakLength: 76
    });
    tmp = runtime.safeCall(Runtime.render(x, rcd));
    return runtime.safeCall(globalThis.console.log(tmp))
  }
  static resetEffects() {
    Runtime.curEffect = null;
    Runtime.resumePc = -1;
    return runtime.Unit
  }
  static raisePrintStackEffect(showLocals) {
    return Runtime.mkEffect(Runtime.PrintStackEffect, showLocals)
  }
  static topLevelEffect(debug) {
    let tr, v, tmp, tmp1;
    tr = Runtime.curEffect;
    v = null;
    lbl: while (true) {
      let scrut, tmp2, tmp3;
      if (tr instanceof Runtime.EffectSig.class) {
        scrut = tr.handler === Runtime.PrintStackEffect;
        if (scrut === true) {
          tmp2 = Runtime.showStackTrace("Stack Trace:", tr, debug, tr.handlerFun);
          runtime.safeCall(globalThis.console.log(tmp2));
          Runtime.curEffect = null;
          tmp3 = Runtime.resume(tr.contTrace)(runtime.Unit);
          v = tmp3;
          tr = Runtime.curEffect;
          continue lbl
        }
      }
      break;
    }
    if (tr instanceof Runtime.EffectSig.class) {
      Runtime.curEffect = null;
      tmp = "Error: Unhandled effect " + tr.handler["constructor"]["name"];
      tmp1 = Runtime.showStackTrace(tmp, tr, debug, false);
      throw Runtime.CustomStackError(tmp1)
    }
    return v;
  }
  static illegalEffect(position) {
    let tmp, tmp1, tmp2, tmp3, tmp4;
    tmp = Runtime.curEffect;
    Runtime.curEffect = null;
    tmp1 = "Error: Effect " + tmp.handler["constructor"]["name"];
    tmp2 = tmp1 + " is raised ";
    tmp3 = tmp2 + position;
    tmp4 = Runtime.showStackTrace(tmp3, tmp, false, false);
    throw Runtime.CustomStackError(tmp4)
  }
  static showStackTrace(header, tr, debug, showLocals) {
    let msg, curHandler, atTail;
    msg = header;
    curHandler = tr.contTrace;
    atTail = true;
    if (debug === true) {
      lbl: while (true) {
        let scrut, cur, scrut1, tmp, tmp1;
        scrut = curHandler !== null;
        if (scrut === true) {
          cur = curHandler.next;
          lbl1: while (true) {
            let scrut2, curLocals, loc, scrut3, tmp2, tmp3, tmp4, tmp5, tmp6, tmp7, tmp8, tmp9, tmp10;
            scrut2 = cur !== null;
            if (scrut2 === true) {
              curLocals = cur.getLocals;
              loc = cur.getLoc;
              if (showLocals === true) {
                scrut3 = curLocals.length > 0;
                if (scrut3 === true) {
                  tmp2 = runtime.safeCall(curLocals.map(lambda));
                  tmp3 = runtime.safeCall(tmp2.join(", "));
                  tmp4 = " with locals: " + tmp3;
                } else {
                  tmp4 = "";
                }
              } else {
                tmp4 = "";
              }
              tmp5 = "\n\tat " + cur.getNme;
              tmp6 = tmp5 + " (";
              tmp7 = tmp6 + loc;
              tmp8 = tmp7 + ")";
              tmp9 = msg + tmp8;
              tmp10 = tmp9 + tmp4;
              msg = tmp10;
              cur = cur.next;
              atTail = false;
              continue lbl1
            }
            break;
          }
          curHandler = curHandler.nextHandler;
          scrut1 = curHandler !== null;
          if (scrut1 === true) {
            tmp = "\n\twith handler " + curHandler.handler["constructor"]["name"];
            tmp1 = msg + tmp;
            msg = tmp1;
            atTail = false;
            continue lbl
          }
          continue lbl;
        }
        break;
      }
      if (atTail === true) {
        return msg + "\n\tat tail position"
      }
      return msg;
    }
    return header;
  }
  static showFunctionContChain(cont, hl, vis, reps) {
    let reps1, frame, scrut, scrut1, scrut2, tmp, tmp1, tmp2, tmp3, tmp4, scope91$cap, lambda$here;
    scope91$cap = new Capture$scope911(undefined);
    reps1 = reps;
    if (cont instanceof Runtime.FunctionContFrame.class) {
      frame = cont;
      tmp = frame["constructor"]["name"] + "(pc=";
      scope91$cap.result$0 = tmp + frame.saved.at(1);
      lambda$here = lambda$13(scope91$cap, cont);
      runtime.safeCall(hl.forEach(lambda$here));
      scrut = runtime.safeCall(vis.has(cont));
      if (scrut === true) {
        tmp1 = reps + 1;
        reps1 = tmp1;
        scrut1 = tmp1 > 10;
        if (scrut1 === true) {
          throw runtime.safeCall(globalThis.Error("10 repeated continuation frame (loop?)"))
        }
        tmp2 = scope91$cap.result$0 + ", REPEAT";
        scope91$cap.result$0 = tmp2;
      } else {
        runtime.safeCall(vis.add(cont));
      }
      tmp3 = scope91$cap.result$0 + ") -> ";
      tmp4 = Runtime.showFunctionContChain(frame.next, hl, vis, reps1);
      return tmp3 + tmp4
    }
    scrut2 = cont === null;
    if (scrut2 === true) {
      return "(null)"
    }
    return "(NOT CONT)";
  }
  static showHandlerContChain(cont, hl, vis, reps) {
    let reps1, frame, scrut, scrut1, scrut2, tmp, tmp1, tmp2, tmp3, scope93$cap, lambda$here;
    scope93$cap = new Capture$scope931(undefined);
    reps1 = reps;
    if (cont instanceof Runtime.HandlerContFrame.class) {
      frame = cont;
      scope93$cap.result$0 = frame.handler["constructor"]["name"];
      lambda$here = lambda$14(scope93$cap, cont);
      runtime.safeCall(hl.forEach(lambda$here));
      scrut = runtime.safeCall(vis.has(cont));
      if (scrut === true) {
        tmp = reps + 1;
        reps1 = tmp;
        scrut1 = tmp > 10;
        if (scrut1 === true) {
          throw runtime.safeCall(globalThis.Error("10 repeated continuation frame (loop?)"))
        }
        tmp1 = scope93$cap.result$0 + ", REPEAT";
        scope93$cap.result$0 = tmp1;
      } else {
        runtime.safeCall(vis.add(cont));
      }
      tmp2 = scope93$cap.result$0 + " -> ";
      tmp3 = Runtime.showFunctionContChain(frame.next, hl, vis, reps1);
      return tmp2 + tmp3
    }
    scrut2 = cont === null;
    if (scrut2 === true) {
      return "(null)"
    }
    return "(NOT HANDLER CONT)";
  }
  static debugCont(cont) {
    let tmp, tmp1, tmp2;
    tmp = globalThis.Object.freeze(new globalThis.Map(undefined));
    tmp1 = globalThis.Object.freeze(new globalThis.Set(undefined));
    tmp2 = Runtime.showFunctionContChain(cont, tmp, tmp1, 0);
    return runtime.safeCall(globalThis.console.log(tmp2))
  }
  static debugHandler(cont) {
    let tmp, tmp1, tmp2;
    tmp = globalThis.Object.freeze(new globalThis.Map(undefined));
    tmp1 = globalThis.Object.freeze(new globalThis.Set(undefined));
    tmp2 = Runtime.showHandlerContChain(cont, tmp, tmp1, 0);
    return runtime.safeCall(globalThis.console.log(tmp2))
  }
  static debugContTrace(contTrace) {
    let contTrace1, scrut, scrut1, vis, hl, cur, tmp, tmp1, tmp2, tmp3, tmp4;
    if (contTrace instanceof Runtime.ContTrace.class) {
      contTrace1 = contTrace;
      runtime.safeCall(globalThis.console.log("resumed: ", contTrace1.resumed));
      scrut = contTrace1.last === contTrace1;
      if (scrut === true) {
        runtime.safeCall(globalThis.console.log("<last is self>"));
      }
      scrut1 = contTrace1.lastHandler === contTrace1;
      if (scrut1 === true) {
        runtime.safeCall(globalThis.console.log("<lastHandler is self>"));
      }
      vis = globalThis.Object.freeze(new globalThis.Set(undefined));
      hl = globalThis.Object.freeze(new globalThis.Map(undefined));
      tmp = globalThis.Object.freeze([
        contTrace1.last
      ]);
      tmp1 = globalThis.Object.freeze(new globalThis.Set(tmp));
      runtime.safeCall(hl.set("last", tmp1));
      tmp2 = globalThis.Object.freeze([
        contTrace1.lastHandler
      ]);
      tmp3 = globalThis.Object.freeze(new globalThis.Set(tmp2));
      runtime.safeCall(hl.set("last-handler", tmp3));
      tmp4 = Runtime.showFunctionContChain(contTrace1.next, hl, vis, 0);
      runtime.safeCall(globalThis.console.log(tmp4));
      cur = contTrace1.nextHandler;
      lbl: while (true) {
        let scrut2, tmp5;
        scrut2 = cur !== null;
        if (scrut2 === true) {
          tmp5 = Runtime.showHandlerContChain(cur, hl, vis, 0);
          runtime.safeCall(globalThis.console.log(tmp5));
          cur = cur.nextHandler;
          continue lbl
        }
        break;
      }
      return runtime.safeCall(globalThis.console.log())
    }
    runtime.safeCall(globalThis.console.log("Not a cont trace:"));
    return runtime.safeCall(globalThis.console.log(contTrace));
  }
  static debugEff(eff) {
    let eff1;
    if (eff instanceof Runtime.EffectSig.class) {
      eff1 = eff;
      runtime.safeCall(globalThis.console.log("Debug EffectSig:"));
      runtime.safeCall(globalThis.console.log("handler: ", eff1.handler["constructor"]["name"]));
      runtime.safeCall(globalThis.console.log("handlerFun: ", eff1.handlerFun));
      return Runtime.debugContTrace(eff1.contTrace)
    }
    runtime.safeCall(globalThis.console.log("Not an effect:"));
    return runtime.safeCall(globalThis.console.log(eff));
  }
  static unwind(...saved) {
    let tmp;
    tmp = new Runtime.FunctionContFrame.class(null, saved);
    Runtime.curEffect.contTrace.last.next = tmp;
    Runtime.curEffect.contTrace.last = Runtime.curEffect.contTrace.last.next;
    return runtime.Unit
  }
  static mkEffect(handler, handlerFun) {
    let res, tmp;
    tmp = new Runtime.ContTrace.class(null, null, null, null, false);
    res = new Runtime.EffectSig.class(tmp, handler, handlerFun);
    res.contTrace.last = res.contTrace;
    res.contTrace.lastHandler = res.contTrace;
    Runtime.curEffect = res;
    return runtime.Unit
  }
  static handleBlockImpl(cur, handler) {
    let handlerFrame;
    handlerFrame = new Runtime.HandlerContFrame.class(null, null, handler);
    cur.contTrace.lastHandler.nextHandler = handlerFrame;
    cur.contTrace.lastHandler = handlerFrame;
    cur.contTrace.last = handlerFrame;
    return Runtime.handleEffects(cur)
  }
  static enterHandleBlock(handler, body) {
    let tmp, scrut;
    tmp = runtime.safeCall(body());
    scrut = Runtime.curEffect === null;
    if (scrut === true) {
      return tmp
    }
    return Runtime.handleBlockImpl(Runtime.curEffect, handler);
  }
  static handleEffects(cur) {
    let cur1;
    cur1 = cur;
    lbl: while (true) {
      let effect, nxt, scrut;
      if (cur1 instanceof Runtime.EffectSig.class) {
        effect = cur1;
        nxt = Runtime.handleEffect(effect);
        scrut = cur1 === nxt;
        if (scrut === true) {
          Runtime.curEffect = cur1;
          return null
        }
        cur1 = nxt;
        continue lbl;
      }
      return cur1;
    }
  }
  static handleEffect(cur) {
    let cur1, prevHandlerFrame, scrut, handlerFrame, saved, scrut1, scrut2, tmp, old, scrut3, scrut4, scrut5, scrut6, tmp1, tmp2, tmp3, tmp4;
    cur1 = cur;
    prevHandlerFrame = cur.contTrace;
    lbl: while (true) {
      let scrut7, scrut8;
      scrut7 = prevHandlerFrame.nextHandler !== null;
      if (scrut7 === true) {
        scrut8 = prevHandlerFrame.nextHandler.handler !== cur.handler;
        if (scrut8 === true) {
          prevHandlerFrame = prevHandlerFrame.nextHandler;
          continue lbl
        }
      }
      break;
    }
    scrut = prevHandlerFrame.nextHandler === null;
    if (scrut === true) {
      return cur
    }
    handlerFrame = prevHandlerFrame.nextHandler;
    saved = new Runtime.ContTrace.class(handlerFrame.next, cur.contTrace.last, handlerFrame.nextHandler, cur.contTrace.lastHandler, false);
    scrut1 = cur.contTrace.last === handlerFrame;
    if (scrut1 === true) {
      saved.last = saved;
    }
    scrut2 = cur.contTrace.lastHandler === handlerFrame;
    if (scrut2 === true) {
      saved.lastHandler = saved;
    }
    cur.contTrace.last = handlerFrame;
    cur.contTrace.lastHandler = handlerFrame;
    handlerFrame.next = null;
    handlerFrame.nextHandler = null;
    Runtime.curEffect = null;
    old = Runtime.stackDepth;
    try {
      tmp2 = Runtime.stackDepth + 2;
      Runtime.stackDepth = tmp2;
      tmp3 = Runtime.resume(cur.contTrace);
      tmp4 = runtime.safeCall(cur.handlerFun(tmp3));
      tmp1 = tmp4;
    } finally {
      Runtime.stackDepth = old;
    }
    tmp = tmp1;
    scrut3 = Runtime.curEffect !== null;
    if (scrut3 === true) {
      cur1 = Runtime.curEffect;
      scrut4 = saved.next !== null;
      if (scrut4 === true) {
        cur1.contTrace.last.next = saved.next;
      }
      scrut5 = saved.last !== saved;
      if (scrut5 === true) {
        cur1.contTrace.last = saved.last;
      }
      scrut6 = saved.nextHandler !== null;
      if (scrut6 === true) {
        cur1.contTrace.lastHandler.nextHandler = saved.nextHandler;
        cur1.contTrace.lastHandler = saved.lastHandler;
        return cur1
      }
      return cur1;
    }
    return Runtime.resumeContTrace(saved, tmp);
  }
  static resume(contTrace) {
    return (value) => {
      let scrut, tmp;
      scrut = contTrace.resumed;
      if (scrut === true) {
        throw runtime.safeCall(globalThis.Error("Multiple resumption"))
      }
      contTrace.resumed = true;
      tmp = Runtime.resumeContTrace(contTrace, value);
      return Runtime.handleEffects(tmp);
    }
  }
  static resumeContTrace(contTrace, value) {
    let value1, cont, handlerCont;
    value1 = value;
    cont = contTrace.next;
    handlerCont = contTrace.nextHandler;
    lbl: while (true) {
      let old, scrut, effect, scrut1, scrut2, tmp, tmp1, tmp2;
      if (cont instanceof Runtime.FunctionContFrame.class) {
        Runtime.curEffect = null;
        old = Runtime.stackDepth;
        try {
          tmp1 = Runtime.stackDepth + 3;
          Runtime.stackDepth = tmp1;
          tmp2 = cont.resume(value1);
          tmp = tmp2;
        } finally {
          Runtime.stackDepth = old;
        }
        value1 = tmp;
        scrut = Runtime.curEffect !== null;
        if (scrut === true) {
          value1 = Runtime.curEffect;
        }
        if (value1 instanceof Runtime.EffectSig.class) {
          effect = value1;
          effect.contTrace.last.next = cont.next;
          effect.contTrace.lastHandler.nextHandler = handlerCont;
          scrut1 = contTrace.last !== cont;
          if (scrut1 === true) {
            effect.contTrace.last = contTrace.last;
          }
          scrut2 = handlerCont !== null;
          if (scrut2 === true) {
            effect.contTrace.lastHandler = contTrace.lastHandler;
            return value1
          }
          return value1;
        }
        cont = cont.next;
        continue lbl;
      }
      if (handlerCont instanceof Runtime.HandlerContFrame.class) {
        cont = handlerCont.next;
        handlerCont = handlerCont.nextHandler;
        continue lbl
      }
      return value1;
    }
  }
  static await(promise) {
    let lambda$here;
    lambda$here = lambda$15(Runtime, promise);
    return Runtime.mkEffect(Runtime.AsyncEffectMarker, lambda$here)
  }
  static toJsAsync(thunk) {
    let r, scrut;
    r = Runtime.enterHandleBlock(Runtime.AsyncEffectMarker, thunk);
    scrut = Runtime.curEffect !== null;
    if (scrut === true) {
      Runtime.illegalEffect("in exported async function");
      return runtime.safeCall(globalThis.Promise.resolve(r))
    }
    return runtime.safeCall(globalThis.Promise.resolve(r));
  }
  static checkDepth() {
    let tmp, tmp1;
    tmp = Runtime.stackDepth >= Runtime.stackLimit;
    if (tmp === true) {
      tmp1 = Runtime.stackHandler !== null;
      if (tmp1 === true) {
        return Runtime.stackHandler.delay()
      }
      return runtime.Unit;
    }
    return runtime.Unit;
  }
  static runStackSafe(limit, f) {
    let old, old1, old2, result, scrut, tmp, tmp1, tmp2;
    old = Runtime.stackLimit;
    try {
      Runtime.stackLimit = limit;
      old1 = Runtime.stackDepth;
      try {
        Runtime.stackDepth = 1;
        old2 = Runtime.stackHandler;
        try {
          Runtime.stackHandler = Runtime.StackDelayHandler;
          result = Runtime.enterHandleBlock(Runtime.StackDelayHandler, f);
          scrut = Runtime.curEffect !== null;
          if (scrut === true) {
            throw globalThis.Object.freeze(new globalThis.Error("Effect crossed through stack safe boundary", undefined))
          }
          lbl: while (true) {
            let scrut1, saved, scrut2, tmp3;
            scrut1 = Runtime.stackResume !== null;
            if (scrut1 === true) {
              saved = Runtime.stackResume;
              Runtime.stackResume = null;
              Runtime.stackDepth = 1;
              tmp3 = runtime.safeCall(saved(runtime.Unit));
              result = tmp3;
              scrut2 = Runtime.curEffect !== null;
              if (scrut2 === true) {
                throw globalThis.Object.freeze(new globalThis.Error("Effect crossed through stack safe boundary", undefined))
              }
              continue lbl;
            }
            break;
          }
          tmp2 = result;
        } finally {
          Runtime.stackHandler = old2;
        }
        tmp1 = tmp2;
      } finally {
        Runtime.stackDepth = old1;
      }
      tmp = tmp1;
    } finally {
      Runtime.stackLimit = old;
    }
    return tmp
  }
  toString() { return runtime.render(this); }
  static [definitionMetadata] = ["class", "Runtime"];
});
export { forceTo as _$_modulePrivate_$_forceTo };
export { continuation as _$_modulePrivate_$_continuation };
export { Runtime1 as _$_modulePrivate_$_Runtime };
export { lambda as _$_modulePrivate_$_lambda };
export { lambda1 as _$_modulePrivate_$_lambda1 };
export { lambda2 as _$_modulePrivate_$_lambda2 };
export { lambda3 as _$_modulePrivate_$_lambda3 };
export { lambda4 as _$_modulePrivate_$_lambda4 };
export { lambda5 as _$_modulePrivate_$_lambda5 };
export { lambda6 as _$_modulePrivate_$_lambda6 };
export { lambda7 as _$_modulePrivate_$_lambda7 };
export { lambda8 as _$_modulePrivate_$_lambda8 };
export { lambda9 as _$_modulePrivate_$_lambda9 };
export { lambda10 as _$_modulePrivate_$_lambda10 };
export { lambda11 as _$_modulePrivate_$_lambda11 };
export { lambda12 as _$_modulePrivate_$_lambda12 };
export { lambda13 as _$_modulePrivate_$_lambda13 };
export { lambda14 as _$_modulePrivate_$_lambda14 };
export { output as _$_modulePrivate_$_output };
export { lambda15 as _$_modulePrivate_$_lambda15 };
export { lambda16 as _$_modulePrivate_$_lambda16 };
export { lambda$ as _$_modulePrivate_$_lambda$ };
export { lambda$1 as _$_modulePrivate_$_lambda$1 };
export { Capture$scope411 as _$_modulePrivate_$_Capture$scope41 };
export { lambda$2 as _$_modulePrivate_$_lambda$2 };
export { Capture$scope431 as _$_modulePrivate_$_Capture$scope43 };
export { lambda$3 as _$_modulePrivate_$_lambda$3 };
export { output$ as _$_modulePrivate_$_output$ };
export { lambda$4 as _$_modulePrivate_$_lambda$4 };
export { lambda$5 as _$_modulePrivate_$_lambda$5 };
export { Capture$scope531 as _$_modulePrivate_$_Capture$scope53 };
export { lambda$6 as _$_modulePrivate_$_lambda$6 };
export { lambda$7 as _$_modulePrivate_$_lambda$7 };
export { lambda$8 as _$_modulePrivate_$_lambda$8 };
export { lambda$9 as _$_modulePrivate_$_lambda$9 };
export { lambda$10 as _$_modulePrivate_$_lambda$10 };
export { lambda$11 as _$_modulePrivate_$_lambda$11 };
export { lambda$12 as _$_modulePrivate_$_lambda$12 };
export { Capture$scope911 as _$_modulePrivate_$_Capture$scope91 };
export { lambda$13 as _$_modulePrivate_$_lambda$13 };
export { Capture$scope931 as _$_modulePrivate_$_Capture$scope93 };
export { lambda$14 as _$_modulePrivate_$_lambda$14 };
export { lambda$15 as _$_modulePrivate_$_lambda$15 };
export { continuation$ as _$_modulePrivate_$_continuation$ };
export default Runtime1;
