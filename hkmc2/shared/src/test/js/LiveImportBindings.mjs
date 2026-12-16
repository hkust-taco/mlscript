let current;
export { current as default, current as count };

export function start(n) {
  current = n;
}

export function advance() {
  return ++current;
}

export function read() {
  return this.count;
}

export const reader = {
  get run() {
    advance();
    return x => x;
  }
};

export let handler;

export function install(n) {
  start(n);
  handler = function (value) {
    return this.count + value;
  };
  // Invoking the saved method through its own "call" property would fail.
  handler.call = null;
}

export function change() {
  handler = () => -1;
  return 10;
}

export function choose(base) {
  current = { base, plus(n) { return this.base + n; } };
  return 2;
}
