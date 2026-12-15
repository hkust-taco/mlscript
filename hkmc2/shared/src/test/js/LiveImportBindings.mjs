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
