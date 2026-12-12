export default { greet: "default member" };
export const greet = "named export";
export const ImportBindings = "same name";
export const ready = Promise.resolve(42);
export let count = 0;
export function increment() {
  ++count;
}
