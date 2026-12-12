import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import test from 'node:test';
import {runInNewContext} from 'node:vm';

const html = readFileSync(new URL('./dashboard/index.html', import.meta.url), 'utf8');
const script = html.match(/<script>([\s\S]*?)<\/script>/)[1];

function entry(id, date, name, value, unit) {
  return {commit: {id, url: '/' + id}, date, benches: [{name, value, unit}]};
}

function render(base) {
  const time = [entry('complete', 1, 'latency', 10, 'ms')];
  // Even the shortest dashboard history setting (20 commits) can hide the complete baseline.
  for (let i = 2; i <= 21; i++) time.push(entry('partial' + i, i, 'latency', 100, 'ms'));
  time.push({...entry('feature', 22, 'latency', 15, 'ms'), pr: true});
  const memory = [entry('complete', 1, 'heap', 30, 'MB'),
                  {...entry('feature', 22, 'heap', 30, 'MB'), pr: true}];
  const data = {pr: {base, number: 1, title: 'Feature'}, entries: {Time: time, Memory: memory}};
  const elements = {};
  // Capture the generated header and comparison table. The chart layout needs a browser.
  const document = {getElementById: id => elements[id] ??= {}, querySelectorAll: () => []};
  runInNewContext(script, {window: {BENCHMARK_DATA: data}, document, localStorage: {getItem: () => '20'}});
  return elements;
}

test('PR comparisons use the recorded baseline even outside the visible history', () => {
  const {meta, summary} = render('complete');
  assert.match(meta.innerHTML, /compared with hkmc2 at <a href="\/complete">/);
  assert.match(summary.innerHTML, /latency<\/a><\/td><td>10\.0 ms<\/td><td>15\.0 ms<\/td><td class="worse">\+50\.0%/);
});

test('PR pages with no recorded baseline omit comparisons with hkmc2', () => {
  const {meta, summary} = render(null);
  assert.match(meta.innerHTML, /no hkmc2 results to compare with/);
  assert.doesNotMatch(summary.innerHTML, /vs hkmc2/);
});
