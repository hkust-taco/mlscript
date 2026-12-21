import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import test from 'node:test';
import {runInNewContext} from 'node:vm';

const html = readFileSync(new URL('./dashboard/index.html', import.meta.url), 'utf8');
const script = html.match(/<script>([\s\S]*?)<\/script>/)[1];

function entry(id, date, name, value, unit) {
  return {commit: {id, url: '/' + id}, date, benches: [{name, value, unit}]};
}

function renderData(data) {
  const elements = {};
  // Capture the generated sections and comparison table. The chart layout needs a browser.
  const document = {getElementById: id => elements[id] ??= {}, querySelectorAll: () => []};
  runInNewContext(script, {window: {BENCHMARK_DATA: data}, document, localStorage: {getItem: () => '20'}});
  return elements;
}

function render(base) {
  const time = [entry('complete', 1, 'latency', 10, 'ms')];
  // Even the shortest dashboard history setting (20 commits) can hide the complete baseline.
  for (let i = 2; i <= 21; i++) time.push(entry('partial' + i, i, 'latency', 100, 'ms'));
  time.push({...entry('feature', 22, 'latency', 15, 'ms'), pr: true});
  const memory = [entry('complete', 1, 'heap', 30, 'MB'),
                  {...entry('feature', 22, 'heap', 30, 'MB'), pr: true}];
  const data = {pr: {base, number: 1, title: 'Feature'}, entries: {Time: time, Memory: memory}};
  return renderData(data);
}

test('PR comparisons use the recorded baseline even outside the visible history', () => {
  const {meta, summary} = render('complete');
  assert.match(meta.innerHTML, /compared with hkmc2 at <a href="\/complete">/);
  assert.doesNotMatch(meta.innerHTML, /The PR base changed/);
  assert.match(summary.innerHTML, /latency<\/a><\/td><td>10\.0 ms<\/td><td>15\.0 ms<\/td><td class="worse">\+50\.0%/);
});

test('A change of target at publication leaves comparisons on the tested base', () => {
  const baseChange = {tested: 'aaaaaaaa', ref: 'stack/<next>', tip: 'bbbbbbbb'};
  const {meta, summary} = renderData({pr: {base: baseChange.tested, baseChange}, entries: {Time: [
    entry(baseChange.tested, 1, 'latency', 10, 'ms'),
    {...entry('feature', 2, 'latency', 11, 'ms'), pr: true},
  ]}});
  assert.match(meta.innerHTML, /The PR base changed.*aaaaaaaa.*stack\/&lt;next&gt;.*bbbbbbbb/);
  assert.match(summary.innerHTML, /\+10\.0%/);
});

test('PR pages with no recorded baseline omit comparisons with hkmc2', () => {
  const {meta, summary} = render(null);
  assert.match(meta.innerHTML, /no measurements for the tested PR base/);
  assert.doesNotMatch(summary.innerHTML, /vs hkmc2/);
});

test('A locally measured base is labeled separately from hkmc2', () => {
  const base = entry('stack', 1, 'latency', 10, 'ms');
  base.commit.measured = true;
  const head = {...entry('feature', 2, 'latency', 11, 'ms'), pr: true};
  const {meta, summary} = renderData({pr: {base: 'stack', noiseRanges: {}}, entries: {Time: [base, head]}});
  assert.match(meta.innerHTML, /compared with PR base at <a href="\/stack">/);
  assert.match(summary.innerHTML, /\+10\.0%<\/span> vs PR base/);
  assert.doesNotMatch(summary.innerHTML, /hkmc2/);
});

test('A PR keeps the noise range from before its archived chart history', () => {
  const data = {pr: {base: 'base', noiseRanges: {latency: [90, 115]}}, entries: {
    Time: [entry('base', 1, 'latency', 100, 'ms'),
           {...entry('feature', 2, 'latency', 110, 'ms'), pr: true}],
  }};
  assert.match(renderData(data).summary.innerHTML, /<td class="same">\+10\.0%/);
});

function renderHistory(history, prValues) {
  const time = history.map((v, i) => entry('h' + i, i, 'latency', v, 'ms'));
  time.push({...entry('feature', history.length, 'latency', prValues.latency, 'ms'), pr: true});
  const memory = history.map((v, i) => entry('h' + i, i, 'run / peak RSS', 100, 'MB'));
  memory.push({...entry('feature', history.length, 'run / peak RSS', prValues.rss, 'MB'), pr: true});
  const data = {pr: {base: 'h' + (history.length - 1), number: 1, title: 'Feature'}, entries: {Time: time, Memory: memory}};
  return renderData(data).summary.innerHTML;
}

test('Changes within the recent range of hkmc2 are not marked', () => {
  // The baseline is 100, but hkmc2 measured up to 112 recently.
  const summary = renderHistory([112, 95, 100], {latency: 110, rss: 100});
  assert.match(summary, /latency<\/a><\/td><td>100 ms<\/td><td>110 ms<\/td><td class="same">\+10\.0%/);
  assert.match(renderHistory([112, 95, 100], {latency: 115, rss: 100}), /<td class="worse">\+15\.0%/);
});

test('RSS changes are never marked', () => {
  const summary = renderHistory([100], {latency: 100, rss: 143});
  assert.match(summary, /run \/ peak RSS<\/a><\/td><td>100 MB<\/td><td>143 MB<\/td><td class="same">\+43\.0%/);
});

test('A metric that falls to zero has a measurable change', () => {
  const summary = renderHistory([100], {latency: 0, rss: 100});
  assert.match(summary, /latency<\/a><\/td><td>100 ms<\/td><td>0\.0 ms<\/td><td class="better">−100\.0%/);
});

test('A change of exactly five percent is neutral in either direction', () => {
  for (const latency of [95, 105]) {
    const summary = renderHistory([100], {latency, rss: 100});
    assert.match(summary, /<td class="same">[+−]5\.0%/);
    assert.doesNotMatch(summary, /class="(?:better|worse)"/);
  }
});

test('Output sizes have their own mean and a strict ten percent threshold', () => {
  const name = 'parsing / JS output size';
  for (const [bytes, cls] of [[8900, 'better'], [9000, 'same'], [10600, 'same'], [11000, 'same'], [11100, 'worse']]) {
    const time = ['old', 'base', 'next'].map((id, i) => entry(id, i, 'time', 100, 'ms'));
    const size = [entry('base', 1, name, 10000, 'B'), entry('next', 2, name, bytes, 'B')];
    const {summary, sections} = renderData({entries: {Time: time, Size: size}});
    assert.match(sections.innerHTML, /id="size"/);
    assert.match(summary.innerHTML, /Time, geometric mean<\/div><div class="v">100\.0 /);
    assert.ok(summary.innerHTML.includes(`JS output size, geometric mean</div><div class="v">${bytes / 100}.0 `));
    assert.ok(summary.innerHTML.includes(`${bytes.toLocaleString('en-US')} B</td><td class="${cls}">`));
    assert.doesNotMatch(summary.innerHTML, /Memory, geometric mean|NaN/);
  }
});

test('Size flags ignore historical noise and compare changed sources only at the pinned SHA', () => {
  const name = 'parsing / JS output size';
  const base = entry('base', 1, name, 9000, 'B');
  base.benches[0].extra = 'old parent:8000';
  const head = {...entry('next', 2, name, 12000, 'B'), pr: true};
  const data = {pr: {base: 'base', noiseRanges: {[name]: [8000, 13000]}}, entries: {Size: [base, head]}};
  for (const extra of ['new', 'new other:10000']) {
    head.benches[0].extra = extra;
    assert.doesNotMatch(renderData(data).summary.innerHTML, /class="worse"/);
  }
  head.benches[0].extra = 'new base:10000';
  const {summary, meta} = renderData(data);
  assert.match(meta.innerHTML, /baseline compiler on the latest sources/);
  assert.match(summary.innerHTML, /10,000 B<\/td><td>12,000 B<\/td><td class="worse">\+20.0%/);
  assert.match(summary.innerHTML, /JS output size, geometric mean<\/div><div class="v">120\.0 /);
  head.benches[0].extra = 'old';
  assert.match(renderData(data).summary.innerHTML, /9,000 B<\/td><td>12,000 B<\/td><td class="worse">\+33.3%/);
});

function sizeRow(id, date, name, value, extra) {
  const row = entry(id, date, name, value, 'B');
  row.benches[0].extra = extra;
  return row;
}

const sizeTile = summary => /JS output size, geometric mean[^]*?<\/svg>/.exec(summary.innerHTML)[0];

test('The size index chains the comparison of each commit across changes of benchmark sources', () => {
  const parsing = 'parsing / JS output size';
  // The sources of parsing change at c2, where the baseline compiler emits 2,200 B for the new
  // sources, and at c4, where it rejects them. The compiler adds 10% at c1, 2,400 / 2,200 at c2
  // and 10% at c5, which multiply to +32%. The sources of nofib and its output never change.
  const history = [[1000, 'a'], [1100, 'a'], [2400, 'b c1:2200'], [2400, 'b'], [5000, 'c'], [5500, 'c']];
  const size = history.map(([value, extra], i) => {
    const row = sizeRow('c' + i, i, parsing, value, extra);
    row.benches.push({name: 'nofib / JS output size', value: 1000, unit: 'B', extra: 'n'});
    return row;
  });
  const tile = sizeTile(renderData({entries: {Size: size}}).summary);
  // The geometric mean of +32% and no change. Dropping parsing at c2 would leave 100.
  assert.match(tile, /<div class="v">114\.9 /);
  assert.match(tile, /\+4\.9%<\/span> vs previous/);
  assert.match(tile, /\+14\.9%<\/span> over 6/);
  assert.equal(/points="([^"]*)"/.exec(tile)[1].split(' ').length, 6);
});

test('The size index compares a PR run with its pinned base past runs of other sources', () => {
  const name = 'parsing / JS output size';
  const runs = [sizeRow('run1', 2, name, 1320, 'b base:1200'), sizeRow('run2', 3, name, 2200, 'c base:2000')];
  const size = [sizeRow('older', 0, name, 1000, 'a'), sizeRow('base', 1, name, 1000, 'a'),
                ...runs.map(run => ({...run, pr: true}))];
  const tile = sizeTile(renderData({pr: {base: 'base', noiseRanges: {}}, entries: {Size: size}}).summary);
  assert.match(tile, /<div class="v">110\.0 /);
  assert.match(tile, /\+10\.0%<\/span> vs hkmc2/);
  assert.match(tile, /\+10\.0%<\/span> over 4/);
});

test('Pattern size charts compare modes, scale axes and show exact bytes in tooltips', () => {
  const metric = 'patterns / JS output size';
  const row = entry('first', 1, 'ordinary / ' + metric, 12345, 'B');
  row.benches.push({name: 'compiled / ' + metric, value: 54321, unit: 'B'});
  const {sections} = renderData({entries: {Size: [row]}});
  assert.match(sections.innerHTML, /data-metric="patterns \/ JS output size" data-apps="ordinary,compiled"/);
  const {fig, unit, elements} = renderChart([row], metric, 'ordinary,compiled');
  assert.equal(unit.textContent, 'kB');
  fig.onmousemove({clientX: 50, clientY: 50});
  assert.match(elements.tip.innerHTML, /ordinary: <b>12,345 B<\/b>.*compiled: <b>54,321 B<\/b>/);
});

test('The memory tile is omitted when only RSS memory metrics exist', () => {
  const time = [entry('h0', 0, 'latency', 100, 'ms')];
  const memory = [entry('h0', 0, 'run / peak RSS', 100, 'MB')];
  const elements = renderData({entries: {Time: time, Memory: memory}});
  assert.match(elements.summary.innerHTML, /Time, geometric mean/);
  assert.doesNotMatch(elements.summary.innerHTML, /Memory, geometric mean/);
  assert.doesNotMatch(elements.summary.innerHTML, /NaN/);
});

test('Sub-microsecond times retain nanosecond precision', () => {
  const time = [entry('first', 1, 'token', 0.064, 'us')];
  assert.match(renderData({entries: {Time: time}}).summary.innerHTML, /0\.064 µs/);
});

test('Pattern timings share charts by mode and count as time across units', () => {
  const time = [entry('base', 1, 'latency', 100, 'ms'), entry('next', 2, 'latency', 100, 'ms')];
  for (const [i, row] of time.entries()) {
    for (const mode of ['ordinary', 'compiled']) {
      row.benches.push({name: mode + ' / patterns / run / JS (4 to 256)', value: i ? 8 : 1, unit: 'us'});
    }
  }
  const {summary, sections} = renderData({entries: {Time: time}});
  assert.match(sections.innerHTML, /id="patterns"/);
  assert.match(sections.innerHTML, /data-metric="patterns \/ run \/ JS \(4 to 256\)" data-apps="ordinary,compiled"/);
  assert.match(summary.innerHTML, /8\.00 µs/);
  assert.match(summary.innerHTML, /\+300\.0%<\/span> vs previous/);
});

test('Recursive functions join the existing pattern charts even with older history', () => {
  const time = [entry('base', 1, 'latency', 100, 'ms'), entry('next', 2, 'latency', 100, 'ms')];
  const size = time.map(({commit, date}) => ({commit, date, benches: []}));
  for (const [i, row] of time.entries()) {
    for (const mode of i ? ['recursive', 'ordinary', 'compiled'] : ['ordinary', 'compiled']) {
      const prefix = mode + ' / patterns / ';
      size[i].benches.push({name: prefix + 'JS output size', value: 12000, unit: 'B'});
      row.benches.push({name: prefix + 'compile / JVM warm (40 warm-ups)', value: 50, unit: 'ms'});
      row.benches.push({name: prefix + 'run / JS (4 to 256)', value: 2, unit: 'us'});
      if (mode !== 'ordinary') row.benches.push({name: prefix + 'run / JS (8192)', value: 500, unit: 'us'});
    }
  }
  const {sections} = renderData({entries: {Time: time, Size: size}});
  assert.match(sections.innerHTML, /data-app="recursive"/);
  assert.match(sections.innerHTML, /data-metric="patterns \/ JS output size" data-apps="ordinary,compiled,recursive"/);
  assert.match(sections.innerHTML, /data-metric="patterns \/ compile \/ JVM warm \(40 warm-ups\)" data-apps="ordinary,compiled,recursive"/);
  assert.match(sections.innerHTML, /data-metric="patterns \/ run \/ JS \(4 to 256\)" data-apps="ordinary,compiled,recursive"/);
  assert.match(sections.innerHTML, /data-metric="patterns \/ run \/ JS \(8192\)" data-apps="compiled,recursive"/);
});

test('String matching charts separate the runtime groups and compare both output sizes', () => {
  const time = entry('first', 1, 'typical / strings / run / JS (prefix)', 2, 'us');
  time.benches.push({name: 'stress / strings / run / JS (long remainder)', value: 4, unit: 'us'});
  const memory = entry('first', 1, 'stress / strings / compile / JVM allocated (40 warm-ups)', 10, 'MB');
  const size = entry('first', 1, 'typical / strings / JS output size', 4000, 'B');
  size.benches.push({name: 'stress / strings / JS output size', value: 8000, unit: 'B'});
  const {sections, summary} = renderData({entries: {Time: [time], Memory: [memory], Size: [size]}});
  assert.match(sections.innerHTML, /id="strings"/);
  assert.ok(sections.innerHTML.includes('data-metric="strings / JS output size" data-apps="typical,stress"'));
  assert.ok(sections.innerHTML.includes('data-metric="strings / run / JS (prefix)" data-apps="typical"'));
  assert.ok(sections.innerHTML.includes('data-metric="strings / run / JS (long remainder)" data-apps="stress"'));
  for (const row of [time, memory, size]) {
    for (const {name} of row.benches) assert.ok(summary.innerHTML.includes(`href="#strings">${name}</a>`));
  }
});

test('The worksheet RSS headline shows both changes in neutral colors', () => {
  const metric = 'worksheet / JS retained RSS';
  const {summary} = renderData({entries: {Memory: [
    entry('first', 1, metric, 100, 'MB'), entry('previous', 2, metric, 200, 'MB'),
    entry('last', 3, metric, 150, 'MB'),
  ]}});
  assert.match(summary.innerHTML, /<span class="same">−25\.0%<\/span> vs previous/);
  assert.match(summary.innerHTML, /<span class="same">\+50\.0%<\/span> over 3/);
});

test('Early JVM samples remain on the charts without affecting flags or geometric means', () => {
  function history(metric, unit, early, late) {
    const rows = [entry('base', 1, metric, 100, unit), entry('next', 2, metric, early, unit)];
    for (const [i, row] of rows.entries())
      row.benches.push({name: metric + ' (40 warm-ups)', value: i ? late : 100, unit});
    return rows;
  }
  const {summary, sections} = renderData({entries: {
    Time: history('parsing / compile / JVM warm', 'ms', 200, 110),
    Memory: history('nofib / compile / JVM allocated', 'MB', 50, 90),
  }});
  assert.match(sections.innerHTML, /JVM warm · compilations 4–11/);
  assert.match(sections.innerHTML, /JVM allocated · compilations 4–11/);
  assert.match(summary.innerHTML, /Time, geometric mean<\/div><div class="v">110\.0 /);
  assert.match(summary.innerHTML, /Memory, geometric mean<\/div><div class="v">90\.0 /);
  assert.match(summary.innerHTML, /<td class="same">\+100\.0%/);
  assert.match(summary.innerHTML, /<td class="same">−50\.0%/);
  assert.match(summary.innerHTML, /<td class="worse">\+10\.0%/);
  assert.match(summary.innerHTML, /<td class="better">−10\.0%/);
});

test('The JVM headline compares only runs with the same warm-up window', () => {
  const early = 'parsing / compile / JVM warm', late = early + ' (40 warm-ups)';
  const time = [entry('first', 1, early, 200, 'ms'), entry('next', 2, early, 200, 'ms')];
  const summary = () => renderData({entries: {Time: time}}).summary.innerHTML;
  assert.doesNotMatch(summary(), /JVM warm<\/div>|geometric mean/);
  time[0].benches.push({name: early + ' (12 warm-ups)', value: 180, unit: 'ms'});
  time[1].benches.push({name: late, value: 150, unit: 'ms'});
  assert.match(summary(), /JVM warm \(40 warm-ups\)<\/div><div class="v">150 ms/);
  assert.doesNotMatch(summary(), /NaN|−25\.0%|−16\.7%/);
  time.push(entry('last', 3, late, 165, 'ms'));
  assert.match(summary(), /\+10\.0%<\/span> vs previous/);
});

test('Allocation and retained heap charts and summary links use the memory section', () => {
  const latency = 'parsing / compile / JVM warm';
  const metrics = ['compile / JVM allocated', 'compile / JVM retained heap', 'compile / JS retained heap'];
  const {sections, summary} = renderData({entries: {
    Time: [entry('h', 1, latency, 10, 'ms')],
    Memory: metrics.map(metric => entry('h', 1, 'parsing / ' + metric, 12, 'MB')),
  }});
  const [time, memory] = sections.innerHTML.split('<h2 id="memory">');
  assert.match(time, /data-metric="compile \/ JVM warm"/);
  for (const metric of metrics) {
    assert.ok(memory.includes(`data-metric="${metric}"`));
    assert.ok(summary.innerHTML.includes(`href="#memory">parsing / ${metric}</a>`));
  }
});

function renderChart(time, metric, apps, pr) {
  const range = {checked: true};
  // Time and memory have separate legends for the same applications.
  const toggles = [0, 1].flatMap(() => apps.split(',').filter(Boolean).map(app => ({dataset: {app}})));
  const svg = {querySelector: () => ({setAttribute() {}})}, unit = {};
  const elements = {'warm-ranges': range, tip: {style: {}}};
  const fig = {dataset: {metric, apps}, clientWidth: 200, clientHeight: 150,
               querySelector: () => svg, parentNode: {querySelector: () => unit}};
  fig.getBoundingClientRect = () => ({left: 0});
  const buttons = ['1', '0'].map(zero => ({
    dataset: {zero}, setAttribute(name, value) { this[name] = value; },
    addEventListener(event, handler) { this[event] = handler; },
  }));
  const document = {getElementById: id => elements[id] ??= {},
    querySelectorAll: selector => selector === '.fig' ? [fig] : selector.includes('[data-zero]') ? buttons :
      selector.includes('[data-app]') ? toggles : []};
  const store = new Map();
  runInNewContext(script, {window: {BENCHMARK_DATA: {pr, entries: {Time: time}}}, document,
    localStorage: {getItem: key => store.get(key), setItem: (key, value) => store.set(key, value)},
    innerWidth: 800, ResizeObserver: class { observe() {} }});
  return {svg, buttons, store, range, toggles, fig, unit, elements};
}

test('Finger tree stress has separate time and allocation charts with warm ranges', () => {
  const warm = 'finger-tree-stress / compile / JVM warm (40 warm-ups)';
  const allocated = 'finger-tree-stress / compile / JVM allocated (40 warm-ups)';
  const time = entry('first', 1, warm, 900, 'ms');
  time.benches[0].range = '850 .. 950';
  const memory = entry('first', 1, allocated, 1000, 'MB');
  const {sections, summary} = renderData({entries: {Time: [time], Memory: [memory]}});
  assert.match(sections.innerHTML, /id="finger-tree"/);
  for (const name of [warm, allocated]) {
    assert.ok(summary.innerHTML.includes(`href="#finger-tree">${name}</a>`));
    assert.ok(sections.innerHTML.includes(`data-metric="${name}"`));
  }
  assert.match(sections.innerHTML, /JVM warm · compilations 41–50/);
  assert.match(sections.innerHTML, /JVM allocated · compilations 41–50/);
  assert.match(renderChart([time], warm, '').svg.innerHTML, /class="sample-range"/);
});

test('Charts start at zero, zoom to the data, and keep a finite scale for zero samples', () => {
  const time = entry('first', 1, 'latency', 100, 'ms');
  const {svg, buttons, store} = renderChart([time], 'latency', '');
  const firstTick = () => Number(svg.innerHTML.match(/text-anchor="end">([^<]+)<\/text>/)[1]);
  assert.equal(firstTick(), 0);
  assert.equal(buttons[0]['aria-pressed'], true);
  buttons[1].click();
  assert.ok(firstTick() > 0 && firstTick() < 100);
  assert.equal(store.get('perf-zero'), '0');
  time.benches[0].value = 0;
  buttons[1].click();
  assert.doesNotMatch(svg.innerHTML, /NaN|Infinity/);
  buttons[0].click();
  assert.equal(firstTick(), 0);
});

test('The baseline connects to the first PR measurement of each series and later gaps break the line', () => {
  const metric = 'compile / JVM warm (40 warm-ups)';
  const parsing = 'parsing / ' + metric, nofib = 'nofib / ' + metric;
  const base = entry('base', 1, parsing, 1400, 'ms');
  base.benches.push({name: nofib, value: 1300, unit: 'ms'});
  const time = [base, {...entry('early', 2, 'parsing / compile / JVM warm', 1600, 'ms'), pr: true},
                {...entry('first', 3, nofib, 1290, 'ms'), pr: true},
                {...entry('second', 4, parsing, 1410, 'ms'), pr: true},
                {...entry('third', 5, nofib, 1310, 'ms'), pr: true}];
  const lines = base => {
    const {svg} = renderChart(time, metric, 'parsing,nofib', {number: 1, base});
    // M starts a subpath and L connects to the preceding point.
    return Array.from(svg.innerHTML.matchAll(/<path d="([^"]*)"[^>]*stroke-dasharray=/g),
                      match => match[1].replace(/[^ML]/g, ''));
  };
  assert.deepEqual(lines('base'), ['ML', 'MLM']);
  assert.deepEqual(lines(null), ['M', 'MM']);
});

test('The current JVM window comes first and older windows keep their compilation numbers', () => {
  const metric = 'parsing / compile / JVM warm';
  const history = [entry('first', 1, metric, 10, 'ms'),
                   entry('next', 2, metric + ' (12 warm-ups)', 9, 'ms'),
                   entry('pr', 3, metric + ' (40 warm-ups)', 8, 'ms')];
  const memory = entry('pr', 3, 'parsing / compile / JVM allocated (40 warm-ups)', 2, 'MB');
  const {sections, summary} = renderData({entries: {Time: history, Memory: [memory]}});
  assert.doesNotMatch(summary.innerHTML, /NaN/);
  assert.match(sections.innerHTML, /compilations 41–50[\s\S]*compilations 4–11[\s\S]*compilations 13–16/);
  assert.match(sections.innerHTML, /type="checkbox" data-app="parsing"/);
});

test('Application selection updates chart bounds, bars and tooltips without changing summary statistics', () => {
  const metric = 'compile / JVM warm (40 warm-ups)';
  const time = entry('pair', 1, 'parsing / ' + metric, 1300, 'ms');
  time.benches[0].range = '1200 .. 1400';
  time.benches.push({name: 'nofib / ' + metric, value: 400, range: '300 .. 500', unit: 'ms'});
  const {buttons, toggles, fig, unit, elements, svg} = renderChart([time], metric, 'parsing,nofib');
  const [parsing, nofib, otherParsing] = toggles;
  const summary = elements.summary.innerHTML;
  const toggle = box => { box.checked = !box.checked; box.onchange(); };
  const barCount = () => (svg.innerHTML.match(/class="sample-range"/g) || []).length;
  assert.equal(barCount(), 2);
  assert.equal(unit.textContent, 's');
  toggle(parsing);
  assert.equal(otherParsing.checked, false);
  assert.equal(barCount(), 1);
  assert.doesNotMatch(svg.innerHTML, /var\(--s1\)/);
  assert.equal(unit.textContent, 'ms');
  buttons[1].click();
  assert.equal(parsing.checked, false);
  fig.onmousemove({clientX: 100, clientY: 80});
  assert.match(elements.tip.innerHTML, /nofib/);
  assert.doesNotMatch(elements.tip.innerHTML, /parsing/);
  toggle(nofib);
  assert.match(svg.innerHTML, /Select an application/);
  assert.equal(fig.onmousemove, null);
  toggle(otherParsing);
  assert.equal(parsing.checked, true);
  assert.equal(barCount(), 1);
  assert.doesNotMatch(svg.innerHTML, /var\(--s2\)/);
  assert.equal(elements.summary.innerHTML, summary);
});

test('Warm charts include the measured range in the scale and can hide it', () => {
  for (const metric of ['compile / JVM warm (40 warm-ups)', 'compile / JVM allocated (40 warm-ups)',
                        'compile / JVM warm', 'compile / JS warm']) {
    const time = entry('first', 1, 'parsing / ' + metric, 100, metric.includes('allocated') ? 'MB' : 'ms');
    time.benches[0].range = '80.5 .. 160';
    const {svg, buttons, range} = renderChart([time], metric, 'parsing');
    for (const b of buttons) {
      b.click();
      const bar = svg.innerHTML.match(/class="sample-range" d="[^"]*?M[\d.]+,([\d.]+)V([\d.]+)/);
      assert.ok(bar, metric);
      const median = Number(svg.innerHTML.match(/<circle [^>]*cy="([\d.]+)"/)[1]);
      assert.ok(6 <= +bar[2] && +bar[2] < median && median < +bar[1] && +bar[1] <= 130);
    }
    range.checked = false;
    range.onchange();
    assert.doesNotMatch(svg.innerHTML, /sample-range/);
  }
});

test('Missing or inconsistent ranges leave the median visible', () => {
  const metric = 'compile / JVM warm (40 warm-ups)';
  const time = entry('first', 1, 'nofib / ' + metric, 100, 'ms');
  for (const range of [undefined, '70 .. 80', '110 .. 90', '1..0 .. 200']) {
    time.benches[0].range = range;
    const {svg} = renderChart([time], metric, 'nofib');
    assert.doesNotMatch(svg.innerHTML, /sample-range|NaN|Infinity/);
    assert.match(svg.innerHTML, /<circle /);
  }
});

test('Time and memory compare the same inputs across a source change and ignore unrelated noise', () => {
  for (const [kind, unit] of [['Time', 'ms'], ['Memory', 'MB']]) {
    const name = kind === 'Time' ? 'parsing / run / JS' : 'worksheet / JS retained heap';
    const values = [[85, 'legacy'], [100, 'sha256:a'], [45, 'sha256:b base:50.00 description'],
                    [49.5, 'sha256:b description']];
    const rows = values.map(([value, extra], i) => {
      const row = entry(i === 1 ? 'base' : 'c' + i, i, name, value, unit);
      row.benches[0].extra = extra;
      return row;
    });
    const summary = n => renderData({entries: {[kind]: rows.slice(0, n)}}).summary.innerHTML;
    assert.match(summary(3), /<td class="better">−10.0%/);
    assert.match(summary(4), /<td class="worse">\+10.0%/);
    assert.match(summary(4), /<div class="v">99.0 /);
    assert.doesNotMatch(summary(4), /−50.5%|−55.0%/);
    rows[2].benches[0].extra = 'sha256:b wrong:50';
    assert.match(summary(3), /<td>–<\/td><td>45.0 .*?<td class="same">–/);
    assert.match(summary(4), /<div class="v">110.0 /);
  }
});

test('A headline tile compares each commit with the same inputs and shows the latest measurement', () => {
  const values = [[85, 'legacy'], [100, 'sha256:a'], [45, 'sha256:b base:50.00 description'], [49.5, 'sha256:b']];
  const rows = values.map(([value, extra], i) => {
    const row = entry(i === 1 ? 'base' : 'c' + i, i, 'parsing / run / JS', value, 'ms');
    row.benches[0].extra = extra;
    return row;
  });
  const tile = n => renderData({entries: {Time: rows.slice(0, n)}}).summary.innerHTML
    .match(/Run time, emitted JS<\/div>(.*?)<svg/s)[1].replace(/<[^>]+>/g, '').trim();
  // The sources of `c2` halve the run time. The compiler of `base` takes 50 ms on them.
  assert.match(tile(3), /^45\.0 ms\s+−10\.0% vs previous · −10\.0% over 3$/);
  assert.match(tile(4), /^49\.5 ms\s+\+10\.0% vs previous · −1\.0% over 4$/);
});

test('A baseline measured for a run takes precedence over the published value of that commit', () => {
  const base = entry('base', 1, 'parsing / run / JS', 100, 'ms');
  const head = entry('head', 2, 'parsing / run / JS', 99, 'ms');
  base.benches[0].extra = 'sha256:a';
  head.benches[0].extra = 'sha256:a base:90.00 description';
  // As in compare.matching_values, for a base whose series were published after the worker measured it.
  const {summary} = renderData({entries: {Time: [base, head]}});
  assert.match(summary.innerHTML, /<td>90\.0 ms<\/td><td>99\.0 ms<\/td><td class="\w+">\+10\.0%/);
});
