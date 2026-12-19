import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'
import { join } from 'node:path'
import { test } from 'node:test'

test('the header draws the wizard cap and fits any width', async () => {
  const { HAT, Header } = await import('../dist/look.js')
  const { visibleWidth } = await import('@earendil-works/pi-tui')
  const { initTheme } = await import('@earendil-works/pi-coding-agent')
  initTheme('dark', false) // Pi's key hints color themselves with its current theme
  const plain = { fg: (_color, text) => text, bold: (text) => text }
  const header = new Header(plain)
  for (const width of [200, 100, 60, 44, 20, 8]) {
    for (const expanded of [false, true]) {
      header.setExpanded(expanded)
      const rows = header.render(width)
      for (const row of rows) assert.ok(visibleWidth(row) <= width, `${visibleWidth(row)} columns in a width of ${width}`)
      if (width >= 21) for (const line of HAT) assert.ok(rows.some((row) => row.includes(line.trimEnd())), 'the whole cap is drawn')
    }
  }
  header.setExpanded(false)
  const rows = header.render(100)
  assert.equal(rows.length, HAT.length, 'collapsed, the text sits beside the cap')
  assert.match(rows.join('\n'), /wizardry v\d/)
  header.setExpanded(true)
  assert.ok(header.render(100).length > HAT.length)

  const loaded = [
    { name: 'fs', source: 'builtin:fs', state: 'active' },
    { name: 'claude-mem', source: '/home/plugins/claude-mem.js', state: 'active' },
    { name: 'self', source: 'builtin:self', state: 'pending' },
  ]
  const listing = new Header(plain, () => loaded)
  assert.deepEqual(listing.render(100).slice(HAT.length), ['', '[Plugins]', '  fs, claude-mem, self (pending)'])
  loaded.pop()
  assert.equal(listing.render(100).at(-1), '  fs, claude-mem', 'the list follows what is loaded')
  listing.setExpanded(true)
  assert.ok(listing.render(100).includes('  fs          builtin:fs'))
  for (const width of [20, 8]) for (const row of listing.render(width)) assert.ok(visibleWidth(row) <= width)
})

test('the cap twinkles in blues and greys, and only while it is on screen', async () => {
  const { HAT, HAT_FRAMES, HAT_INTERVAL_MS, hatFrame, hatLines, Header, SMALL_HAT, workingIndicator } = await import('../dist/look.js')
  const { visibleWidth } = await import('@earendil-works/pi-tui')
  assert.deepEqual(hatFrame(0), HAT, 'still, it is the plain logo')
  assert.deepEqual(hatFrame(HAT_FRAMES), HAT, 'and it comes back round to it')
  const frames = Array.from({ length: HAT_FRAMES }, (_, i) => hatFrame(i))
  assert.equal(new Set(frames.map((rows) => rows.join('\n'))).size, HAT_FRAMES, 'every frame differs')
  for (const rows of frames) assert.deepEqual(rows.map((row) => row.length), HAT.map((row) => row.length))

  const used = new Set()
  const theme = { fg: (color, text) => (used.add(color), text), bold: (text) => text }
  for (let i = 0; i < HAT_FRAMES; i++) hatLines(theme, i)
  const working = workingIndicator(theme)
  assert.deepEqual([...used].sort(), ['accent', 'dim', 'mdLink', 'text'], 'no gold, green or red')
  // Bend proves the caps are drawn in these four theme colors and no other (LAWS.bend,
  // caps_are_blue_and_grey). What no proof reaches is the theme files: in both, each of the four
  // is a blue, or so unsaturated that it is a grey.
  const { THEME_DIR, THEME_PAIR } = await import('../dist/look.js')
  for (const name of THEME_PAIR.split('/')) {
    const file = JSON.parse(readFileSync(join(THEME_DIR, `${name}.json`), 'utf8'))
    for (const color of used) {
      const value = file.vars[file.colors[color]] ?? file.colors[color]
      const [, hue, saturation] = /^okhsl\((\d+) (\d+)% \d+%\)$/.exec(value).map(Number)
      assert.ok(saturation <= 15 || (hue >= 235 && hue <= 265), `${name}: ${color} is ${value}, neither a blue nor a grey`)
    }
  }
  assert.deepEqual(working.frames, SMALL_HAT)
  assert.equal(new Set(SMALL_HAT.map((row) => visibleWidth(row))).size, 1, 'the message beside the small cap does not jump')
  assert.ok(SMALL_HAT.every((row) => row.startsWith('_/\\_')) && new Set(SMALL_HAT).size === SMALL_HAT.length)

  const { mock } = await import('node:test')
  mock.timers.enable({ apis: ['setInterval'] })
  try {
    const tui = { previousViewportTop: 0, renders: 0, requestRender() { this.renders++ } }
    const header = new Header(theme, undefined, tui)
    const cap = () => header.render(100).slice(0, HAT.length).map((row) => row.slice(1, 1 + HAT[0].length))
    assert.deepEqual(cap(), HAT)
    mock.timers.tick(HAT_INTERVAL_MS)
    assert.deepEqual(cap(), hatFrame(1))
    assert.equal(tui.renders, 1)
    tui.previousViewportTop = 5 // the cap has scrolled away: redrawing it would repaint the whole scrollback
    mock.timers.tick(HAT_INTERVAL_MS * 3)
    assert.deepEqual([cap(), tui.renders], [hatFrame(1), 1])
    delete tui.previousViewportTop // a pi-tui that no longer says where the viewport is
    mock.timers.tick(HAT_INTERVAL_MS)
    assert.equal(tui.renders, 1)
    tui.previousViewportTop = 0
    mock.timers.tick(HAT_INTERVAL_MS)
    assert.equal(tui.renders, 2)
    header.dispose()
    mock.timers.tick(HAT_INTERVAL_MS * 3)
    assert.equal(tui.renders, 2, 'disposed, it stops')
  } finally {
    mock.timers.reset()
  }
})

test('the blue themes ship as a light/dark pair and Pi is pointed at them', async () => {
  const { THEME_DIR, THEME_PAIR, themeArgs } = await import('../dist/look.js')
  const [light, dark] = THEME_PAIR.split('/').map((name) => JSON.parse(readFileSync(join(THEME_DIR, `${name}.json`), 'utf8')))
  assert.deepEqual([light.name, light.appearance, dark.name, dark.appearance], ['wizardry-light', 'light', 'wizardry', 'dark'])
  for (const theme of [light, dark]) {
    assert.deepEqual(Object.keys(theme.colors), Object.keys(dark.colors))
    for (const value of [...Object.values(theme.colors), ...Object.values(theme.vars)]) {
      assert.ok(/^okhsl\(/.test(value) || value in theme.vars, `${theme.name}: "${value}" is neither a color nor a variable`)
    }
  }
  assert.deepEqual(themeArgs(['-p', 'hi']), ['--theme', THEME_DIR, '--use-theme', THEME_PAIR])
  assert.deepEqual(themeArgs(['--use-theme', 'dark']), ['--theme', THEME_DIR])
})

test('a call is named after its plugin, then the action, with its arguments beside it', async () => {
  const { actionTitle, callText, resultText } = await import('../dist/look.js')
  const { initTheme } = await import('@earendil-works/pi-coding-agent')
  initTheme('dark', false)
  const tagged = { fg: (color, text) => (color === 'accent' ? `<${text}>` : text), bold: (text) => text }

  assert.equal(actionTitle({ owner: 'cordis', name: 'plugin_load' }), 'cordis plugin load')
  assert.equal(actionTitle({ owner: 'cordis', name: 'cordis_inspect' }), 'cordis inspect')
  assert.equal(actionTitle({ owner: 'subagent', name: 'subagent_create' }), 'subagent create')
  assert.equal(actionTitle({ owner: 'dice', name: 'dice' }), 'dice')
  assert.equal(actionTitle({ owner: 'subagent', name: 'review_changes', title: 'code review' }), 'code review')
  assert.equal(actionTitle({ owner: 'fs', name: 'read', native: {} }), 'read', "Pi's own tools keep their names")

  const create = { owner: 'subagent', name: 'subagent_create' }
  const args = { role: 'reviewer', task: `line one\n${'x'.repeat(200)}`, tools: ['read', 'grep'], limit: null }
  const collapsed = callText(create, args, tagged, false)
  assert.ok(collapsed.startsWith('<subagent> create  role: reviewer · task: line one xxx'), collapsed)
  assert.ok(collapsed.endsWith('… · tools: read, grep'), 'long values are cut, and arguments left out are not shown')
  assert.ok(!collapsed.includes('\n'))
  const expanded = callText(create, args, tagged, true)
  assert.deepEqual(expanded.split('\n').slice(0, 3), ['<subagent> create', '  role: reviewer', '  task: line one'])
  assert.ok(expanded.includes('x'.repeat(200)) && expanded.endsWith('  tools: read, grep'))
  assert.equal(callText({ owner: 'cordis', name: 'cordis_inspect' }, {}, tagged, false), '<cordis> inspect')
  assert.equal(callText({ owner: 'subagent', name: 'review_changes', title: 'code review' }, { range: 'a..b' }, tagged, false), 'code review  range: a..b')

  const output = Array.from({ length: 14 }, (_, i) => `row ${i + 1}`).join('\n')
  const preview = resultText(output, tagged, false).split('\n')
  assert.deepEqual(preview.slice(0, 2), ['', 'row 1'])
  assert.match(preview.at(-1), /4 more lines/)
  assert.ok(resultText(output, tagged, true).endsWith('row 14'))
  assert.equal(resultText('', tagged, false), '')
})
