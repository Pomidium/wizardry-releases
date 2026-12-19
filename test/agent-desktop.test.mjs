import assert from 'node:assert/strict'
import { test } from 'node:test'
import { existsSync, mkdtempSync, rmSync, writeFileSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { fileURLToPath } from 'node:url'
import { boot } from '../dist/index.js'

const plugin = fileURLToPath(new URL('../defaults/agent-desktop.js', import.meta.url))
const installed = existsSync(new URL('../node_modules/agent-desktop/bin/agent-desktop', import.meta.url))
function scratch(t) {
  const dir = mkdtempSync(join(tmpdir(), 'wizardry-desktop-'))
  t.after(() => rmSync(dir, { recursive: true, force: true }))
  return dir
}

test('agent-desktop ships on boot and can be switched off without touching the desktop', { skip: !installed }, async t => {
  const home = scratch(t)
  const opts = { home, cwd: home, defaults: [] }
  const first = await boot(opts)
  try {
    assert.deepEqual(first.failures, [])
    const output = await first.root.get('actions').invoke('agent_desktop', { args: ['skills','get','desktop'] })
    assert.equal(JSON.parse(output).ok, true)
    await first.plugins.unload('agent-desktop', { persist: true })
  } finally { await first.root.fiber.dispose() }
  const next = await boot(opts)
  try { assert.ok(!next.plugins.list().some(p => p.name === 'agent-desktop')) }
  finally { await next.root.fiber.dispose() }
})

test('desktop preserves argv, stdin, CLI failures and cancellation; unload retires refs', async t => {
  const home = scratch(t)
  const bin = join(home, 'fake desktop')
  writeFileSync(bin, `#!/usr/bin/env node
const args=process.argv.slice(2)
const stdin=require('node:fs').readFileSync(0,'utf8')
if(args[0]==='wait')setTimeout(()=>{},10000)
else if(args[0]==='fail'){console.log(JSON.stringify({ok:false,error:{disposition:{retry:'unsafe'}}}));process.exitCode=1}
else console.log(JSON.stringify({args,stdin,state:process.env.AGENT_DESKTOP_HOME,cwd:process.cwd()}))
`, {mode:0o700})
  const {root,plugins} = await boot({home,cwd:home,defaults:[],shipped:join(home,'empty')})
  t.after(() => root.fiber.dispose())
  const run = (args,stdin,signal) => root.get('actions').invoke('agent_desktop',{args,stdin},{cwd:home,signal})
  await plugins.load(plugin,{bin})
  const args = ['type','@s123:e3','$(touch unexpected)','--stdin']
  const first = JSON.parse(await run(args,'two words\nβ'))
  assert.deepEqual(first.args,args)
  assert.equal(first.stdin,'two words\nβ')
  assert.ok(!existsSync(join(home,'unexpected')))
  assert.ok(first.state.startsWith(home+'/tools/'))
  assert.equal(JSON.parse(await run(['status'])).state,first.state)
  assert.equal(JSON.parse(await run(['fail'])).error.disposition.retry,'unsafe')
  const cancel=new AbortController()
  const waiting=run(['wait','not-in-error'],undefined,cancel.signal)
  cancel.abort()
  await assert.rejects(waiting,e=>/ABORT_ERR/.test(e.message) && !e.message.includes('not-in-error'))
  await plugins.unload('agent-desktop')
  assert.equal(existsSync(first.state),false)
  await plugins.load(plugin,{bin})
  assert.notEqual(JSON.parse(await run(['status'])).state,first.state)
})
