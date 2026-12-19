import { existsSync, readFileSync, rmSync, statSync } from 'node:fs'
import { join } from 'node:path'
import type { Context } from '@deepseek-ai/cordis'
import { coreBridge as core } from '../bridge/core.js'
import { APP_DIR, updateInBackground } from '../update.js'

export { APP_DIR, SCRIPT, managed, updateCommand, updateInBackground, updateNow, updateQuietly } from '../update.js'

export interface UpdateConfig {
  /** The checkout to keep current. Default: the one this wizardry runs from. */
  app?: string
  /** Time between checks while a session sits open. Default fifteen minutes. */
  intervalMs?: number
}

/**
 * Keeps wizardry current. On every start, every time the agent finishes a task, and every fifteen
 * minutes in between, it checks the repo in the background and builds a new version there. An open
 * session then starts again on the new code as soon as the agent is idle, with the same
 * conversation, plugins and half-typed prompt. It gives the agent no actions.
 *
 * Turn it off with `wizardry update off`, `plugin_unload update` with `persist: true`, or
 * WIZARDRY_NO_UPDATE=1 for one run.
 */
export const update = {
  name: 'update',
  inject: ['plugins'],
  apply(ctx: Context, config: UpdateConfig = {}) {
    const home = ctx.plugins.home
    const app = config?.app ?? APP_DIR
    if (!existsSync(join(app, '.git'))) return

    /** The line the last background run left, read once. */
    const notice = () => {
      const file = join(home, 'update-notice')
      if (!existsSync(file)) return undefined
      const text = readFileSync(file, 'utf8').trim()
      rmSync(file, { force: true })
      return text
    }
    const news = notice()
    if (news) process.stderr.write(`${core.updateSaid(news)}\n`)

    if (process.env.WIZARDRY_NO_UPDATE === '1' || process.env.IZARDRY_NO_UPDATE === '1') return
    // A version built since this session started, by this check or by another session's: move onto it.
    const started = Date.now()
    const built = join(app, '.git', 'wizardry-built')
    const ready = () => {
      try {
        if (statSync(built).mtimeMs > started) ctx.root.get('pi')?.restartWhenIdle(core.carriedOn(notice()))
      } catch {}
    }
    const check = () => {
      try {
        updateInBackground(app, home).on('exit', ready)
      } catch {}
    }
    check()
    ctx.on('task/end', check)
    const timer = setInterval(check, config?.intervalMs ?? 15 * 60 * 1000)
    timer.unref()
    ctx.effect(() => () => clearInterval(timer))
  },
}
