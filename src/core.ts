import { argsBridge, rememberArgs } from './bridge/args.js'
import { briefAhead, coreBridge, rememberCore } from './bridge/core.js'
import { keepBridge, rememberKeep } from './bridge/keep.js'
import { lookBridge, rememberLook, resultViewsAhead } from './bridge/look.js'

export type { Command } from './bridge/args.js'
export type { Act, Asked, Entry, Var } from './bridge/core.js'
export type { Exported, Link, Origin, Removal, Row, Tally } from './bridge/keep.js'
export type { Layout, Loaded } from './bridge/look.js'

/**
 * Compatibility facade over wizardry's four Truss core programs (`src/bridge/{core,args,keep,look}`).
 *
 * All program setup, platform guarding, wire encoding and `kept` caching live under `src/bridge/`.
 * Consumers may import narrow program bridges directly from `./bridge/<part>.js` or use `core.*` here.
 */
export const core = {
  /** Keep the answers in this folder from one start to the next, so that a start asks little twice. */
  remember(dir: string): void {
    rememberCore(dir)
    rememberArgs(dir)
    rememberKeep(dir)
    rememberLook(dir)
  },

  ...coreBridge,
  ...argsBridge,
  ...keepBridge,
  ...lookBridge,

  /**
   * Ask for what drawing these will ask, in one run of each program, ahead of drawing them: the
   * brief form of each value, the view of each result, collapsed, and the hint under it.
   */
  drawAhead(values: readonly string[], outputs: readonly string[]): void {
    briefAhead(values)
    resultViewsAhead(outputs)
  },
}
