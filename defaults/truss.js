// truss: the Truss skill (https://github.com/finiteloop/truss), as the `truss` action.
//
// A DEFAULT plugin, not an intrinsic one: wizardry runs the same without it. It ships in wizardry's
// `defaults/` folder and is switched on for everyone. Switch it off with `plugin_unload truss`
// (persist: true); change it by copying this file to ~/.wizardry/plugins/truss.js and editing the
// copy, which is loaded instead of this one.
//
// wizardry switches Pi's skills off, so a skill reaches the agent the only way anything does here:
// as an action. The rules below sit in the action's description, so they are in front of the agent
// in every session; calling the action returns them again with what Truss's own skill says and
// where its manual is.
//
// It also makes Truss the default: the description tells the agent to write in Truss whatever Truss
// can express, and to keep other languages for what Truss cannot reach or a codebase or user that
// wants one. Until December 2026 that was Bend, and the `bend` default said it.
//
// This file stays JavaScript because it is one file a user copies and edits, and all it does is
// find a binary and read a file beside it, which are calls outside Truss.
//
// Truss itself is not bundled. When the binary is missing the action says how to install it.
//
// Config (optional): { bin: "/path/to/truss" }

import { existsSync, readFileSync } from 'node:fs'
import { homedir } from 'node:os'
import { delimiter, dirname, join } from 'node:path'

export const name = 'truss'

export const MANUAL = 'https://github.com/finiteloop/truss/tree/main/docs/language'

export const INSTALL = [
  'git clone https://github.com/finiteloop/truss && cd truss',
  'sh tools/install-truss.sh ~/.truss',
].join('\n  ')

export const RULES = [
  'When using Truss:',
  '- call this action to learn it, and read the manual it names',
  '- state what must hold as `ensures` (and `terminates`) on the function it is about',
  '- run `truss check` and `truss test` before committing',
  '- whole numbers only: count in the smallest unit instead of using a fraction',
].join('\n')

/**
 * Truss is the language wizardry writes in unless there is a reason not to. Like the rules, this
 * reaches the agent the only way anything does here: in the action's description, in every session.
 */
export const DEFAULT = [
  'Truss is your default language: write in it everything it can express (logic, data, parsing, decisions).',
  'Use another only for calls into a library or platform outside Truss, for a codebase already in one',
  '(follow it; a Truss package builds to a program that JavaScript asks by running it), or when the user asks.',
  'When you do not use Truss for something it could express, say why.',
].join(' ')

/** What a program asked from JavaScript needs to know, learned the expensive way. */
export const NOTES = [
  'What bites:',
  '- Truss builds for aarch64-apple-darwin, aarch64-unknown-linux-gnu and x86_64-unknown-linux-gnu only: `truss lock --offline --target <t>` once per target, then `truss build <package> --target <t> --offline --locked -o <file>`. Commit the programs where the user has no Truss.',
  '- A package is a folder with `package.truss`; input is read with `Files.read_input` (`requires Files from "truss/io/files" version "1.0.0"` and `bind Files to provider "truss/io/files/local" version "1.0.0"`), output written with `write_byte`, which reaches the caller when the program exits.',
  '- One `ensures` per function (join several with `and`, each in parentheses); no `else if` in a clause; an enum is not compared with `==` there, use `match`.',
  '- A function takes at most eight parameters; `from` and `to` are keywords; one that answers nothing is declared `-> ()`; a `Storage` is released on every path.',
].join('\n')

/** The truss binary: the configured one, the one on PATH, or the installer's ~/.truss/bin/truss. */
export function findTruss(configured) {
  if (configured) return existsSync(configured) ? configured : undefined
  const dirs = (process.env.PATH ?? '').split(delimiter).filter(Boolean)
  dirs.push(join(process.env.TRUSS_HOME || join(homedir(), '.truss'), 'bin'))
  return dirs.map((dir) => join(dir, 'truss')).find((path) => existsSync(path))
}

/** The skill an install of Truss carries beside its binary, or nothing. */
function skill(bin) {
  try {
    return readFileSync(join(dirname(bin), '..', 'share', 'truss', 'skills', 'truss-package-author', 'SKILL.md'), 'utf8').replace(/^---\n[\s\S]*?\n---\n/, '').trim()
  } catch {
    return ''
  }
}

export function apply(ctx, config) {
  ctx.actions.register({
    name: 'truss',
    title: 'guide',
    description:
      `The Truss skill: a systems language whose functions declare what they return, change and require, checked at every build. ${DEFAULT}\n${RULES}\n` +
      'Returns these rules, where the truss binary is (or how to install it), what bites, and where the manual is. Call it before reading or writing Truss code.',
    parameters: { type: 'object', properties: {} },
    async execute() {
      const bin = findTruss(config?.bin ? String(config.bin) : undefined)
      if (!bin) {
        return `${RULES}\n\n${DEFAULT}\n\nTruss is not installed. Install it with (needs Rust; about ten minutes):\n  ${INSTALL}\nThe binary is then ~/.truss/bin/truss. The manual: ${MANUAL}`
      }
      const onPath = (process.env.PATH ?? '').split(delimiter).some((dir) => join(dir, 'truss') === bin)
      const where = onPath ? `truss is on PATH (${bin}).` : `truss is not on PATH: call it as ${bin}`
      return [RULES, DEFAULT, where, `The manual (chapters 01 to 17 and three reference pages): ${MANUAL}\n\`truss --help\` lists the commands.`, NOTES, skill(bin)].filter(Boolean).join('\n\n')
    },
  })
}
