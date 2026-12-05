import { fileURLToPath } from 'node:url'
import { TARGETS, many, program } from '../truss/ask.mjs'

// wizardry's decisions are programs built for three kinds of machine. On any other there is
// nothing to ask, so it says so and ends, before anything is asked. These words are the one
// text of wizardry's that is not in Truss: where they are needed, no Truss program can run.
if (!TARGETS[`${process.platform}-${process.arch}`]) {
  const installer = fileURLToPath(new URL('../install.sh', import.meta.url))
  process.stderr.write([
    `wizardry now runs on Apple-silicon Macs and on Linux (ARM64 and x86-64) only: its core is built for those machines, and this one is ${process.platform} ${process.arch}.`,
    `The last version that runs here stays available. To go back to it, and stay on it:`,
    `  WIZARDRY_REF=everywhere sh "${installer}"`,
    '',
  ].join('\n'))
  process.exit(1)
}

/**
 * wizardry's decisions, which are written in Truss: core/core/ (which plugins load, restarts,
 * the agent's own tools, the prompt, the directories and what is said of them), core/args/ (the
 * command line), core/keep/ (export and delete) and core/look/ (what the user sees). Truss
 * checks what must hold of each as it builds.
 *
 * This file is only the crossing: it turns arrays and optional values into the fields a program
 * takes, asks, and turns the answer back. No decision is made here. Each answer is kept: the
 * same things are asked at every redraw. The programs are built from core/<part>/truss by `npm
 * run truss` and committed, so that an install without Truss still runs; `npm test` fails when
 * one is stale.
 */
const main = program(new URL('../core/core/', import.meta.url), 'core', { kept: true })
const args = program(new URL('../core/args/', import.meta.url), 'args', { kept: true })
const keep = program(new URL('../core/keep/', import.meta.url), 'keep', { kept: true })
const look = program(new URL('../core/look/', import.meta.url), 'look', { kept: true })
const bit = (value: boolean) => (value ? 1 : 0)

/** A plugin file found in a directory. */
export interface Entry {
  name: string
  path: string
}

const entries = (items: readonly Entry[]) => [items.length, items.map(({ name, path }) => [name, path])]

export type Command = 'Help' | 'Version' | 'PiOnly' | 'Auth' | 'Update' | 'Export' | 'Delete' | 'Run'
/** What `wizardry update` and `/update` were asked for. */
export type Asked = 'Now' | 'On' | 'Off' | 'Unclear'
/** What the switch for automatic updates does to the `update` plugin. */
export type Act = 'Loads' | 'Unloads' | 'Stays'

/** Pairs as they are answered (a name, then what it is set to), as variables. */
const vars = (items: readonly string[]): Var[] => items.reduce<Var[]>((out, item, i) => (i % 2 ? out : [...out, { name: item, value: items[i + 1] }]), [])

/** A loaded plugin, as the header and the listings speak of it. */
export interface Loaded {
  name: string
  state: string
  source: string
}

/** What goes, as it is sent: how many paths and of each how much is in it, then the links. */
const gone = (rows: readonly Row[], links: readonly string[]) => [rows.length, rows.map(({ path, bytes }) => [path, bytes]), many(links)]

const loaded = (items: readonly Loaded[]) => [items.length, items.map(({ name, state, source }) => [name, state, source])]

/** A variable of the environment and what it is set to. */
export interface Var {
  name: string
  value: string
}

/** A setup that keeps conversations, and where it keeps them. */
export interface Origin {
  name: string
  dir: string
}

/** How many conversations an export took from one setup. */
export interface Tally {
  name: string
  from: string
  count: number
}

/** A command that is a link, and what it points to. */
export interface Link {
  path: string
  target: string
}

/** A path that would be deleted, and how much is in it. */
export interface Row {
  path: string
  bytes: number
}

/** What `wizardry delete` was asked. */
export interface Removal {
  what: string
  yes: boolean
  waived: boolean
  to: string
  clear: boolean
}

/** How the export that comes before a deletion ended. */
export type Exported = 'Kept' | 'Failed' | 'Waived'

/** Where the header's text goes, and how wide it may be. */
export type Layout = { where: 'Beside' | 'Under'; room: number }

export const core = {
  /** Keep the answers in this folder from one start to the next, so that a start asks little twice. */
  remember: (dir: string): void => { for (const part of [main, args, keep, look]) part.remember(dir) },

  /** Whether `x` is one of `xs`. */
  among: (xs: readonly string[], x: string): boolean => main.said('among', many(xs), x) === '1',

  /** wizardry's directory: the one the user named, else ~/.wizardry, unless only the old one is there. */
  homeOf: (chosen: string, oldChosen: string, home: string, old: string, hasHome: boolean, hasOld: boolean): string =>
    main.said('home_of', chosen, oldChosen, home, old, bit(hasHome), bit(hasOld)),
  /** Whether an old ~/.izardry is moved to ~/.wizardry. */
  adoptsHome: (named: boolean, hasHome: boolean, hasOld: boolean, oldIsLink: boolean): boolean => main.said('adopts_home', bit(named), bit(hasHome), bit(hasOld), bit(oldIsLink)) === '1',
  /** Whether a `wizardry` command is made beside an `izardry` one. */
  adoptsCommand: (invoked: string, isLink: boolean, hasCommand: boolean): boolean => main.said('adopts_command', invoked, bit(isLink), bit(hasCommand)) === '1',
  /** What the user is told after an old install was carried over, if anything moved. */
  adopted: (home: boolean, command: boolean): string | undefined => main.listed('adopted', bit(home), bit(command))[0],
  /** The two plugin directories, once when they are the same one. */
  pluginDirs: (home: string, cwd: string): string[] => main.listed('plugin_dirs', home, cwd),
  /** What `~/x` names under the home directory, if the source starts that way. */
  underHome: (source: string): string | undefined => main.listed('under_home', source)[0],
  /** Whether a source names a builtin. */
  isBuiltinSource: (prefixed: boolean, builtin: boolean, exists: boolean): boolean => main.said('is_builtin_source', bit(prefixed), bit(builtin), bit(exists)) === '1',
  /** A plugin's state, as Cordis numbers it. */
  stateName: (state: number): string => main.said('state_name', state),

  /** What is said when something cannot be done. */
  said: {
    alreadyLoaded: (name: string): string => main.said('already_loaded', name),
    notLoaded: (name: string): string => main.said('not_loaded', name),
    runsOnIt: (name: string, verb: string): string => main.said('runs_on_it', name, verb),
    noBuiltin: (name: string, builtins: readonly string[]): string => main.said('no_builtin', name, many(builtins)),
    noPluginAt: (path: string): string => main.said('no_plugin_at', path),
    noEntry: (path: string): string => main.said('no_entry', path),
    loadFailed: (source: string, why: string): string => main.said('load_failed', source, why),
    needsExecute: (name: string): string => main.said('needs_execute', name),
    alreadyRegistered: (name: string, owner: string): string => main.said('already_registered', name, owner),
    noAction: (name: string): string => main.said('no_action', name),
    actionGone: (name: string): string => main.said('action_gone', name),
    commandGone: (name: string): string => main.said('command_gone', name),
    noSuchActions: (names: readonly string[]): string => main.said('no_such_actions', many(names)),
    unloaded: (name: string): string => main.said('unloaded_text', name),
    noMap: (app: string): string => main.said('no_map', app),
    notACheckout: (app: string): string => main.said('not_a_checkout', app),
    rtkMissing: (configured: string | undefined): string => main.said('rtk_missing', bit(configured !== undefined), configured ?? ''),
    gateAsks: (title: string): string => main.said('gate_asks', title),
    gateNoOne: (name: string): string => main.said('gate_no_one', name),
    gateDeclined: (name: string): string => main.said('gate_declined', name),
  },

  /** The usage text. */
  help: (): string => args.said('help'),
  /** What is said of a Pi command wizardry does not take. */
  piOnlyText: (first: string, argv: readonly string[]): string => args.said('pi_only_text', first, many(argv)),
  /** Whether the arguments ask for the list of plugins. */
  listsPlugins: (rest: readonly string[]): boolean => args.said('lists_plugins', many(rest)) === '1',
  /** A plugin as `wizardry plugins` lists it. */
  listing: (name: string, state: string, source: string, actions: readonly string[]): string => args.said('listing', name, state, source, many(actions)),
  /** What the switch for automatic updates says it is now. */
  switchSaid: (on: boolean): string => args.said('switch_said', bit(on)),
  /** What was already said to a session that restarts: its messages, and its files as `@file`. */
  saidOf: (messages: readonly string[], files: readonly string[]): string[] => args.listed('said_of', many(messages), many(files)),

  /** Whether a session starts again on new code now. */
  restartsNow: (wanted: boolean, attached: boolean, tui: boolean, idle: boolean): boolean => main.said('restarts_now', bit(wanted), bit(attached), bit(tui), bit(idle)) === '1',
  /** Whether a tool declared again stays put away. */
  /** How many times in a row a call has failed, after this outcome. */
  failsAfter: (failed: boolean, before: number): number => Number(main.said('fails_after', bit(failed), before)),
  /** A failure as the agent reads it: from the second in a row, with a word to change the approach. */
  walled: (fails: number, said: string): string => main.said('walled', fails, said),
  fsDescribe: (name: string, pi: string): string => main.said('fs_describe', name, pi),
  /** Whether a tool is in front of the agent once it has been declared (again). */
  inFront: (bound: boolean, known: boolean, active: boolean, returned: boolean, waits: boolean): boolean => main.said('in_front', bit(bound), bit(known), bit(active), bit(returned), bit(waits)) === '1',
  /** The actions put away because the one each waits behind (`after`) has not been called. */
  waiting: (actions: readonly { name: string; after?: string }[], called: readonly string[]): string[] =>
    main.listed('waiting', actions.length, actions.map((action) => [action.name, action.after ?? '']), many(actions.map((action) => action.name)), many(called)),
  /** The standing instructions a session carries: the last the agent wrote on this branch. */
  lastIdentity: (written: readonly string[]): string => main.said('last_identity', many(written)),
  /** What `become` keeps of what it was given. */
  tidy: (identity: string): string => main.said('tidy', identity),
  becomeSaid: (identity: string): string => main.said('become_said', identity),
  /** The words offered after a slash command: those that start with what was typed. */
  completions: (words: readonly string[], typed: string): string[] => main.listed('completions', many(words), typed),
  /** The day of an ISO time. */
  day: (iso: string): string => main.said('day', iso),
  focusSaid: (active: readonly string[], away: readonly string[]): string => main.said('focus_said', many(active), many(away)),
  /** The thinking levels the agent may set. */
  thinkLevels: (): string[] => main.listed('think_levels'),
  thinkDescribe: (): string => main.said('think_describe'),
  thinkSaid: (level: string): string => main.said('think_said', level),

  /** Whether a checkout is the installer's own or one someone works in. */
  kindOf: (managed: boolean): 'install' | 'clone' => main.said('kind_of', bit(managed)) as 'install' | 'clone',
  /** What a session says once it is back on new code. */
  carriedOn: (what?: string): string => main.said('carried_on', bit(what !== undefined), what ?? ''),
  updateSaid: (line: string): string => main.said('update_said', line),

  /** The command rtk would run in place of `command`, if `rtk rewrite` gave one. */
  rtkTakes: (code: number, out: string, command: string): string | undefined => main.listed('rtk_takes', code, out, command)[0],
  /** Where rtk is looked for. */
  rtkPlaces: (configured: string | undefined, dirs: readonly string[], home: string): string[] => main.listed('rtk_places', bit(configured !== undefined), configured ?? '', many(dirs), home),
  /** The actions gate asks about unless told otherwise. */
  gated: (): string[] => main.listed('gated'),
  gateSummary: (params: string): string => main.said('gate_summary', params),

  /** Items of these widths on as few lines as `width` allows: how many go on each line. */
  pack: (widths: readonly number[], sep: number, width: number): number[] => look.listed('pack', many(widths), sep, Math.max(0, width)).map(Number),
  /** Where the header's text goes at this width. */
  layout(width: number, hatWidth: number): Layout {
    const [where, room] = look.listed('layout', Math.max(0, width), hatWidth)
    return { where: where as Layout['where'], room: Number(room) }
  },
  /** The header's rows with its text beside the cap. */
  headerBeside: (hat: readonly string[], lines: readonly string[], hatWidth: number): string[] => look.listed('header_beside', many(hat), many(lines), hatWidth),
  /** The header's rows with its text under the cap. */
  headerUnder: (hat: readonly string[], lines: readonly string[]): string[] => look.listed('header_under', many(hat), many(lines)),
  /** Whether the cap moves on this tick. */
  capMoves: (viewport: boolean, atTop: boolean): boolean => look.said('cap_moves', bit(viewport), bit(atTop)) === '1',
  nextFrame: (frame: number): number => Number(look.said('next_frame', frame)),
  /** Whether a result has nothing to show. */
  blankView: (shown: readonly string[], more: number): boolean => look.said('blank_view', many(shown), more) === '1',
  moreHint: (more: number): string => look.said('more_hint', more),
  /** The plugins, one to a row with where each comes from. */
  pluginRows: (plugins: readonly Loaded[]): string[] => look.listed('plugin_rows', loaded(plugins)),
  /** The plugins on one line, to be wrapped to the width. */
  pluginLine: (plugins: readonly Loaded[]): string => look.said('plugin_line', loaded(plugins)),
  indented: (rows: readonly string[]): string[] => look.listed('indented', many(rows)),
  /** What `cordis_inspect` answers. */
  inspectText: (lines: readonly string[], idle: readonly string[]): string => main.said('inspect_text', many(lines), many(idle)),

  /** `xs` without the names in `bad`. */
  without: (xs: readonly string[], bad: readonly string[]): string[] => main.listed('without', many(xs), many(bad)),
  /** The names of `xs` that are also in `good`. */
  only: (xs: readonly string[], good: readonly string[]): string[] => main.listed('only', many(xs), many(good)),

  /** What boot loads from the plugin folders, in order. */
  plan: (shipped: readonly Entry[], found: readonly Entry[], disabled: readonly string[]): Entry[] =>
    main.listed('plan', entries(shipped), entries(found), many(disabled)).reduce<Entry[]>((out, item, i, all) => (i % 2 ? out : [...out, { name: item, path: all[i + 1] }]), []),
  /** The builtin plugins boot starts: the defaults, less the ones switched off. */
  builtinsAtBoot: (defaults: readonly string[], disabled: readonly string[]): string[] =>
    main.listed('without', many(defaults), many(disabled)),
  /** The names that are switched off once `name` is unloaded for good. */
  switchedOff: (disabled: readonly string[], name: string): string[] => main.listed('switched_off', many(disabled), name),
  /** The names that are switched off once `name` is loaded for good. */
  switchedOn: (disabled: readonly string[], name: string): string[] => main.listed('switched_on', many(disabled), name),
  /** Whether a plugin loaded for good is written down to load at every start. */
  remembered: (builtin: boolean, isDefault: boolean): boolean => main.said('remembered', bit(builtin), bit(isDefault)) === '1',
  /** Whether a plugin is what the session runs on, and so cannot be unloaded from inside it. */
  isCore: (name: string): boolean => main.said('is_core', name) === '1',
  /** What a process taking over from another unloads to match it. */
  restoreUnloads: (loaded: readonly string[], wanted: readonly string[]): string[] =>
    main.listed('restore_unloads', many(loaded), many(wanted)),
  /** Whether a directory entry is a plugin: a module file, or a folder with an entry file. */
  usable: (name: string, folder: boolean, entry: boolean): boolean => main.said('usable', name, bit(folder), bit(entry)) === '1',
  /** A file name without its extension. */
  stem: (name: string): string => main.said('stem', name),
  /** The first candidate that can name a plugin; anything that is not a string is passed over. */
  pickName: (candidates: readonly unknown[]): string => main.said('pick_name', many(candidates.map((value) => (typeof value === 'string' ? value : '')))),

  /** What the first command-line argument asks for. */
  commandOf: (first: string | undefined): Command => args.said('command_of', first ?? '') as Command,
  /** wizardry's own options apart from Pi's; undefined when a --plugin has no value. */
  splitArgs(argv: readonly string[]): { extra: string[]; rest: string[] } | undefined {
    const [complete, extras, ...items] = args.listed('split_args', many(argv))
    return complete === '1' ? { extra: items.slice(0, Number(extras)), rest: items.slice(Number(extras)) } : undefined
  },
  /** Pi arguments that put wizardry's colors on, unless the user asked for a theme of their own. */
  themeArgs: (rest: readonly string[], themes: string, pair: string): string[] => args.listed('theme_args', many(rest), themes, pair),
  /** The arguments Pi starts with. */
  piArgs: (rest: readonly string[], sessions: string, themes: string, pair: string): string[] =>
    args.listed('pi_args', many(rest), sessions, themes, pair),
  /** The Pi arguments for a process taking over from this one. `said` are the messages already sent. */
  restartArgs: (rest: readonly string[], said: readonly string[], session?: string): string[] =>
    main.listed('restart_args', many(rest), many(said), bit(session !== undefined), session ?? ''),

  /** A name as words: "plugin_load" is "plugin load". */
  words: (text: string): string => look.said('words', text),
  /** Whether a title already starts with the plugin's name. */
  mine: (title: string, owner: string): boolean => look.said('mine', title, owner) === '1',
  /** What the user sees a call named as. */
  actionTitle: (title: string | undefined, native: boolean, name: string, owner: string): string =>
    look.said('action_title', title ?? '', bit(native), name, owner),
  /** One argument value on the title line: on one line, and cut short. */
  brief: (text: string): string => main.said('brief', text),
  /**
   * Ask for what drawing these will ask, in one run of each program, ahead of drawing them: the
   * brief form of each value, the view of each result, collapsed, and the hint under it.
   */
  drawAhead(values: readonly string[], outputs: readonly string[]): void {
    main.ahead(values.map((text) => ['brief', text]))
    look.ahead(outputs.map((output) => ['result_view', output, bit(false)]))
    // And what is said of the lines each leaves hidden, now that it is known how many.
    look.ahead(outputs.map((output) => ['more_hint', core.resultView(output, false).more]))
  },
  /** Text as the terminal shows it, with `pad` after each newline. */
  expand: (text: string, pad: string): string => look.said('expand', text, pad),
  /** The lines of a result the user is shown, how many more there are, and whether there is nothing to show. */
  resultView(output: string, expanded: boolean): { shown: string[]; more: number; blank: boolean } {
    const [more, blank, ...shown] = look.listed('result_view', output, bit(expanded))
    return { shown, more: Number(more), blank: blank === '1' }
  },

  /** The actions in front of the agent after it drops some and takes some up. */
  focusActive: (active: readonly string[], drop: readonly string[], take: readonly string[]): string[] =>
    main.listed('focus_active', many(active), many(drop), many(take)),
  /** Whether rtk leaves a command alone. */
  rtkSkips: (raw: boolean, command: string): boolean => main.said('rtk_skips', bit(raw), command) === '1',

  /** What `wizardry update <word>` and `/update <word>` ask for; no word is "update now". */
  updateAsked: (word: string | undefined): Asked => main.said('update_asked', word ?? '') as Asked,
  /** What the switch for automatic updates does to the `update` plugin, given whether it is loaded. */
  switchAct: (on: boolean, loaded: boolean): Act => main.said('switch_act', bit(on), bit(loaded)) as Act,
  /** The last thing an update run printed, without its "wizardry: " prefix. */
  updateLine: (said: string): string => main.said('update_line', said),
  updated: (line: string): boolean => main.said('updated', line) === '1',

  /** The logo: a wizard's cap, row by row. */
  hat: (): string[] => look.listed('hat'),
  /** The cap's rows on one frame of its twinkle. */
  hatFrame: (frame: number): string[] => look.listed('hat_frame', frame),
  /** The frames of the small cap that stands where Pi's spinner did. */
  smallHat: (): string[] => look.listed('small_hat'),
  /** The theme color a piece of a cap is drawn in, by its first character. */
  ink: (part: string): string => look.said('ink', part),

  /** A plugin in the header. */
  label: (name: string, state: string): string => main.said('label', name, state),
  /** A plugin as `cordis_inspect` lists it. */
  inspectLine: (name: string, state: string, source: string, actions: readonly string[]): string =>
    main.said('inspect_line', name, state, source, many(actions)),
  /** What the agent is told after loading or reloading a plugin. */
  loadedText: (verb: string, name: string, state: string, actions: readonly string[]): string =>
    main.said('loaded_text', verb, name, state, many(actions)),
  /** The description the agent is shown: the action's own, then a note from every layer around it. */
  described: (description: string, notes: readonly string[]): string => main.said('described', description, many(notes)),

  /** The whole standing prompt. */
  basePrompt: (cwd: string, date: string): string => main.said('base_prompt', cwd, date),
  /** The standing prompt with what the agent wrote for itself. */
  systemPrompt: (base: string, identity: string): string => main.said('system_prompt', base, identity),

  /** Where Pi keeps its logins and settings when wizardry runs it: inside wizardry's own directory. */
  ownPi: (home: string): string => main.said('own_pi', home),
  /** Where the Pi installed on this machine keeps its own, given what PI_CODING_AGENT_DIR said. */
  oldPi: (named: string, userhome: string): string => main.said('old_pi', named, userhome),
  /** What wizardry sets in the environment for Pi. */
  piEnv: (home: string): Var[] => vars(main.listed('pi_env', home)),
  /** What it takes out of it. */
  piEnvCleared: (): string[] => main.listed('pi_env_cleared'),
  /** Every variable it changes; a command the agent runs sees each as it was. */
  piEnvTouched: (): string[] => main.listed('pi_env_touched'),
  /** The files brought over from Pi's own directory, once. */
  broughtFiles: (): string[] => main.listed('brought_files'),
  /** Of the settings Pi's own setup holds, the ones brought over. */
  settingsBrought: (keys: readonly string[]): string[] => main.listed('settings_brought', many(keys)),
  /** Whether logins are brought over now. */
  brings: (hasOwn: boolean, hasOld: boolean, old: string, own: string): boolean => main.said('brings', bit(hasOwn), bit(hasOld), old, own) === '1',
  broughtSaid: (files: readonly string[], own: string, old: string): string => main.said('brought_said', many(files), own, old),

  /** Where conversations are kept. */
  sessionsDir: (home: string): string => keep.said('sessions_dir', home),
  /** Where an export goes: where the user said, else a folder named for the day. */
  exportDir: (chosen: string, userhome: string, day: string, again: number): string => keep.said('export_dir', chosen, userhome, day, again),
  /** The setups whose conversations an export copies. */
  origins(home: string, old: string): Origin[] {
    const [own, ownDir, pi, piDir] = keep.listed('origins', home, old)
    return [{ name: own, dir: ownDir }, { name: pi, dir: piDir }]
  },
  /** Whether an export may be written to `dir`. */
  exportFits: (dir: string, home: string, old: string): boolean => keep.said('export_fits', dir, home, old) === '1',
  isConversation: (name: string): boolean => keep.said('is_conversation', name) === '1',
  /** Where a conversation goes in an export. */
  conversationTo: (dir: string, origin: string, rel: string): string => keep.said('conversation_to', dir, origin, rel),
  /** The file beside a conversation that holds it as text to read. */
  readable: (path: string): string => keep.said('readable', path),
  transcriptHead: (file: string, cwd: string, started: string): string => keep.said('transcript_head', file, cwd, started),
  /** One piece of a conversation as text to read; empty for what is not written down. */
  piece: (kind: string, name: string, at: string, text: string): string => keep.said('piece', kind, name, at, text),
  /** The folders of wizardry's directory that are copied as they are when no plugin exported them. */
  leftOver: (folders: readonly string[], written: readonly string[]): string[] => keep.listed('left_over', many(folders), many(written)),
  leftOverLine: (name: string): string => keep.said('left_over_line', name),
  /** What an export holds, line by line. */
  exportLines: (tallies: readonly Tally[], wrote: readonly string[]): string[] =>
    keep.parted('export_lines', tallies.length, tallies.map(({ name, from, count }) => [name, from, count]), many(wrote)),
  exportReadme: (day: string, lines: readonly string[]): string => keep.said('export_readme', day, many(lines)),
  exportSaid: (dir: string, lines: readonly string[]): string => keep.said('export_said', dir, many(lines)),
  exportInside: (dir: string): string => keep.said('export_inside', dir),
  exportTaken: (dir: string): string => keep.said('export_taken', dir),
  exportBroke: (why: string): string => keep.said('export_broke', why),
  exportUsage: (): string => keep.said('export_usage'),
  /** `wizardry export [folder]`: the folder asked for (empty for none); undefined when unclear. */
  exportAsked: (argv: readonly string[]): string | undefined => keep.listed('export_asked', many(argv))[0],

  /** What `wizardry delete` was asked. */
  deleteAsked(argv: readonly string[]): Removal {
    const [what, yes, waived, to, clear] = keep.listed('delete_asked', many(argv))
    return { what, yes: yes === '1', waived: waived === '1', to, clear: clear === '1' }
  },
  /** What `wizardry delete <what>` removes; nothing when it may not. */
  doomed: (what: string, home: string, old: string, userhome: string, to: string): string[] => keep.listed('doomed', what, home, old, userhome, to),
  /** Why it removes nothing, or empty when it would remove something. */
  whyNot: (what: string, home: string, old: string, userhome: string, to: string): string => keep.said('why_not', what, home, old, userhome, to),
  /** Of what would be removed, what is, given --yes and how the export ended. */
  goes: (paths: readonly string[], yes: boolean, exported: Exported): string[] => keep.listed('goes', many(paths), bit(yes), exported),
  /** The folders left empty by a deletion, removed only if they are. */
  emptied: (what: string, doomed: readonly string[], userhome: string): string[] => keep.listed('emptied', what, many(doomed), userhome),
  /** The links that would point at nothing once `doomed` is deleted. */
  dangling: (links: readonly Link[], doomed: readonly string[]): string[] =>
    keep.listed('dangling', many(doomed), links.length, links.map(({ path, target }) => [path, target])),
  /** Where commands that are links are looked for. */
  linkDirs: (invoked: string, named: string, userhome: string): string[] => keep.listed('link_dirs', invoked, named, userhome),
  oldHomeLink: (userhome: string): string => keep.said('old_home_link', userhome),
  deleteUsage: (): string => keep.said('delete_usage'),
  deletePreview: (word: string, rows: readonly Row[], links: readonly string[], to: string, waived: boolean): string =>
    keep.said('delete_preview', word, gone(rows, links), to, bit(waived)),
  deletedSaid: (rows: readonly Row[], links: readonly string[], to: string, waived: boolean): string =>
    keep.said('deleted_said', gone(rows, links), to, bit(waived)),
  nothingThere: (what: string): string => keep.said('nothing_there', what),
  exportFirstFailed: (why: string): string => keep.said('export_first_failed', why),

  /** What /default writes to Pi's settings: this session's model and thinking level. */
  defaultSettings: (provider: string, model: string, thinking: string): Var[] =>
    vars(main.listed('default_settings', provider, model, thinking)),
  /** Of what would load at a start, what is switched off when the plugins loaded now become the default. */
  keptOff: (wouldLoad: readonly string[], loaded: readonly string[]): string[] => main.listed('without', many(wouldLoad), many(loaded)),
  defaultSaid: (model: string, thinking: string, plugins: readonly string[]): string => main.said('default_said', model, thinking, many(plugins)),

  /** What a plugin's text in the standing prompt comes to: nothing unless the owner named the plugin. */
  thoughtOf: (owner: string, text: string): string => main.said('thought_of', owner, text),
  /** The base prompt with a plugin's thought after it. */
  minded: (base: string, thought: string): string => main.said('minded', base, thought),
}
