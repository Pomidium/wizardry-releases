import { bit, coreProgram, many } from './wire.js'

const main = coreProgram('core')

/** A plugin file found in a directory. */
export interface Entry {
  name: string
  path: string
}

/** What `wizardry update` and `/update` were asked for. */
export type Asked = 'Now' | 'On' | 'Off' | 'Unclear'

/** What the switch for automatic updates does to the `update` plugin. */
export type Act = 'Loads' | 'Unloads' | 'Stays'

/** A variable of the environment and what it is set to. */
export interface Var {
  name: string
  value: string
}

const entries = (items: readonly Entry[]) => [items.length, items.map(({ name, path }) => [name, path])]

/** Pairs as they are answered (a name, then what it is set to), as variables. */
const vars = (items: readonly string[]): Var[] =>
  items.reduce<Var[]>((out, item, i) => (i % 2 ? out : [...out, { name: item, value: items[i + 1] }]), [])

/** Keep `core/core` answers in this folder from one start to the next. */
export const rememberCore = (dir: string): void => {
  main.remember(dir)
}

/** Ask `core/core` for the brief form of these values ahead of drawing them, in one run. */
export const briefAhead = (values: readonly string[]): void => {
  main.ahead(values.map((text) => ['brief', text]))
}

/**
 * Crossing to `core/core/`: plugins, session/restarts, tools, prompts, home/Pi separation,
 * /default and error/status messages.
 */
export const coreBridge = {
  /** Whether `x` is one of `xs`. */
  among: (xs: readonly string[], x: string): boolean => main.said('among', many(xs), x) === '1',

  /** wizardry's directory: the one the user named, else ~/.wizardry, unless only the old one is there. */
  homeOf: (chosen: string, oldChosen: string, home: string, old: string, hasHome: boolean, hasOld: boolean): string =>
    main.said('home_of', chosen, oldChosen, home, old, bit(hasHome), bit(hasOld)),
  /** Whether an old ~/.izardry is moved to ~/.wizardry. */
  adoptsHome: (named: boolean, hasHome: boolean, hasOld: boolean, oldIsLink: boolean): boolean =>
    main.said('adopts_home', bit(named), bit(hasHome), bit(hasOld), bit(oldIsLink)) === '1',
  /** Whether a `wizardry` command is made beside an `izardry` one. */
  adoptsCommand: (invoked: string, isLink: boolean, hasCommand: boolean): boolean =>
    main.said('adopts_command', invoked, bit(isLink), bit(hasCommand)) === '1',
  /** What the user is told after an old install was carried over, if anything moved. */
  adopted: (home: boolean, command: boolean): string | undefined => main.listed('adopted', bit(home), bit(command))[0],
  /** The two plugin directories, once when they are the same one. */
  pluginDirs: (home: string, cwd: string): string[] => main.listed('plugin_dirs', home, cwd),
  /** What `~/x` names under the home directory, if the source starts that way. */
  underHome: (source: string): string | undefined => main.listed('under_home', source)[0],
  /** Whether a source names a builtin. */
  isBuiltinSource: (prefixed: boolean, builtin: boolean, exists: boolean): boolean =>
    main.said('is_builtin_source', bit(prefixed), bit(builtin), bit(exists)) === '1',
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

  /** Whether a session starts again on new code now. */
  restartsNow: (wanted: boolean, attached: boolean, tui: boolean, idle: boolean): boolean =>
    main.said('restarts_now', bit(wanted), bit(attached), bit(tui), bit(idle)) === '1',
  /** How many times in a row a call has failed, after this outcome. */
  failsAfter: (failed: boolean, before: number): number => Number(main.said('fails_after', bit(failed), before)),
  /** A failure as the agent reads it: from the second in a row, with a word to change the approach. */
  walled: (fails: number, said: string): string => main.said('walled', fails, said),
  fsDescribe: (name: string, pi: string): string => main.said('fs_describe', name, pi),
  /** Whether a tool is in front of the agent once it has been declared (again). */
  inFront: (bound: boolean, known: boolean, active: boolean, returned: boolean, waits: boolean): boolean =>
    main.said('in_front', bit(bound), bit(known), bit(active), bit(returned), bit(waits)) === '1',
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
  focusSaid: (active: readonly string[], away: readonly string[]): string =>
    main.said('focus_said', many(active), many(away)),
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
  rtkTakes: (code: number, out: string, command: string): string | undefined =>
    main.listed('rtk_takes', code, out, command)[0],
  /** Where rtk is looked for. */
  rtkPlaces: (configured: string | undefined, dirs: readonly string[], home: string): string[] =>
    main.listed('rtk_places', bit(configured !== undefined), configured ?? '', many(dirs), home),
  /** The actions gate asks about unless told otherwise. */
  gated: (): string[] => main.listed('gated'),
  gateSummary: (params: string): string => main.said('gate_summary', params),

  /** What `cordis_inspect` answers. */
  inspectText: (lines: readonly string[], idle: readonly string[]): string =>
    main.said('inspect_text', many(lines), many(idle)),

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
  remembered: (builtin: boolean, isDefault: boolean): boolean =>
    main.said('remembered', bit(builtin), bit(isDefault)) === '1',
  /** Whether a plugin is what the session runs on, and so cannot be unloaded from inside it. */
  isCore: (name: string): boolean => main.said('is_core', name) === '1',
  /** What a process taking over from another unloads to match it. */
  restoreUnloads: (loaded: readonly string[], wanted: readonly string[]): string[] =>
    main.listed('restore_unloads', many(loaded), many(wanted)),
  /** Whether a directory entry is a plugin: a module file, or a folder with an entry file. */
  usable: (name: string, folder: boolean, entry: boolean): boolean =>
    main.said('usable', name, bit(folder), bit(entry)) === '1',
  /** A file name without its extension. */
  stem: (name: string): string => main.said('stem', name),
  /** The first candidate that can name a plugin; anything that is not a string is passed over. */
  pickName: (candidates: readonly unknown[]): string =>
    main.said('pick_name', many(candidates.map((value) => (typeof value === 'string' ? value : '')))),

  /** The Pi arguments for a process taking over from this one. `said` are the messages already sent. */
  restartArgs: (rest: readonly string[], said: readonly string[], session?: string): string[] =>
    main.listed('restart_args', many(rest), many(said), bit(session !== undefined), session ?? ''),

  /** One argument value on the title line: on one line, and cut short. */
  brief: (text: string): string => main.said('brief', text),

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

  /** A plugin in the header. */
  label: (name: string, state: string): string => main.said('label', name, state),
  /** A plugin as `cordis_inspect` lists it. */
  inspectLine: (name: string, state: string, source: string, actions: readonly string[]): string =>
    main.said('inspect_line', name, state, source, many(actions)),
  /** What the agent is told after loading or reloading a plugin. */
  loadedText: (verb: string, name: string, state: string, actions: readonly string[]): string =>
    main.said('loaded_text', verb, name, state, many(actions)),
  /** The description the agent is shown: the action's own, then a note from every layer around it. */
  described: (description: string, notes: readonly string[]): string =>
    main.said('described', description, many(notes)),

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
  brings: (hasOwn: boolean, hasOld: boolean, old: string, own: string): boolean =>
    main.said('brings', bit(hasOwn), bit(hasOld), old, own) === '1',
  broughtSaid: (files: readonly string[], own: string, old: string): string =>
    main.said('brought_said', many(files), own, old),

  /** What /default writes to Pi's settings: this session's model and thinking level. */
  defaultSettings: (provider: string, model: string, thinking: string): Var[] =>
    vars(main.listed('default_settings', provider, model, thinking)),
  /** Of what would load at a start, what is switched off when the plugins loaded now become the default. */
  keptOff: (wouldLoad: readonly string[], loaded: readonly string[]): string[] =>
    main.listed('without', many(wouldLoad), many(loaded)),
  defaultSaid: (model: string, thinking: string, plugins: readonly string[]): string =>
    main.said('default_said', model, thinking, many(plugins)),

  /** What a plugin's text in the standing prompt comes to: nothing unless the owner named the plugin. */
  thoughtOf: (owner: string, text: string): string => main.said('thought_of', owner, text),
  /** The base prompt with a plugin's thought after it. */
  minded: (base: string, thought: string): string => main.said('minded', base, thought),
}
