import { fileURLToPath } from 'node:url'
import { TARGETS, many, program, type Sent } from '../../truss/ask.mjs'

export { TARGETS, many, type Sent }

/** The four Truss programs that make up wizardry's core. */
export const CORE_PARTS = ['core', 'args', 'keep', 'look'] as const
export type CorePart = (typeof CORE_PARTS)[number]
export type CoreProgram = ReturnType<typeof program>

/** Boolean wire encoding shared across all core Truss programs. */
export const bit = (value: boolean): 0 | 1 => (value ? 1 : 0)

/** Path to the installer script, relative to compiled dist/bridge/wire.js. */
export const INSTALLER_PATH = fileURLToPath(new URL('../../install.sh', import.meta.url))

/**
 * The message printed when running on a machine Truss does not build for.
 * These words are the one text of wizardry's that is not in Truss: where they
 * are needed, no Truss program can run.
 */
export function unsupportedPlatformMessage(
  platform: string = process.platform,
  arch: string = process.arch,
  installer: string = INSTALLER_PATH,
): string {
  return [
    `wizardry now runs on Apple-silicon Macs and on Linux (ARM64 and x86-64) only: its core is built for those machines, and this one is ${platform} ${arch}.`,
    `The last version that runs here stays available. To go back to it, and stay on it:`,
    `  WIZARDRY_REF=everywhere sh "${installer}"`,
    '',
  ].join('\n')
}

/**
 * Guard that exits before any Truss program is opened on an unsupported machine.
 */
export function assertSupportedPlatform(
  platform: string = process.platform,
  arch: string = process.arch,
  write: (text: string) => void = (text) => { process.stderr.write(text) },
  exit: (code: number) => never = (code) => process.exit(code),
): void {
  if (TARGETS[`${platform}-${arch}`]) return
  write(unsupportedPlatformMessage(platform, arch))
  exit(1)
}

// Check platform support before any core Truss program is set up.
assertSupportedPlatform()

const programs = new Map<CorePart, CoreProgram>()

/**
 * Open one of the four core Truss programs (one cached `kept: true` instance per part).
 * Paths resolve relative to compiled dist/bridge/wire.js -> ../../core/<part>/.
 */
export function coreProgram(part: CorePart): CoreProgram {
  let instance = programs.get(part)
  if (!instance) {
    instance = program(new URL(`../../core/${part}/`, import.meta.url), part, { kept: true })
    programs.set(part, instance)
  }
  return instance
}
