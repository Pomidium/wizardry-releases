# defintire's readings, in Bend: the two decisions that need numbers with a fraction.
#
# Everything else defintire decides is written in Truss (truss/). Truss has whole numbers only,
# and what a verifier prints is not one: 0.25, 3.5e-2, -1. Reading it and placing it between the
# worst and the best a criterion allows is floating point, so it stays here rather than be
# approximated. LAWS.bend states what must hold of it and PROOF.bend proves it.
#
# `npm run core` in wizardry checks the proof and compiles this file to core.mjs.

import Base

# The last of the lines that has anything on it, or `best` when none has.
def last_said(lines: List<&2, String>, +best: String) -> String:
  match lines:
    case Nil{}:
      best
    case Con{+h, t}:
      last_said(t, Bool.pick(String, String.is_empty(h), best, h))

# From a reading to where it stands
# ---------------------------------

def unit(+x: F32) -> F32:
  Bool.pick(F32, Bool.and(F32.is_ge(x, 0.0), F32.is_le(x, 1.0)), x, 0.0)

def along(v: F32, +lo: F32, +hi: F32) -> F32:
  unit(F32.clamp(F32.div(F32.sub(v, lo), F32.sub(hi, lo)), 0.0, 1.0))

def turned(higher: Bool, +x: F32) -> F32:
  match higher:
    case True{}:
      x
    case False{}:
      F32.sub(1.0, x)

# Where a reading stands between the worst and the best the criterion allows, in thousandths:
# 0 at the worst or beyond it, 1000 at the best or beyond it. A range that is no range gives 0,
# and so does a reading that is not a number.
# Whether a reading is a number at all: not what a division by nothing leaves behind.
def real(+v: F32) -> Bool:
  Bool.or(F32.is_ge(v, 0.0), F32.is_lt(v, 0.0))

def position(+v: F32, +lo: F32, +hi: F32, higher: Bool) -> Nat:
  Nat.min(Bool.pick(Nat, Bool.and(F32.is_lt(lo, hi), real(v)), F32.to_nat(F32.round(F32.mul(1000.0, turned(higher, along(v, lo, hi))))), 0n), 1000n)

def real_only(found: Maybe<&2, F32>) -> Maybe<&2, F32>:
  match found:
    case None{}:
      None{}
    case Some{+v}:
      Bool.pick(Maybe<&2, F32>, real(v), Some{v}, None{})

def first_real(words: List<&2, String>) -> Maybe<&2, F32>:
  match words:
    case Nil{}:
      None{}
    case Con{+h, t}:
      Maybe.or(&2, F32, real_only(F32.read(h)), first_real(t))

# What a verifier measured: the first number on the last line it printed (`wc -c file` prints
# the count and then the name).
def reading(out: String) -> Maybe<&2, F32>:
  first_real(String.split(String.trim(last_said(String.lines(out), "")), ' '))
