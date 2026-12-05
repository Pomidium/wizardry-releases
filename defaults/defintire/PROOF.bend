# The proof of the law in LAWS.bend. `bend PROOF.bend` must print ALL PROOFS CHECK before a commit.

import Base
import ./reading.bend as D
import ./LAWS.bend as Laws

# The lesser of two is at most the second.
def least_fits(a: Nat, b: Nat) -> {Nat.is_le(Nat.min(a, b), b) == True{} : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+bp:
      {==}
    case 1n+ap 0n:
      {==}
    case 1n+ap 1n+bp:
      least_fits(ap, bp)

def Laws.position_in_range(v, lo, hi, higher):
  least_fits(Bool.pick(Nat, Bool.and(F32.is_lt(lo, hi), D.real(v)), F32.to_nat(F32.round(F32.mul(1000.0, D.turned(higher, D.along(v, lo, hi))))), 0n), 1000n)
