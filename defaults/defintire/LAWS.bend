# What must hold of defintire's readings (reading.bend), whatever a verifier prints.
#
# What must hold of its other decisions is checked by Truss as it builds (truss/).

import Base
import ./reading.bend as D

# Whatever a verifier prints, and whatever range the criterion gives, where the candidate stands
# is between 0 and 1000 thousandths: no reading can score past the best.
law position_in_range:
  for +v: F32
  for +lo: F32
  for +hi: F32
  for higher: Bool
  {Nat.is_le(D.position(v, lo, hi, higher), 1000n) == True{} : Bool}
