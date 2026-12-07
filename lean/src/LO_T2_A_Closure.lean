import LO_T2_A_ClosureWire
import LO_T2_A_L0a
import LO_T2_A_L0c
import LO_T2_A_L0d

/-!
# Lemma 0 physical closure (`T2L0Statement`)

Instantiates the R1 wiring `closure_of` with the verified hand-offs `l0a`, `l0c`, and `l0d`.
-/

namespace LiebOxford.Blueprint.T2.A

/-- Target theorem `closure`: unconditional N-body physical closure (`T2L0Statement`). -/
theorem closure : T2L0Statement :=
  closure_of l0a l0c l0d

end LiebOxford.Blueprint.T2.A
