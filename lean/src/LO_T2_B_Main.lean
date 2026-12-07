import LO_T2_B_Overlap
import LO_T2_B_Config

/-!
# Target Theorem for Lemma 5 (`T2L5Statement`)

Assembles the law-level overlap identity `overlap_of (h1 : T2L1Statement) : T2L5Statement`
by composing the R1 hand-off wiring `overlap_of_config` with `l5Config_of`.
-/

namespace LiebOxford.Blueprint.T2.B

noncomputable section

/-- Formal verification of Lemma 5 (`T2L5Statement`), conditional only on Cluster A's
`T2L1Statement`. -/
theorem overlap_of (h1 : T2L1Statement) : T2L5Statement :=
  overlap_of_config h1 (l5Config_of h1)

end

end LiebOxford.Blueprint.T2.B
