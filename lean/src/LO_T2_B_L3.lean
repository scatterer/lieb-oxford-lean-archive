import LO_T2_B_Shell

/-!
# Target Theorem for Lemma 3 (`T2L3Statement`)

Assembles Parts 1, 2, and 3 into the unconditional theorem `l3 : T2L3Statement`.
-/

namespace LiebOxford.Blueprint.T2.B

noncomputable section

/-- Formal verification of Lemma 3 (`T2L3Statement`), unconditional. -/
theorem l3 : T2L3Statement :=
  ⟨t2L3_part1a, t2L3_part1b, t2L3_part1c, t2L3_part2, t2L3_part3a, t2L3_part3b, t2L3_part3c⟩

end

end LiebOxford.Blueprint.T2.B
