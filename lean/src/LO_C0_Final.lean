import LO_C0_X_Ball
import LO_C0_X_Field
import LO_C0_X_Stopping
import LO_C0_X_Green
import LO_C0_Y_L7
import LO_C0_Y_WaveSlab
import LO_C0_Y_L11bc
import LO_C0_Y_L12
import LO_C0_Y_L17
import LO_C0_Z_Deficit
import LO_T2_A_Closure
import LO_T2_A_Trial
import LO_T2_A_Reserves
import LO_T2_B_Main

/-!
# Final Unconditional Theorem 1 (`C₀`) and Shared Many-Body Foundations

Assembles:
- Cluster Y (`C0.l7`, `C0.l9`, `C0.l10`, `C0.l11c`, `C0.l12`, `C0.l17`);
- The shared site-trial (`T2.A.trial`) and `α = 199 / 200` concavity-certified comparison
  (`T2.A.reserves`);
- **Unconditional Theorem 1** (`LiebOxford.liebOxford_C0`):
  `C_LO ≤ C₀ = 9 / (10 * (3 / (4 * π)) ^ (1 / 3))`, proved directly from the exact many-body
  overlap identity (`T2.B.overlap_of`), the two-sided trial bound (`T2.A.trial`), the Euler
  deficit (`C0.Z.l16_of`), the `α = 199 / 200` concavity comparison (`T2.A.reserves`), and the
  `N`-body closure (`T2.A.closure`) — sharing the exact same route as Theorem 2 and Proposition S8 of the Supplemental Material;
- The weaker two-sided bound `LiebOxford.liebOxford_1454984` by monotonicity (`9 / 10 ≤ 4513 / 5000`).
-/

namespace LiebOxford.Blueprint.C0

/-- Unconditional `L7Statement` from cluster X (`L3`, `L4`, `L5`, `L6`). -/
theorem l7 : L7Statement := Y.l7_of X.l3 X.l4 X.l5 X.l6

/-- Unconditional `L9Statement` from cluster X (`L3`, `L4`, `L4Substitution`, `L5`, `L6`). -/
theorem l9 : L9Statement := Y.l9_of X.l3 X.l4 X.l4Substitution X.l5 X.l6

/-- Unconditional `L10Statement` from cluster X (`L3`, `L3b`, `L4`, `L4Substitution`, `L5`, `L6`). -/
theorem l10 : L10Statement := Y.l10_of X.l3 X.l3b X.l4 X.l4Substitution X.l5 X.l6

/-- Unconditional `L11cStatement` from cluster X (`L3`, `L3b`, `L4`, `L4Substitution`, `L5`, `L6`). -/
theorem l11c : L11cStatement := Y.l11c_of X.l3 X.l3b X.l4 X.l4Substitution X.l5 X.l6

/-- Unconditional `L12Statement` from cluster X (`L3`, `L3b`, `L4`, `L4Substitution`, `L5`, `L6`). -/
theorem l12 : L12Statement := Y.l12_of X.l3 X.l3b X.l4 X.l4Substitution X.l5 X.l6

/-- Unconditional `L17Statement`. -/
theorem l17 : L17Statement := Y.l17

end LiebOxford.Blueprint.C0

namespace LiebOxford.Blueprint.T2.A

/-- Unconditional bulk site-trial theorem (`T2L1Statement`). -/
theorem trial : T2L1Statement :=
  trial_of C0.l7 C0.l9 C0.l10

/-- Unconditional stability-reserve theorem (`T2L2Statement`). -/
theorem reserves : T2L2Statement :=
  reserves_of C0.l7 C0.l9 C0.l11c C0.l12 C0.l17

end LiebOxford.Blueprint.T2.A

namespace LiebOxford

open LiebOxford.Blueprint
open LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)
open LiebOxford.Blueprint.T2

/-- Smooth raw `N`-body bound at the ion-sphere constant `9 / 10`, directly from Eq. (6)
(`T2.B.overlap_of`), the two-sided trial bound (`T2.A.trial`), Euler deficit (`Z.l16_of`),
and the `α = 199 / 200` concavity comparison (`T2.A.reserves`), matching Proposition S8 of the Supplemental Material. -/
private theorem smooth_C0_raw : SmoothRawNBodyBound (9 / 10) := by
  intro N h P hN _hSmooth ⟨cap, decay, hh⟩ hState
  have ht := trialDensity_of_rawState hN hh hState
  have htrial := (T2.A.trial ht).1
  have heuler := (C0.Z.l16_of C0.l9 C0.l11c hh).1
  obtain ⟨_, hvar, hr2, _, _, _, _, _, _, _, _, _, _, _, hr2_nn, _⟩ := T2.A.reserves ht
  have halpha : t2Alpha = 199 / 200 := rfl
  have hl2 : t2LambdaTwo = 99 / 20000 := rfl
  rw [halpha] at hvar
  rw [hl2] at hr2
  have hov := T2.B.overlap_of T2.A.trial hN hh hState
  have hind : IndirectCoulomb P (raw.dxDensity h) = pairEnergy P - raw.energy h := rfl
  linarith only [htrial, heuler, hvar, hr2, hr2_nn, hov.1, hov.2.1, hov.2.2.1, hind]

/-- **Unconditional Theorem 1:** `C_LO ≤ C₀ = 9 / (10 * (3 / (4 * π)) ^ (1 / 3))` for every
`N`-body state. -/
theorem liebOxford_C0 :
    LiebOxford.LiebOxfordUpperBound (9 / (10 * ((3 / (4 * Real.pi)) ^ (1 / 3 : ℝ)))) := by
  have hbound := T2.A.closure smooth_C0_raw
  have heq : (9 / 10 : ℝ) / c = 9 / (10 * ((3 / (4 * Real.pi)) ^ (1 / 3 : ℝ))) := by
    unfold c; ring
  rwa [heq] at hbound

/-- Weaker two-sided bound `C_LO ≤ 4513 / (5000 * (3 / (4 * π)) ^ (1 / 3)) ≈ 1.454984`,
by monotonicity from `liebOxford_C0` since `9 / 10 ≤ 4513 / 5000`. -/
theorem liebOxford_1454984 :
    LiebOxford.LiebOxfordUpperBound (4513 / (5000 * ((3 / (4 * Real.pi)) ^ (1 / 3 : ℝ)))) := by
  intro N ρ P hState
  have hI : 0 ≤ ∫ x : R3, ρ x ^ (4 / 3 : ℝ) :=
    MeasureTheory.integral_nonneg fun x => Real.rpow_nonneg (hState.rho_nonneg x) _
  have hc : (0 : ℝ) < (3 / (4 * Real.pi)) ^ (1 / 3 : ℝ) := Blueprint.C0.c_pos
  have hC : 9 / (10 * ((3 / (4 * Real.pi)) ^ (1 / 3 : ℝ))) ≤
      4513 / (5000 * ((3 / (4 * Real.pi)) ^ (1 / 3 : ℝ))) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hle : -(4513 / (5000 * ((3 / (4 * Real.pi)) ^ (1 / 3 : ℝ)))) *
        (∫ x : R3, ρ x ^ (4 / 3 : ℝ)) ≤
      -(9 / (10 * ((3 / (4 * Real.pi)) ^ (1 / 3 : ℝ)))) *
        (∫ x : R3, ρ x ^ (4 / 3 : ℝ)) :=
    mul_le_mul_of_nonneg_right (neg_le_neg hC) hI
  exact le_trans hle (liebOxford_C0 N ρ P hState)

end LiebOxford
