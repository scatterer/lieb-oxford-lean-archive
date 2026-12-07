import LO1486_Defs
import LO1486_A_Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Positivity

/-!
# Shared Base Helpers for the Unified Two-Sided Proof

Provides `bulkLaw` properties and smooth cutoffs, `primF bulkLaw`, `spaceDiv`, `positiveCylinder`,
`coulombPot_le_cap_mass`, and centered polar integration.
-/

open MeasureTheory Set Filter
open scoped BigOperators Topology
open LiebOxford.BlueprintVerify.ObstacleLift
open LiebOxford.BlueprintVerify.StoppingRadiusReduction (ballMass ballMass_nonneg)

namespace LiebOxford.Blueprint.OneSided.S
noncomputable section

private def bulkFormula (u : ℝ) : ℝ := (u ^ (-(2 / 3 : ℝ)) - 1) / 2

private lemma bulkLaw_indicator : bulkLaw = (Ioc (0 : ℝ) 1).indicator bulkFormula := by
  funext u
  by_cases h0 : 0 < u
  · rcases lt_trichotomy u 1 with h | he | h
    · rw [indicator_of_mem (show u ∈ Ioc (0 : ℝ) 1 from ⟨h0, h.le⟩)]
      simp [bulkLaw, bulkFormula, h0, h]
    · subst u
      rw [indicator_of_mem (show (1 : ℝ) ∈ Ioc 0 1 from ⟨zero_lt_one, le_rfl⟩)]
      simp [bulkLaw, bulkFormula]
    · rw [indicator_of_notMem (show u ∉ Ioc (0 : ℝ) 1 from fun hu => h.not_ge hu.2)]
      simp [bulkLaw, h.not_gt]
  · rw [indicator_of_notMem (show u ∉ Ioc (0 : ℝ) 1 from fun hu => h0 hu.1)]
    simp [bulkLaw, h0]

lemma bulkLaw_measurable : Measurable bulkLaw := by
  rw [bulkLaw_indicator]
  exact ((measurable_id.pow_const (-(2 / 3 : ℝ))).sub measurable_const |>.div_const 2).indicator
    measurableSet_Ioc

lemma bulkLaw_nonneg (u : ℝ) : 0 ≤ bulkLaw u := by
  rw [bulkLaw]
  split_ifs with hu
  · have h : 1 ≤ u ^ (-(2 / 3 : ℝ)) := by
      simpa only [Real.one_rpow] using
        Real.rpow_le_rpow_of_nonpos hu.1 hu.2.le (by norm_num : -(2 / 3 : ℝ) ≤ 0)
    linarith
  · exact le_rfl

private lemma bulkFormula_intervalIntegrable :
    IntervalIntegrable bulkFormula volume (0 : ℝ) 1 := by
  have hi := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1)
    (r := -(2 / 3 : ℝ)) (by norm_num)
  exact (hi.sub intervalIntegrable_const).div_const 2

lemma bulkLaw_integrable : Integrable bulkLaw volume := by
  rw [bulkLaw_indicator, integrable_indicator_iff measurableSet_Ioc]
  exact bulkFormula_intervalIntegrable.1

lemma bulkLaw_integral : (∫ u : ℝ, bulkLaw u) = 1 := by
  rw [bulkLaw_indicator, integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hi := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1)
    (r := -(2 / 3 : ℝ)) (by norm_num)
  unfold bulkFormula
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub hi intervalIntegrable_const,
    integral_rpow (Or.inl (by norm_num)), intervalIntegral.integral_const]
  norm_num [show -(2 / 3 : ℝ) + 1 = 1 / 3 by norm_num,
    Real.one_rpow, Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)]

private def chargeScale (n : ℕ) : ℝ := (n : ℝ) + 4

private lemma chargeScale_pos (n : ℕ) : 0 < chargeScale n := by unfold chargeScale; positivity

private def chargeGap (n : ℕ) : ℝ := (chargeScale n)⁻¹

private lemma chargeGap_pos (n : ℕ) : 0 < chargeGap n := inv_pos.mpr (chargeScale_pos n)

private lemma chargeGap_lt_half (n : ℕ) : chargeGap n < 1 / 2 := by
  rw [chargeGap, inv_eq_one_div]
  apply (div_lt_div_iff₀ (chargeScale_pos n) (by norm_num : (0 : ℝ) < 2)).2
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  unfold chargeScale
  linarith

private def bulkCutoff (n : ℕ) (u : ℝ) : ℝ :=
  bulkLaw u * Real.smoothTransition (chargeScale n * u - 1) *
    Real.smoothTransition (chargeScale n * (1 - u) - 1)

private lemma bulkCutoff_nonneg (n : ℕ) (u : ℝ) : 0 ≤ bulkCutoff n u :=
  mul_nonneg (mul_nonneg (bulkLaw_nonneg u) (Real.smoothTransition.nonneg _))
    (Real.smoothTransition.nonneg _)

private lemma bulkCutoff_le_bulkLaw (n : ℕ) (u : ℝ) : bulkCutoff n u ≤ bulkLaw u := by
  unfold bulkCutoff
  exact (mul_le_of_le_one_right
    (mul_nonneg (bulkLaw_nonneg u) (Real.smoothTransition.nonneg _))
    (Real.smoothTransition.le_one _)).trans
      (mul_le_of_le_one_right (bulkLaw_nonneg u) (Real.smoothTransition.le_one _))

private lemma bulkCutoff_zero (n : ℕ) {u : ℝ}
    (hu : u ≤ chargeGap n ∨ 1 - chargeGap n ≤ u) : bulkCutoff n u = 0 := by
  have hie : chargeScale n * chargeGap n = 1 := mul_inv_cancel₀ (chargeScale_pos n).ne'
  rcases hu with h | h
  · have he := mul_le_mul_of_nonneg_left h (chargeScale_pos n).le
    rw [hie] at he
    simp [bulkCutoff, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr he)]
  · have hs : 1 - u ≤ chargeGap n := by linarith
    have he := mul_le_mul_of_nonneg_left hs (chargeScale_pos n).le
    rw [hie] at he
    simp [bulkCutoff, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr he)]

private lemma bulkCutoff_contDiff (n : ℕ) : ContDiff ℝ 3 (bulkCutoff n) := by
  rw [contDiff_iff_contDiffAt]
  intro u
  by_cases hu : u ∈ Ioo (0 : ℝ) 1
  · have hF : ContDiffAt ℝ 3 bulkFormula u := by
      have hr := Real.contDiffAt_rpow_const_of_ne (p := -(2 / 3 : ℝ)) (n := 3) hu.1.ne'
      exact (hr.sub contDiffAt_const).div contDiffAt_const (by norm_num)
    have hLeft : ContDiff ℝ 3 (fun z : ℝ => chargeScale n * z - 1) := by fun_prop
    have hRight : ContDiff ℝ 3 (fun z : ℝ => chargeScale n * (1 - z) - 1) := by fun_prop
    have hL := Real.smoothTransition.contDiff.comp hLeft
    have hR := Real.smoothTransition.contDiff.comp hRight
    apply ((hF.mul hL.contDiffAt).mul hR.contDiffAt).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with z hz
    have h0 : 0 < z := hz.1
    have h1 : z < 1 := hz.2
    simp [bulkCutoff, bulkLaw, bulkFormula, h0, h1]
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    by_cases hu0 : u ≤ 0
    · filter_upwards [Iio_mem_nhds (hu0.trans_lt (chargeGap_pos n))] with z hz
      exact bulkCutoff_zero n (Or.inl (show z < chargeGap n from hz).le)
    · have hu1 : 1 ≤ u := le_of_not_gt fun h => hu ⟨lt_of_not_ge hu0, h⟩
      have hδ : 1 - chargeGap n < u := (sub_lt_self _ (chargeGap_pos n)).trans_le hu1
      filter_upwards [Ioi_mem_nhds hδ] with z hz
      exact bulkCutoff_zero n (Or.inr (show 1 - chargeGap n < z from hz).le)

/-- The cutoff at charge distance `1/(n+4)` from both endpoints. -/
def bulkCutoffLaw (n : ℕ) : CutoffLaw where
  f := bulkCutoff n
  smooth := bulkCutoff_contDiff n
  δ := chargeGap n
  δ_pos := chargeGap_pos n
  δ_lt := chargeGap_lt_half n
  support_sub := by
    intro u hu
    refine ⟨le_of_not_gt fun h => hu (bulkCutoff_zero n (Or.inl h.le)),
      le_of_not_gt fun h => hu (bulkCutoff_zero n (Or.inr h.le))⟩
  nonneg := bulkCutoff_nonneg n
  mass_le_one := by
    have hi : Integrable (bulkCutoff n) volume := bulkLaw_integrable.mono'
      (bulkCutoff_contDiff n).continuous.aestronglyMeasurable (ae_of_all _ fun u => by
        rw [Real.norm_of_nonneg (bulkCutoff_nonneg n u)]
        exact bulkCutoff_le_bulkLaw n u)
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact ((setIntegral_mono_on hi.integrableOn bulkLaw_integrable.integrableOn measurableSet_Ioc
      (fun u _ => bulkCutoff_le_bulkLaw n u)).trans
      (setIntegral_le_integral bulkLaw_integrable (ae_of_all _ bulkLaw_nonneg))).trans_eq bulkLaw_integral

lemma bulkCutoffLaw_le_bulkLaw (n : ℕ) (u : ℝ) : (bulkCutoffLaw n).f u ≤ bulkLaw u :=
  bulkCutoff_le_bulkLaw n u

lemma bulkCutoffLaw_monotone (u : ℝ) : Monotone (fun n => (bulkCutoffLaw n).f u) := by
  intro m n hmn
  by_cases hu : 0 < u ∧ u < 1
  · have hsc : chargeScale m ≤ chargeScale n := by
      dsimp [chargeScale]; exact add_le_add (Nat.cast_le.mpr hmn) le_rfl
    have hL := Real.smoothTransition.monotone
      (sub_le_sub_right (mul_le_mul_of_nonneg_right hsc hu.1.le) 1)
    have hR := Real.smoothTransition.monotone
      (sub_le_sub_right (mul_le_mul_of_nonneg_right hsc (sub_nonneg.mpr hu.2.le)) 1)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hL (bulkLaw_nonneg _)) hR
      (Real.smoothTransition.nonneg _) (mul_nonneg (bulkLaw_nonneg _) (Real.smoothTransition.nonneg _))
  · simp [bulkCutoffLaw, bulkCutoff, bulkLaw, hu]

lemma bulkCutoffLaw_tendsto (u : ℝ) :
    Tendsto (fun n => (bulkCutoffLaw n).f u) atTop (𝓝 (bulkLaw u)) := by
  by_cases hu : 0 < u ∧ u < 1
  · obtain ⟨N, hN⟩ := exists_nat_gt (max (2 / u) (2 / (1 - u)))
    apply tendsto_const_nhds.congr'
    refine eventually_atTop.2 ⟨N, fun n hn => ?_⟩
    have hsc : (N : ℝ) ≤ chargeScale n := (Nat.cast_le.mpr hn).trans
      (le_add_of_nonneg_right (by norm_num))
    have hL : 2 ≤ chargeScale n * u := (div_le_iff₀ hu.1).1
      ((le_max_left _ _).trans (hN.le.trans hsc))
    have hR : 2 ≤ chargeScale n * (1 - u) := (div_le_iff₀ (sub_pos.mpr hu.2)).1
      ((le_max_right _ _).trans (hN.le.trans hsc))
    simp [bulkCutoffLaw, bulkCutoff, Real.smoothTransition.one_of_one_le (show 1 ≤ chargeScale n * u - 1 by linarith),
      Real.smoothTransition.one_of_one_le (show 1 ≤ chargeScale n * (1 - u) - 1 by linarith)]
  · have he : (fun n => (bulkCutoffLaw n).f u) = fun _ => bulkLaw u := by
      funext n
      simp [bulkCutoffLaw, bulkCutoff, bulkLaw, hu]
    rw [he]
    exact tendsto_const_nhds


lemma admissibleBg_abs_sub {g k : R3 → ℝ} (hg : AdmissibleBg g) (hk : AdmissibleBg k) :
    AdmissibleBg (fun y => |g y - k y|) := by
  obtain ⟨Bg, hBg⟩ := hg.bdd
  obtain ⟨Bk, hBk⟩ := hk.bdd
  refine ⟨fun y => abs_nonneg _, ?_, Bg + Bk, fun y => ?_⟩
  · simpa only [Real.norm_eq_abs, Pi.sub_apply] using (hg.integrable.sub hk.integrable).norm
  · rw [abs_le]
    constructor <;> linarith [hg.nonneg y, hk.nonneg y, hBg y, hBk y,
      (hg.nonneg y).trans (hBg y), (hk.nonneg y).trans (hBk y)]

lemma abs_sub_le_common_cap {a b B : ℝ} (ha : a ∈ Icc 0 B) (hb : b ∈ Icc 0 B) :
    |a - b| ≤ B := by
  rw [abs_le]
  exact ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩

/-- A common cap controls the near kernel, while the total mass controls the far kernel. -/
lemma coulombPot_le_cap_mass {a : R3 → ℝ} (ha : AdmissibleBg a) {B : ℝ}
    (hB : ∀ y, a y ≤ B) {T : ℝ} (hT : 0 < T) (x : R3) :
    coulombPot a x ≤ 2 * Real.pi * B / T ^ 2 + T * ∫ y : R3, a y := by
  have hnear := coulombPot_trunc_diff_le ha hB hT x
  have hfar : (∫ y : R3, a y * truncKernel T x y) ≤ T * ∫ y : R3, a y := by
    rw [← integral_const_mul]
    apply integral_mono (integrable_mul_truncKernel ha.integrable hT x) (ha.integrable.const_mul T)
    intro y
    change a y * truncKernel T x y ≤ T * a y
    rw [mul_comm T]
    exact mul_le_mul_of_nonneg_left (truncKernel_le_T hT x y) (ha.nonneg y)
  linarith [le_abs_self (coulombPot a x - ∫ y : R3, a y * truncKernel T x y)]


end
end LiebOxford.Blueprint.OneSided.S

namespace LiebOxford.Blueprint.OneSided.C
noncomputable section

lemma rpow_third_pow {v : ℝ} (hv : 0 ≤ v) (k : ℕ) :
    (v ^ (1 / 3 : ℝ)) ^ k = v ^ ((k : ℝ) / 3) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hv]
  congr 1
  ring

lemma rpow_third_cube {v : ℝ} (hv : 0 ≤ v) : (v ^ (1 / 3 : ℝ)) ^ 3 = v := by
  rw [rpow_third_pow hv 3]
  norm_num

lemma bulkLaw_eq_zero_of_ge_one {u : ℝ} (hu : 1 ≤ u) : bulkLaw u = 0 := by
  unfold bulkLaw
  rw [ite_eq_right]
  intro h
  linarith [h.2]

lemma intervalIntegrable_bulkLaw_of_Icc {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    IntervalIntegrable bulkLaw volume 0 u := by
  have h1 : IntervalIntegrable
      (fun s : ℝ => (1 / 2 : ℝ) * s ^ (-2 / 3 : ℝ) - (1 / 2 : ℝ)) volume 0 u :=
    ((intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -2 / 3)).const_mul
      (1 / 2)).sub (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (1 / 2 : ℝ)) volume 0 u)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hu.1,
    integrableOn_Ioc_iff_integrableOn_Ioo] at h1 ⊢
  refine h1.congr_fun (fun s hs => ?_) measurableSet_Ioo
  have hs1 : s < 1 := lt_of_lt_of_le hs.2 hu.2
  unfold bulkLaw
  rw [ite_eq_left ⟨hs.1, hs1⟩, show -(2 / 3 : ℝ) = -2 / 3 by ring]
  ring

theorem primF_bulk_of_Icc {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    primF bulkLaw u = (3 * u ^ (1 / 3 : ℝ) - u) / 2 := by
  unfold primF
  have hcongr :
      (∫ s in (0 : ℝ)..u, bulkLaw s) =
        ∫ s in (0 : ℝ)..u, ((1 / 2 : ℝ) * s ^ (-2 / 3 : ℝ) - (1 / 2 : ℝ)) := by
    rw [intervalIntegral.integral_of_le hu.1, intervalIntegral.integral_of_le hu.1,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    have hs1 : s < 1 := lt_of_lt_of_le hs.2 hu.2
    unfold bulkLaw
    rw [ite_eq_left ⟨hs.1, hs1⟩, show -(2 / 3 : ℝ) = -2 / 3 by ring]
    ring
  rw [hcongr,
    intervalIntegral.integral_sub
      ((intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -2 / 3)).const_mul
        (1 / 2))
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (1 / 2 : ℝ)) volume 0 u),
    intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -2 / 3)),
    intervalIntegral.integral_const]
  have hz : (0 : ℝ) ^ ((-2 / 3 : ℝ) + 1) = 0 := by norm_num
  rw [hz, show (-2 / 3 : ℝ) + 1 = 1 / 3 by ring]
  simp only [smul_eq_mul]
  ring

theorem primF_bulk_of_ge_one {u : ℝ} (hu : 1 ≤ u) : primF bulkLaw u = 1 := by
  unfold primF
  have hi01 : IntervalIntegrable bulkLaw volume 0 1 :=
    intervalIntegrable_bulkLaw_of_Icc ⟨zero_le_one, le_rfl⟩
  have hi1u : IntervalIntegrable bulkLaw volume 1 u := by
    have hz : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume 1 u := intervalIntegrable_const
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hu] at hz ⊢
    exact hz.congr_fun (fun s hs => (bulkLaw_eq_zero_of_ge_one hs.1.le).symm) measurableSet_Ioc
  rw [← intervalIntegral.integral_add_adjacent_intervals hi01 hi1u]
  have h1 : (∫ s in (0 : ℝ)..1, bulkLaw s) = 1 := by
    have := primF_bulk_of_Icc (u := 1) ⟨zero_le_one, le_rfl⟩
    unfold primF at this
    rw [this]
    norm_num
  have h2 : (∫ s in (1 : ℝ)..u, bulkLaw s) = 0 := by
    rw [intervalIntegral.integral_of_le hu]
    exact setIntegral_eq_zero_of_forall_eq_zero fun s hs => bulkLaw_eq_zero_of_ge_one hs.1.le
  rw [h1, h2, add_zero]

theorem primF_bulk_bounds {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ primF bulkLaw u ∧ primF bulkLaw u ≤ 1 := by
  by_cases hu1 : u ≤ 1
  · rw [primF_bulk_of_Icc ⟨hu, hu1⟩]
    set z := u ^ (1 / 3 : ℝ)
    have hz0 : 0 ≤ z := Real.rpow_nonneg hu _
    have hz1 : z ≤ 1 := (Real.rpow_le_rpow hu hu1 (by norm_num)).trans_eq (by norm_num)
    have hu_eq : u = z ^ 3 := (rpow_third_cube hu).symm
    rw [hu_eq]
    refine ⟨?_, ?_⟩
    · have h1 : (3 * z - z ^ 3) / 2 = z * (3 - z ^ 2) / 2 := by ring
      rw [h1]
      have hz2 : z ^ 2 ≤ 1 := by nlinarith
      exact div_nonneg (mul_nonneg hz0 (by linarith)) (by norm_num)
    · have h2 : 1 - (3 * z - z ^ 3) / 2 = (1 - z) ^ 2 * (2 + z) / 2 := by ring
      have hnn : 0 ≤ (1 - z) ^ 2 * (2 + z) / 2 := by positivity
      linarith
  · rw [primF_bulk_of_ge_one (le_of_not_ge hu1)]
    exact ⟨zero_le_one, le_rfl⟩

lemma cutoff_eq_zero_of_le_zero (L : CutoffLaw) {u : ℝ} (hu : u ≤ 0) : L.f u = 0 := by
  by_contra hne
  have hmem := L.support_sub (Function.mem_support.mpr hne)
  linarith [L.δ_pos, hmem.1]

lemma cutoff_hasCompactSupport (L : CutoffLaw) : HasCompactSupport L.f :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc L.support_sub

lemma cutoff_integrable (L : CutoffLaw) : Integrable L.f volume :=
  L.smooth.continuous.integrable_of_hasCompactSupport (cutoff_hasCompactSupport L)

end
end LiebOxford.Blueprint.OneSided.C

namespace LiebOxford.Blueprint.OneSided.A
noncomputable section

def spaceDiv (W : R3 → R3) (y : R3) : ℝ :=
  ∑ i : Fin 3, inner ℝ (fderiv ℝ W y (EuclideanSpace.single i (1 : ℝ)))
    (EuclideanSpace.single i (1 : ℝ))

private theorem trace_smulRight (l : R3 →L[ℝ] ℝ) (v : R3) :
    (∑ i : Fin 3, l (EuclideanSpace.single i (1 : ℝ)) *
      inner ℝ v (EuclideanSpace.single i (1 : ℝ))) = l v := by
  have h := congrArg l ((EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr' v)
  calc
    _ = ∑ i : Fin 3, inner ℝ (EuclideanSpace.single i (1 : ℝ)) v *
        l (EuclideanSpace.single i 1) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [real_inner_comm (EuclideanSpace.single i (1 : ℝ)) v, mul_comm]
    _ = _ := by
      simpa only [map_sum, map_smul, EuclideanSpace.basisFun_apply, smul_eq_mul] using h

theorem spaceDiv_smul {g : R3 → ℝ} {W : R3 → R3} {y : R3} {l : R3 →L[ℝ] ℝ}
    (hg : HasFDerivAt g l y) (hW : DifferentiableAt ℝ W y) :
    spaceDiv (fun z => g z • W z) y = l (W y) + g y * spaceDiv W y := by
  change spaceDiv (g • W) y = _
  unfold spaceDiv
  rw [(hg.smul hW.hasFDerivAt).fderiv]
  simp only [add_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply, inner_add_left,
    real_inner_smul_left, Finset.sum_add_distrib, ← Finset.mul_sum, trace_smulRight]
  ring

def positiveCylinder : Set (R3 × ℝ) := {p | 0 < p.2}

theorem isOpen_positiveCylinder : IsOpen positiveCylinder :=
  isOpen_lt continuous_const continuous_snd


end
end LiebOxford.Blueprint.OneSided.A

namespace LiebOxford.Blueprint.OneSided.N
noncomputable section

theorem integral_polar_center_R3 {φ : R3 → ℝ} (hφ : Integrable φ volume) (y : R3) :
    (∫ x : R3, φ x) =
      4 * Real.pi * ∫ r in Set.Ioi (0 : ℝ), r ^ 2 *
        ∫ ω : Metric.sphere (0 : R3) 1, φ (y + r • ω.1) ∂unitSphereMeasure := by
  rw [← integral_add_left_eq_self φ y]
  exact integral_polar_R3 (hφ.comp_add_left y)


end
end LiebOxford.Blueprint.OneSided.N
