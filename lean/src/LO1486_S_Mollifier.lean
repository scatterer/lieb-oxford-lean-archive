import LO1486_Defs
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# Compactly Supported Smooth Mollifiers

Normalized compactly supported `C⁴` mollifiers and their `L¹` convergence on bounded
compactly supported measurable densities, used in the N-body closure (`LO_T2_A_L0d`).
-/

open MeasureTheory Set Filter ContinuousLinearMap
open scoped Topology Convolution

namespace LiebOxford.Blueprint.OneSided.S

noncomputable section

private def mollifierRadius (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private def mollifierBump (n : ℕ) : ContDiffBump (0 : R3) where
  rIn := mollifierRadius n / 2
  rOut := mollifierRadius n
  rIn_pos := by unfold mollifierRadius; positivity
  rIn_lt_rOut := by
    apply half_lt_self
    unfold mollifierRadius
    positivity

def mollify (g : R3 → ℝ) (n : ℕ) : R3 → ℝ :=
  (mollifierBump n).normed volume ⋆[lsmul ℝ ℝ, volume] g

lemma mollify_contDiff {g : R3 → ℝ} (hg : Integrable g volume) (n : ℕ) :
    ContDiff ℝ 4 (mollify g n) :=
  (mollifierBump n).hasCompactSupport_normed.contDiff_convolution_left _
    (mollifierBump n).contDiff_normed hg.locallyIntegrable

lemma mollify_mem_Icc {g : R3 → ℝ} (hg : Measurable g) {B : ℝ} (hb : ∀ y, g y ∈ Icc 0 B)
    (n : ℕ) (x : R3) : mollify g n x ∈ Icc 0 B := by
  let κ := (mollifierBump n).normed volume
  have hκ (z : R3) : 0 ≤ κ z := (mollifierBump n).nonneg_normed z
  have hκi : Integrable κ volume := (mollifierBump n).integrable_normed
  have hgi : Integrable (fun z => κ z * g (x - z)) volume := by
    refine (hκi.const_mul B).mono' ?_ (ae_of_all _ fun z => ?_)
    · exact (hκi.aestronglyMeasurable.mul
        (hg.comp (continuous_const.sub continuous_id).measurable).aestronglyMeasurable)
    · rw [Real.norm_of_nonneg (mul_nonneg (hκ z) (hb _).1), mul_comm B]
      exact mul_le_mul_of_nonneg_left (hb _).2 (hκ z)
  rw [mollify, convolution_def]
  change (∫ z : R3, κ z * g (x - z)) ∈ Icc 0 B
  refine ⟨integral_nonneg fun z => mul_nonneg (hκ z) (hb _).1, ?_⟩
  calc
    (∫ z : R3, κ z * g (x - z)) ≤ ∫ z : R3, B * κ z := by
      apply integral_mono hgi (hκi.const_mul B)
      intro z
      change κ z * g (x - z) ≤ B * κ z
      rw [mul_comm B]
      exact mul_le_mul_of_nonneg_left (hb _).2 (hκ z)
    _ = B := by rw [integral_const_mul]; simp [κ, (mollifierBump n).integral_normed]

/-- Both the input and all mollifications vanish off the same closed ball. -/
lemma exists_mollify_common_support {g : R3 → ℝ} (hg : HasCompactSupport g) :
    ∃ R : ℝ, 0 < R ∧ ∀ x ∉ Metric.closedBall (0 : R3) R, g x = 0 ∧ ∀ n, mollify g n x = 0 := by
  obtain ⟨R, hR, hs⟩ := hg.isBounded.subset_closedBall_lt 0 (0 : R3)
  refine ⟨R + 1, by positivity, fun x hx => ?_⟩
  have hx' : R + 1 < ‖x‖ := by simpa [Metric.mem_closedBall] using hx
  have hg_out (y : R3) (hy : R < ‖y‖) : g y = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro h
    have hm : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall] using hs h
    exact (not_le_of_gt hy) hm
  have hgx := hg_out x (by linarith)
  refine ⟨hgx, fun n => ?_⟩
  have hδ : (mollifierBump n).rOut ≤ 1 := by
    change 1 / ((n : ℝ) + 1) ≤ 1
    exact (div_le_one (by positivity)).2 (le_add_of_nonneg_left (Nat.cast_nonneg n))
  have hconst (y : R3) (hy : y ∈ Metric.ball x (mollifierBump n).rOut) : g y = g x := by
    rw [hgx]
    apply hg_out
    have hy' : ‖x - y‖ < (mollifierBump n).rOut := by
      simpa [Metric.mem_ball, dist_comm y x, dist_eq_norm] using hy
    have htri := norm_sub_le (x - y) (-y)
    rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at htri
    linarith
  exact (ContDiffBump.normed_convolution_eq_right
    (φ := mollifierBump n) (μ := volume) hconst).trans hgx

lemma mollify_ae_tendsto {g : R3 → ℝ} (hg : Integrable g volume) :
    ∀ᵐ x ∂volume, Tendsto (fun n => mollify g n x) atTop (𝓝 (g x)) := by
  apply ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (K := 2)
    (φ := mollifierBump) tendsto_one_div_add_atTop_nhds_zero_nat _ hg.locallyIntegrable
  exact Eventually.of_forall fun n => by
    change mollifierRadius n ≤ 2 * (mollifierRadius n / 2)
    linarith

lemma mollify_L1_tendsto {g : R3 → ℝ} (hgm : Measurable g) (hgi : Integrable g volume)
    {B : ℝ} (hB : ∀ y, g y ∈ Icc 0 B) (hgs : HasCompactSupport g) :
    Tendsto (fun n => ∫ x : R3, |mollify g n x - g x|) atTop (𝓝 0) := by
  obtain ⟨R, _, hR⟩ := exists_mollify_common_support hgs
  let K := Metric.closedBall (0 : R3) R
  have hKi : Integrable (K.indicator fun _ => B) volume :=
    (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).2
      (integrableOn_const (ne_of_lt measure_closedBall_lt_top))
  have hmeas (n : ℕ) : Measurable (fun x => |mollify g n x - g x|) := by
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using ((mollify_contDiff hgi n).continuous.measurable.sub hgm).norm
  have ht := tendsto_integral_of_dominated_convergence (K.indicator fun _ => B)
    (fun n => (hmeas n).aestronglyMeasurable) hKi (fun n => ae_of_all _ fun x => ?_)
    (show ∀ᵐ x : R3 ∂volume, Tendsto (fun n => |mollify g n x - g x|) atTop (𝓝 ((fun _ => (0 : ℝ)) x)) by
      filter_upwards [mollify_ae_tendsto hgi] with x hx
      simpa using (hx.sub (tendsto_const_nhds (x := g x))).abs)
  · simpa only [integral_zero] using ht
  · rw [Real.norm_of_nonneg (abs_nonneg _)]
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx, abs_le]
      have hm := mollify_mem_Icc hgm hB n x
      exact ⟨by linarith [hm.1, (hB x).2], by linarith [hm.2, (hB x).1]⟩
    · rw [(hR x hx).1, (hR x hx).2 n, indicator_of_notMem hx, sub_self, abs_zero]

end

end LiebOxford.Blueprint.OneSided.S
