import LO1486_Statement
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Ball Mass Function

Defines the enclosed ball mass `ballMass g x r = ∫_{B(x, r)} g` and establishes its
nonnegativity, global mass bound, continuity in radius, joint Borel measurability, and value
on constant densities.
-/

open MeasureTheory Filter
open scoped Topology

namespace LiebOxford.BlueprintVerify.StoppingRadiusReduction

noncomputable section

/-- Mass of a density `g : R3 → ℝ` enclosed in the open ball `Metric.ball x r`. -/
def ballMass (g : R3 → ℝ) (x : R3) (r : ℝ) : ℝ :=
  ∫ y in Metric.ball x r, g y

theorem ballMass_nonneg {g : R3 → ℝ} (hg : ∀ y, 0 ≤ g y) (x : R3) (r : ℝ) :
    0 ≤ ballMass g x r :=
  setIntegral_nonneg measurableSet_ball fun y _ => hg y

theorem ballMass_le_integral {g : R3 → ℝ} (hg : ∀ y, 0 ≤ g y) (hg_int : Integrable g volume)
    (x : R3) (r : ℝ) :
    ballMass g x r ≤ ∫ y : R3, g y :=
  setIntegral_le_integral hg_int (ae_of_all _ hg)

/-- Continuity of `r ↦ ballMass g x r` for any `g ∈ L¹(ℝ³)`. -/
theorem ballMass_continuous {g : R3 → ℝ} (hg_int : Integrable g volume) (x : R3) :
    Continuous (fun r : ℝ => ballMass g x r) := by
  rw [continuous_iff_seqContinuous]
  intro seq r hseq
  have hae : ∀ᵐ y : R3 ∂volume, y ∉ Metric.sphere x r :=
    compl_mem_ae_iff.mpr (Measure.addHaar_sphere volume x r)
  have hev : ∀ᵐ y : R3 ∂volume,
      Tendsto (fun n : ℕ => (Metric.ball x (seq n)).indicator g y) atTop
        (𝓝 ((Metric.ball x r).indicator g y)) := by
    filter_upwards [hae] with y hy
    have hne : dist y x ≠ r := mt Metric.mem_sphere.mpr hy
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hev_lt : ∀ᶠ n in atTop, dist y x < seq n := hseq.eventually (lt_mem_nhds hlt)
      refine Tendsto.congr' (hev_lt.mono fun n hn => ?_) tendsto_const_nhds
      dsimp only
      rw [Set.indicator_of_mem (Metric.mem_ball.mpr hn),
        Set.indicator_of_mem (Metric.mem_ball.mpr hlt)]
    · have hev_gt : ∀ᶠ n in atTop, seq n < dist y x := hseq.eventually (gt_mem_nhds hgt)
      refine Tendsto.congr' (hev_gt.mono fun n hn => ?_) tendsto_const_nhds
      dsimp only
      rw [Set.indicator_of_notMem (Metric.mem_ball.not.mpr (not_lt.mpr hn.le)),
        Set.indicator_of_notMem (Metric.mem_ball.not.mpr (not_lt.mpr hgt.le))]
  have hseq_eq : ((fun r => ballMass g x r) ∘ seq) =
      fun n => ∫ y : R3, (Metric.ball x (seq n)).indicator g y :=
    funext fun n => (integral_indicator measurableSet_ball).symm
  have hlim_eq : ((fun r => ballMass g x r) r) = ∫ y : R3, (Metric.ball x r).indicator g y :=
    (integral_indicator measurableSet_ball).symm
  rw [hseq_eq, hlim_eq]
  exact tendsto_integral_of_dominated_convergence (fun y => ‖g y‖)
    (fun n => hg_int.aestronglyMeasurable.indicator measurableSet_ball)
    hg_int.norm (fun n => ae_of_all _ fun y => norm_indicator_le_norm_self g y) hev

/-- Joint Borel measurability of `(x, r) ↦ ballMass g x r` for measurable `g`. -/
theorem ballMass_measurable_prod {g : R3 → ℝ} (hg_meas : Measurable g) :
    Measurable (fun q : R3 × ℝ => ballMass g q.1 q.2) := by
  let U : Set ((R3 × ℝ) × R3) := {p | dist p.2 p.1.1 < p.1.2}
  have hu : MeasurableSet U :=
    measurableSet_lt (measurable_snd.dist (measurable_fst.comp measurable_fst))
      (measurable_snd.comp measurable_fst)
  let k : (R3 × ℝ) × R3 → ℝ := fun p => g p.2
  have hk : Measurable k := hg_meas.comp measurable_snd
  have hi := ((hk.indicator hu).stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure R3))).measurable
  have he : (fun q : R3 × ℝ => ballMass g q.1 q.2) = fun q => ∫ y, U.indicator k (q, y) := by
    funext q
    unfold ballMass
    have harg : (fun y => U.indicator k (q, y)) = (Metric.ball q.1 q.2).indicator g := by
      funext y
      by_cases hy : y ∈ Metric.ball q.1 q.2
      · have hp : (q, y) ∈ U := hy
        simp [U, k, hy, hp]
      · have hp : (q, y) ∉ U := hy
        simp [U, k, hy, hp]
    rw [harg, integral_indicator measurableSet_ball]
  rw [he]
  exact hi

theorem ballMass_const (n : ℝ) (x : R3) {r : ℝ} (hr : 0 ≤ r) :
    ballMass (fun _ => n) x r = (4 / 3 : ℝ) * Real.pi * n * r ^ 3 := by
  unfold ballMass
  rw [setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def,
    EuclideanSpace.volume_ball_fin_three, ← ENNReal.ofReal_pow hr,
    ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal (by positivity)]
  ring

end

end LiebOxford.BlueprintVerify.StoppingRadiusReduction
