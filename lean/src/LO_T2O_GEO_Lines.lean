import LO_T2O_GEO_Common

/-! Segment and radial estimates used in the proof of Lemma S13 of the Supplemental Material. The radial estimate splits the line
integral at a positive distance from its endpoint before applying Cauchy–Schwarz. -/

open MeasureTheory Set
open scoped ENNReal
open LiebOxford (R3)
open LiebOxford.Blueprint.C0

namespace LiebOxford.Blueprint.T2O.GEO

noncomputable section

local notation "ν" => Units.raw.space

theorem raw_integrableOn_ball {f : R3 → ℝ} (hf : Continuous f) (x : R3) (ρ : ℝ) :
    IntegrableOn f (Metric.ball x ρ) ν := by
  rw [IntegrableOn, Y.raw_space_eq, Measure.restrict_smul]
  exact (LiebOxford.integrableOn_ball_of_continuous hf x ρ).smul_measure ENNReal.ofReal_ne_top

theorem raw_ball_polar {f : R3 → ℝ} (hf : Continuous f) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (∫ u in Metric.ball (0 : R3) ρ, f u ∂ν) =
      3 * ∫ t in Icc (0 : ℝ) ρ, t ^ 2 *
        ∫ ω : Metric.sphere (0 : R3) 1, f (t • ω.1) ∂LiebOxford.unitSphereMeasure := by
  rw [Y.raw_space_eq, Measure.restrict_smul, integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_ofReal Y.c_cubed_pos.le,
    LiebOxford.integral_ball_polar_R3 hρ (LiebOxford.integrableOn_ball_of_continuous hf 0 ρ),
    ← mul_assoc, Y.c_cubed_mul_four_pi, intervalIntegral.integral_of_le hρ,
    integral_Icc_eq_integral_Ioc]

theorem raw_ball_translate (f : R3 → ℝ) (x : R3) (ρ : ℝ) :
    (∫ u in Metric.ball (0 : R3) ρ, f (x + u) ∂ν) =
      ∫ w in Metric.ball x ρ, f w ∂ν := by
  rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
  have hcomp := (measurePreserving_raw_add_right x).integral_comp (measurableEmbedding_addRight x)
    ((Metric.ball x ρ).indicator f)
  rw [← hcomp]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  change (Metric.ball (0 : R3) ρ).indicator (fun u => f (x + u)) u =
    (Metric.ball x ρ).indicator f (u + x)
  have he : u + x ∈ Metric.ball x ρ ↔ u ∈ Metric.ball (0 : R3) ρ := by
    simp only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right, sub_zero]
  by_cases hu : u ∈ Metric.ball (0 : R3) ρ
  · rw [indicator_of_mem hu, indicator_of_mem (he.mpr hu), add_comm]
  · rw [indicator_of_notMem hu, indicator_of_notMem (fun h => hu (he.mp h))]

/-- Scalar Cauchy–Schwarz in the form used for a line with a radial weight. -/
theorem integral_mul_le_sqrt_mul_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a b : α → ℝ} (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x)
    (hai : Integrable (fun x => a x ^ 2) μ) (hbi : Integrable (fun x => b x ^ 2) μ) :
    (∫ x, a x * b x ∂μ) ≤
      Real.sqrt (∫ x, a x ^ 2 ∂μ) * Real.sqrt (∫ x, b x ^ 2 ∂μ) := by
  have h := LiebOxford.Blueprint.T2O.Helpers.integral_sqrt_mul_sqrt_le (fun x => sq_nonneg (a x))
    (fun x => sq_nonneg (b x)) hai hbi
  simpa only [Real.sqrt_sq (ha _), Real.sqrt_sq (hb _)] using h.2

/-- Segment FTC with a continuous upper bound on the derivative. -/
theorem line_change_le {h g : R3 → ℝ} (hh : ContDiff ℝ 1 h) (hg : Continuous g)
    (hgrad : ∀ x, ‖fderiv ℝ h x‖ ≤ g x) (v u : R3) {a b : ℝ} (hab : a ≤ b) :
    |h (v + b • u) - h (v + a • u)| ≤ ‖u‖ * ∫ s in Icc a b, g (v + s • u) := by
  let p := fun s : ℝ => v + s • u
  let D := fun s : ℝ => fderiv ℝ h (p s) u
  have hp : Continuous p := by dsimp [p]; fun_prop
  have hD : Continuous D := ((hh.continuous_fderiv one_ne_zero).comp hp).clm_apply continuous_const
  have hd (s : ℝ) : HasDerivAt (h ∘ p) (D s) s := by
    have hline : HasDerivAt p u s :=
      (((hasDerivAt_const s v).add ((hasDerivAt_id s).smul_const u)).congr_of_eventuallyEq
        (.of_forall fun _ => rfl)).congr_deriv (by simp)
    exact (hh.differentiable one_ne_zero (p s)).hasFDerivAt.comp_hasDerivAt s hline
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hd s) (hD.intervalIntegrable a b)
  change |h (p b) - h (p a)| ≤ _
  rw [← show (∫ s in a..b, D s) = h (p b) - h (p a) from hint]
  calc
    _ ≤ ∫ s in a..b, |D s| := intervalIntegral.abs_integral_le_integral_abs hab
    _ ≤ ∫ s in a..b, ‖u‖ * g (p s) := by
      refine intervalIntegral.integral_mono_on hab (hD.abs.intervalIntegrable a b)
        ((hg.comp hp).const_mul ‖u‖ |>.intervalIntegrable a b) fun s _ => ?_
      rw [← Real.norm_eq_abs]
      exact ((fderiv ℝ h (p s)).le_opNorm u).trans
        (by rw [mul_comm ‖u‖]; exact mul_le_mul_of_nonneg_right (hgrad _) (norm_nonneg _))
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hab,
        integral_Icc_eq_integral_Ioc]

private theorem integral_inv_sq_le {b ρ : ℝ} (hb : 0 < b) (hbρ : b ≤ ρ) :
    (∫ s in Icc b ρ, s⁻¹ ^ 2) ≤ b⁻¹ := by
  have hc : ContinuousOn (fun s : ℝ => s⁻¹ ^ 2) (Icc b ρ) :=
    ((continuousOn_id : ContinuousOn id (Icc b ρ)).inv₀
      fun _ hs => (hb.trans_le hs.1).ne').pow 2
  have hd (s : ℝ) (hs : s ∈ uIcc b ρ) : HasDerivAt (fun s : ℝ => -s⁻¹) (s⁻¹ ^ 2) s := by
    rw [uIcc_of_le hbρ] at hs
    have hd : HasDerivAt (fun t : ℝ => -t⁻¹) (-(-(s ^ 2)⁻¹)) s :=
      (hasDerivAt_inv (hb.trans_le hs.1).ne').neg.congr_of_eventuallyEq
        (.of_forall fun _ => rfl)
    rwa [neg_neg, ← inv_pow] at hd
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hbρ,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable_of_Icc hbρ)]
  have hρ := inv_nonneg.mpr (hb.le.trans hbρ)
  linarith

/-- One ray contributes at most the near-end Lipschitz cost plus its weighted radial energy. -/
theorem ray_change_le {h g : R3 → ℝ} (hh : ContDiff ℝ 1 h) (hg : Continuous g)
    (hgrad : ∀ x, ‖fderiv ℝ h x‖ ≤ g x) {L b ρ : ℝ} (hgL : ∀ x, g x ≤ L)
    (hb : 0 < b) (v ω : R3) (hω : ‖ω‖ = 1) {t : ℝ} (ht : t ∈ Icc 0 ρ) :
    |h (v + t • ω) - h v| ≤ b * L + Real.sqrt (b⁻¹) *
      Real.sqrt (∫ s in Icc (0 : ℝ) ρ, s ^ 2 * g (v + s • ω) ^ 2) := by
  let G := fun s : ℝ => g (v + s • ω)
  have hG : Continuous G := hg.comp (by fun_prop)
  have hG0 (s) : 0 ≤ G s := (norm_nonneg _).trans (hgrad _)
  have hL : 0 ≤ L := (hG0 0).trans (hgL _)
  have hnear {t : ℝ} (ht : 0 ≤ t) (htb : t ≤ b) :
      |h (v + t • ω) - h v| ≤ b * L := by
    have hline := line_change_le hh hg hgrad v ω ht
    simp only [zero_smul, add_zero, hω, one_mul] at hline
    refine hline.trans ((setIntegral_mono_on hG.continuousOn.integrableOn_Icc
      (integrableOn_const (by simp)) measurableSet_Icc (fun _ _ => hgL _)).trans ?_)
    rw [setIntegral_const, measureReal_def, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal ht,
      smul_eq_mul]
    exact mul_le_mul_of_nonneg_right htb hL
  rcases le_or_gt t b with htb | hbt
  · exact (hnear ht.1 htb).trans (le_add_of_nonneg_right (by positivity))
  have htail : (∫ s in Icc b t, G s) ≤ Real.sqrt (b⁻¹) *
      Real.sqrt (∫ s in Icc (0 : ℝ) ρ, s ^ 2 * G s ^ 2) := by
    have hA : IntegrableOn (fun s : ℝ => s ^ 2 * G s ^ 2) (Icc (0 : ℝ) ρ) :=
      ((continuous_pow 2).mul (hG.pow 2)).continuousOn.integrableOn_Icc
    have hB : IntegrableOn (fun s : ℝ => s⁻¹ ^ 2) (Icc b t) :=
      (((continuousOn_id : ContinuousOn id (Icc b t)).inv₀
        fun _ hs => (hb.trans_le hs.1).ne').pow 2).integrableOn_Icc
    let f : ℝ → ℝ := fun s => |s| * G s
    let k : ℝ → ℝ := fun s => |s⁻¹|
    have hf : (fun s => f s ^ 2) = (fun s => s ^ 2 * G s ^ 2) := by
      funext s
      simp only [f, mul_pow, sq_abs]
    have hk : (fun s => k s ^ 2) = (fun s => s⁻¹ ^ 2) := by
      funext s
      exact sq_abs _
    have hset : Icc b t ⊆ Icc (0 : ℝ) ρ := Icc_subset_Icc hb.le ht.2
    have hcs := integral_mul_le_sqrt_mul_sqrt
      (fun s => mul_nonneg (abs_nonneg s) (hG0 s)) (fun s => abs_nonneg (s⁻¹))
      (hf ▸ hA.mono_set hset) (hk ▸ hB)
    have heq : (∫ s in Icc b t, f s * k s) = ∫ s in Icc b t, G s := by
      refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
      have hsp : 0 < s := hb.trans_le hs.1
      dsimp [f, k]
      rw [abs_of_pos hsp, abs_of_pos (inv_pos.mpr hsp), mul_right_comm, mul_inv_cancel₀ hsp.ne', one_mul]
    rw [hf, hk, heq] at hcs
    refine hcs.trans ?_
    rw [mul_comm]
    have hA_le : (∫ s in Icc b t, s ^ 2 * G s ^ 2) ≤ ∫ s in Icc (0 : ℝ) ρ, s ^ 2 * G s ^ 2 :=
      setIntegral_mono_set hA (ae_of_all _ fun _ => by positivity) (.of_forall hset)
    exact mul_le_mul (Real.sqrt_le_sqrt (integral_inv_sq_le hb hbt.le))
      (Real.sqrt_le_sqrt hA_le) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have htri : |h (v + t • ω) - h v| ≤
      |h (v + t • ω) - h (v + b • ω)| + |h (v + b • ω) - h v| := abs_sub_le _ _ _
  have hline := line_change_le hh hg hgrad v ω hbt.le
  rw [hω, one_mul] at hline
  have htotal := add_le_add (hline.trans htail) (hnear hb.le le_rfl)
  exact htri.trans (by simpa only [add_comm] using htotal)

end

end LiebOxford.Blueprint.T2O.GEO
