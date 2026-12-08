import LO_T2O_GEO_Lines

/-! Ball averages and the two local energy estimates in the proof of Lemma S13 of the Supplemental Material. -/

open MeasureTheory Set
open scoped ENNReal
open LiebOxford (R3)
open LiebOxford.Blueprint.C0

namespace LiebOxford.Blueprint.T2O.GEO

noncomputable section

local notation "ν" => Units.raw.space
local notation "σ" => LiebOxford.unitSphereMeasure
local notation "Sphere" => Metric.sphere (0 : R3) 1

/-- Average on a ball in the raw chart, written using a displacement from its centre. -/
def ballAverage (h : R3 → ℝ) (ρ : ℝ) (v : R3) : ℝ :=
  (∫ u in Metric.ball (0 : R3) ρ, h (v + u) ∂ν) / ρ ^ 3

/-- Integrability on a product of finite measures from a uniform almost-everywhere bound. -/
private theorem integrable_bounded {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f) (C : ℝ)
    (hC : ∀ᵐ x ∂μ, |f x| ≤ C) : Integrable f μ := by
  refine (integrable_const C).mono' hf.aestronglyMeasurable ?_
  simpa only [Real.norm_eq_abs] using hC

/-- Proof of Lemma S13 (radial averaging). The upper gradient is averaged on each ray and then over the unit sphere. -/
theorem point_ballAverage_le {h g : R3 → ℝ} (hh : ContDiff ℝ 1 h) (hg : Continuous g)
    (hgrad : ∀ x, ‖fderiv ℝ h x‖ ≤ g x) {L b ρ : ℝ} (hgL : ∀ x, g x ≤ L)
    (hb : 0 < b) (hbρ : b ≤ ρ) (v : R3) :
    |ballAverage h ρ v - h v| ≤ b * L +
      Real.sqrt ((∫ w in Metric.ball v ρ, g w ^ 2 ∂ν) / (3 * b)) := by
  let μ := (volume : Measure ℝ).restrict (Icc 0 ρ)
  let Q : ℝ × Sphere → ℝ := fun p => p.1 ^ 2 * g (v + p.1 • p.2.1) ^ 2
  let A : Sphere → ℝ := fun ω => ∫ s, Q (s, ω) ∂μ
  let B := Metric.ball (0 : R3) ρ
  let E := ∫ w in Metric.ball v ρ, g w ^ 2 ∂ν
  have hρ : 0 < ρ := hb.trans_le hbρ
  have hg0 (x : R3) : 0 ≤ g x := (norm_nonneg _).trans (hgrad x)
  have hQ : Continuous Q := by dsimp only [Q]; fun_prop
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (by simp [Real.volume_Icc])
  have hQint : Integrable Q (μ.prod σ) := by
    apply integrable_bounded hQ.measurable (ρ ^ 2 * L ^ 2)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem (μ := volume) (s := Icc (0 : ℝ) ρ) measurableSet_Icc)] with p hp
    dsimp only [Q]
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul (pow_le_pow_left₀ hp.1 hp.2 2)
      (pow_le_pow_left₀ (hg0 _) (hgL _) 2) (sq_nonneg _) (sq_nonneg _)
  have hAint : Integrable A σ := hQint.integral_prod_right
  have hA0 (ω : Sphere) : 0 ≤ A ω := integral_nonneg fun _ => by dsimp only [Q]; positivity
  have hE : E = 3 * ∫ ω, A ω ∂σ := by
    dsimp only [E]
    rw [← raw_ball_translate (fun w => g w ^ 2), raw_ball_polar (by fun_prop) hρ.le,
      show (∫ ω, A ω ∂σ) = ∫ p, Q p ∂(μ.prod σ) from
        (MeasureTheory.integral_prod_symm Q hQint).symm,
      MeasureTheory.integral_prod Q hQint]
    simp only [Q, integral_const_mul]
    rfl
  have hcs := LiebOxford.Blueprint.T2O.Helpers.integral_sqrt_mul_sqrt_le hA0 (fun _ => zero_le_one)
    hAint (integrable_const (1 : ℝ))
  have hsint : Integrable (fun ω => Real.sqrt (A ω)) σ := by
    simpa only [Real.sqrt_one, mul_one] using hcs.1
  have hs : (∫ ω, Real.sqrt (A ω) ∂σ) ≤ Real.sqrt (E / 3) := by
    have heq : E / 3 = ∫ ω, A ω ∂σ := by rw [hE]; ring
    simpa only [heq, Real.sqrt_one, integral_const, probReal_univ, one_smul, mul_one] using hcs.2
  let K := b * L + Real.sqrt (b⁻¹) * Real.sqrt (E / 3)
  have hbound (t : ℝ) (ht : t ∈ Icc 0 ρ) :
      (∫ ω : Sphere, |h (v + t • ω.1) - h v| ∂σ) ≤ K := by
    have hle := integral_mono
      (LiebOxford.Blueprint.OneSided.A.sphere_integrable (by fun_prop :
        Continuous fun ω : Sphere => |h (v + t • ω.1) - h v|))
      ((integrable_const (b * L)).add (hsint.const_mul (Real.sqrt (b⁻¹))))
      (fun ω => ray_change_le hh hg hgrad hgL hb v ω.1 (norm_eq_of_mem_sphere ω) ht)
    simp only [Pi.add_apply] at hle
    rw [integral_add (integrable_const _) (hsint.const_mul _), integral_const, probReal_univ,
      one_smul, integral_const_mul] at hle
    exact hle.trans (add_le_add_right (mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)) _)
  have hradial :
      (∫ u in B, |h (v + u) - h v| ∂ν) ≤ ρ ^ 3 * K := by
    rw [raw_ball_polar (by fun_prop) hρ.le]
    calc
      _ ≤ 3 * ∫ t in Icc (0 : ℝ) ρ, t ^ 2 * K := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply integral_mono_of_nonneg (ae_of_all _ fun _ => mul_nonneg (sq_nonneg _)
          (integral_nonneg fun _ => abs_nonneg _))
          (((continuous_pow 2).mul continuous_const).continuousOn.integrableOn_Icc)
        exact (ae_restrict_mem measurableSet_Icc).mono fun t ht =>
          mul_le_mul_of_nonneg_left (hbound t ht) (sq_nonneg t)
      _ = _ := by
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hρ.le,
          intervalIntegral.integral_mul_const, integral_pow]
        ring
  have hid : ballAverage h ρ v - h v = (∫ u in B, h (v + u) - h v ∂ν) / ρ ^ 3 := by
    rw [ballAverage, integral_sub (raw_integrableOn_ball (by fun_prop) 0 ρ)
      (integrableOn_const (LiebOxford.Blueprint.T2O.Helpers.nu_ball_lt_top 0 ρ).ne), setIntegral_const, measureReal_def,
      LiebOxford.Blueprint.T2O.Helpers.nu_ball_toReal hρ.le, smul_eq_mul]
    field_simp
  have hK : K = b * L + Real.sqrt (E / (3 * b)) := by
    dsimp only [K]
    rw [← Real.sqrt_mul (inv_nonneg.mpr hb.le)]
    congr 2
    ring
  rw [hid, abs_div, abs_of_pos (pow_pos hρ 3), ← hK, div_le_iff₀ (pow_pos hρ 3)]
  exact abs_integral_le_integral_abs.trans (hradial.trans_eq (mul_comm _ _))

/-- Proof of Lemma S13 (translation of balls). Translate the averaging ball along the line between its two centres. -/
theorem ballAverage_change_le {h g : R3 → ℝ} (hh : ContDiff ℝ 1 h) (hg : Continuous g)
    (hgrad : ∀ x, ‖fderiv ℝ h x‖ ≤ g x) {L ρ R : ℝ} (hgL : ∀ x, g x ≤ L)
    (hρ : 0 < ρ) (y z : R3)
    (hsub : ∀ t ∈ Icc (0 : ℝ) 1, Metric.ball (y + t • (z - y)) ρ ⊆ Metric.ball y R) :
    |ballAverage h ρ z - ballAverage h ρ y| ≤
      ‖z - y‖ * (Real.sqrt (∫ w in Metric.ball y R, g w ^ 2 ∂ν) / Real.sqrt (ρ ^ 3)) := by
  let B := Metric.ball (0 : R3) ρ
  let μ := (volume : Measure ℝ).restrict (Icc 0 1)
  let νB := Measure.restrict ν B
  let p := fun t : ℝ => y + t • (z - y)
  let Q : ℝ × R3 → ℝ := fun a => g (p a.1 + a.2)
  let E := ∫ w in Metric.ball y R, g w ^ 2 ∂ν
  have hg0 (x : R3) : 0 ≤ g x := (norm_nonneg _).trans (hgrad x)
  have hQ : Continuous Q := by dsimp only [Q, p]; fun_prop
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (by simp [Real.volume_Icc])
  have : IsFiniteMeasure νB := isFiniteMeasure_restrict.mpr (LiebOxford.Blueprint.T2O.Helpers.nu_ball_lt_top 0 ρ).ne
  have hQi : Integrable Q (μ.prod νB) :=
    integrable_bounded hQ.measurable L (ae_of_all _ fun a => by
      dsimp only [Q]; rw [abs_of_nonneg (hg0 _)]; exact hgL _)
  have hcomp (u : R3) : |h (z + u) - h (y + u)| ≤ ‖z - y‖ * ∫ t, Q (t, u) ∂μ := by
    have hc (t : ℝ) : y + u + t • (z - y) = p t + u := by dsimp [p]; abel
    have hline := line_change_le hh hg hgrad (y + u) (z - y) zero_le_one
    simp_rw [hc] at hline
    have hp1 : p 1 = z := by dsimp [p]; rw [one_smul]; abel
    have hp0 : p 0 = y := by simp [p]
    simpa only [hp0, hp1] using
      (show |h (p 1 + u) - h (p 0 + u)| ≤ ‖z - y‖ * ∫ t, Q (t, u) ∂μ from hline)
  have hbd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (∫ u, Q (t, u) ∂νB) ≤ Real.sqrt (ρ ^ 3) * Real.sqrt E := by
    have hcs := integral_mul_le_sqrt_mul_sqrt
      (μ := νB) (a := fun _ => (1 : ℝ)) (b := fun u => Q (t, u))
      (fun _ => zero_le_one) (fun _ => hg0 _)
      (integrable_const _) (raw_integrableOn_ball (by dsimp only [Q]; fun_prop) 0 ρ)
    have hconst : (∫ _u, (1 : ℝ) ^ 2 ∂νB) = ρ ^ 3 := by
      change (∫ _u in B, (1 : ℝ) ^ 2 ∂ν) = _
      rw [setIntegral_const, measureReal_def, LiebOxford.Blueprint.T2O.Helpers.nu_ball_toReal (x := (0 : R3)) hρ.le,
        smul_eq_mul, one_pow, mul_one]
    simp only [hconst, one_mul] at hcs
    refine hcs.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _))
    change (∫ u in B, g (p t + u) ^ 2 ∂ν) ≤ E
    rw [raw_ball_translate (fun w => g w ^ 2)]
    exact setIntegral_mono_set (raw_integrableOn_ball (hg.pow 2) y R)
      (ae_of_all _ fun _ => sq_nonneg _) (.of_forall (hsub t ht))
  have htime : (∫ t, ∫ u, Q (t, u) ∂νB ∂μ) ≤ Real.sqrt (ρ ^ 3) * Real.sqrt E := by
    refine (integral_mono_ae hQi.integral_prod_left (integrable_const _)
      ((ae_restrict_mem measurableSet_Icc).mono hbd)).trans_eq ?_
    change (∫ _t in Icc (0 : ℝ) 1, Real.sqrt (ρ ^ 3) * Real.sqrt E) = _
    simp [measureReal_def, Real.volume_Icc]
  have hiz : IntegrableOn (fun u => h (z + u)) B ν := raw_integrableOn_ball (by fun_prop) 0 ρ
  have hiy : IntegrableOn (fun u => h (y + u)) B ν := raw_integrableOn_ball (by fun_prop) 0 ρ
  have hid : ballAverage h ρ z - ballAverage h ρ y =
      (∫ u in B, h (z + u) - h (y + u) ∂ν) / ρ ^ 3 := by
    rw [ballAverage, ballAverage, ← sub_div, integral_sub hiz hiy]
  rw [hid, abs_div, abs_of_pos (pow_pos hρ 3), div_le_iff₀ (pow_pos hρ 3)]
  calc
    _ ≤ ∫ u in B, |h (z + u) - h (y + u)| ∂ν := abs_integral_le_integral_abs
    _ ≤ ∫ u, ‖z - y‖ * (∫ t, Q (t, u) ∂μ) ∂νB :=
      integral_mono (hiz.sub hiy).abs (hQi.integral_prod_right.const_mul _) hcomp
    _ = ‖z - y‖ * (∫ t, ∫ u, Q (t, u) ∂νB ∂μ) := by
      rw [integral_const_mul, ← MeasureTheory.integral_prod_symm Q hQi,
        MeasureTheory.integral_prod Q hQi]
    _ ≤ ‖z - y‖ * (Real.sqrt (ρ ^ 3) * Real.sqrt E) :=
      mul_le_mul_of_nonneg_left htime (norm_nonneg _)
    _ = _ := by
      have hs : 0 < Real.sqrt (ρ ^ 3) := Real.sqrt_pos.mpr (pow_pos hρ 3)
      calc
        _ = (‖z - y‖ * (Real.sqrt E / Real.sqrt (ρ ^ 3))) *
            (Real.sqrt (ρ ^ 3) * Real.sqrt (ρ ^ 3)) := by
          field_simp [hs.ne']
        _ = _ := by rw [← pow_two (Real.sqrt (ρ ^ 3)), Real.sq_sqrt (pow_nonneg hρ.le _)]

end

end LiebOxford.Blueprint.T2O.GEO
