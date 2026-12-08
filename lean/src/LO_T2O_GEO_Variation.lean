import LO_T2O_GEO_Averages
import LO_T2O_GEO_Clamp

/-! Lemma S13 of the Supplemental Material: at an observation point outside the good set, the local energy in a band of comparable radii is bounded below. -/

open MeasureTheory Set
open scoped Classical ENNReal Gradient
open LiebOxford (R3)
open LiebOxford.Blueprint.C0

namespace LiebOxford.Blueprint.T2O.GEO

noncomputable section

local notation "ν" => Units.raw.space

private theorem sqrt_two_le : Real.sqrt 2 ≤ 57 / 40 := by
  apply le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by norm_num)
  rw [Real.sq_sqrt (by norm_num)]
  norm_num

/-- The local energy bound in F.4, with the smoothed clamp from F.1. -/
private theorem local_energy_lower {R : ℝ} (hR : 0 < R)
    {h g : R3 → ℝ} (hh : ContDiff ℝ 1 h) (hg : Continuous g)
    (hgrad : ∀ w, ‖fderiv ℝ h w‖ ≤ g w)
    (hgL : ∀ w, g w ≤ (((1 - oEps) * R)⁻¹) ^ 2)
    {y z : R3} (hd : ‖z - y‖ ≤ 4 * R)
    (hjump : (499 / 500) * (oEps / ((1 + oEps) * R)) ≤ |h z - h y|) :
    oEps ^ 3 / (25 * R) ≤ ∫ w in Metric.ball y ((23 / 5) * R), g w ^ 2 ∂ν := by
  let ρ := (3 / 5 : ℝ) * R
  let b := oEps * R / 6
  let L := (((1 - oEps) * R)⁻¹) ^ 2
  let T := ∫ w in Metric.ball y ((23 / 5) * R), g w ^ 2 ∂ν
  let S := Real.sqrt (T / (oEps * R))
  have hρ : 0 < ρ := mul_pos (by norm_num) hR
  have hb : 0 < b := div_pos (mul_pos oEps_pos hR) (by norm_num)
  have hbρ : b ≤ ρ := by
    dsimp only [b, ρ]
    norm_num [oEps]
    linarith only [hR]
  have hεR : 0 < oEps * R := mul_pos oEps_pos hR
  have hT : 0 ≤ T := integral_nonneg fun _ => sq_nonneg _
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  let p := fun t : ℝ => y + t • (z - y)
  have hp0 : p 0 = y := by simp [p]
  have hp1 : p 1 = z := by dsimp [p]; rw [one_smul]; abel
  have hsub (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      Metric.ball (p t) ρ ⊆ Metric.ball y ((23 / 5) * R) := by
    intro w hw
    have hwt : ‖w - p t‖ < ρ := by simpa only [Metric.mem_ball, dist_eq_norm] using hw
    have hpy : ‖p t - y‖ ≤ 4 * R := by
      dsimp only [p]
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
      calc
        _ ≤ 1 * ‖z - y‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
        _ ≤ 4 * R := by rwa [one_mul]
    rw [Metric.mem_ball, dist_eq_norm]
    calc
      ‖w - y‖ ≤ ‖w - p t‖ + ‖p t - y‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < ρ + 4 * R := add_lt_add_of_lt_of_le hwt hpy
      _ = (23 / 5) * R := by dsimp only [ρ]; ring
  have hrad : Real.sqrt (T / (3 * b)) = Real.sqrt 2 * S := by
    have heq : T / (3 * b) = 2 * (T / (oEps * R)) := by
      dsimp only [b]
      field_simp [oEps_pos.ne', hR.ne']
      ring
    rw [heq, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hpoint (v : R3) (hv : Metric.ball v ρ ⊆ Metric.ball y ((23 / 5) * R)) :
      |ballAverage h ρ v - h v| ≤ b * L + Real.sqrt 2 * S := by
    rw [← hrad]
    apply (point_ballAverage_le hh hg hgrad hgL hb hbρ v).trans
    apply add_le_add_right
    apply Real.sqrt_le_sqrt
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact setIntegral_mono_set (raw_integrableOn_ball (hg.pow 2) y _) (ae_of_all _ fun _ => sq_nonneg _)
      (.of_forall hv)
  have hay := hpoint y (hp0 ▸ hsub 0 ⟨le_rfl, zero_le_one⟩)
  have haz := hpoint z (hp1 ▸ hsub 1 ⟨zero_le_one, le_rfl⟩)
  have hbridge : |ballAverage h ρ z - ballAverage h ρ y| ≤ (2 / 5) * S := by
    have hx : Real.sqrt T = Real.sqrt (oEps * R) * S := by
      dsimp only [S]
      rw [← Real.sqrt_mul hεR.le]
      congr 1
      field_simp [oEps_pos.ne', hR.ne']
    have hc : 4 * R * Real.sqrt (oEps * R) ≤ (2 / 5) * Real.sqrt (ρ ^ 3) := by
      apply le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity)
      rw [mul_pow (4 * R), mul_pow (2 / 5 : ℝ), Real.sq_sqrt hεR.le, Real.sq_sqrt (pow_nonneg hρ.le 3)]
      dsimp only [ρ]
      norm_num [oEps]
      nlinarith only [pow_pos hR 3]
    calc
      _ ≤ ‖z - y‖ * (Real.sqrt T / Real.sqrt (ρ ^ 3)) :=
        ballAverage_change_le hh hg hgrad hgL hρ y z hsub
      _ ≤ (4 * R) * (Real.sqrt T / Real.sqrt (ρ ^ 3)) :=
        mul_le_mul_of_nonneg_right hd (by positivity)
      _ = (4 * R * Real.sqrt (oEps * R) * S) / Real.sqrt (ρ ^ 3) := by rw [hx]; ring
      _ ≤ _ := (div_le_iff₀ (Real.sqrt_pos.mpr (pow_pos hρ 3))).mpr (by
        convert mul_le_mul_of_nonneg_right hc hS using 1
        ring)
  have htotal : |h z - h y| ≤ 2 * b * L + (13 / 4) * S := by
    have ht : |h z - h y| ≤ |ballAverage h ρ z - h z| +
        |ballAverage h ρ z - ballAverage h ρ y| + |ballAverage h ρ y - h y| := by
      have h1 := abs_sub_le (h z) (ballAverage h ρ z) (h y)
      have h2 := abs_sub_le (ballAverage h ρ z) (ballAverage h ρ y) (h y)
      rw [abs_sub_comm (h z) (ballAverage h ρ z)] at h1
      linarith only [h1, h2]
    calc
      _ ≤ _ := ht
      _ ≤ (b * L + Real.sqrt 2 * S) + (2 / 5) * S + (b * L + Real.sqrt 2 * S) :=
        add_le_add (add_le_add haz hbridge) hay
      _ = 2 * b * L + (2 * Real.sqrt 2 + 2 / 5) * S := by ring
      _ ≤ _ := add_le_add_right
        (mul_le_mul_of_nonneg_right (by linarith only [sqrt_two_le]) hS) _
  have hgap_budget :
      (33 / 50) * (oEps / R) + 2 * b * L ≤ (499 / 500) * (oEps / ((1 + oEps) * R)) := by
    calc
      _ = ((33 / 50) * oEps + 2 * (oEps / 6) / (1 - oEps) ^ 2) / R := by
        dsimp only [b, L]
        field_simp [one_sub_oEps_pos.ne', hR.ne']
      _ ≤ ((499 / 500) * oEps / (1 + oEps)) / R :=
        div_le_div_of_nonneg_right (by norm_num [oEps]) hR.le
      _ = _ := by rw [div_div, mul_div_assoc]
  have hlocal : (33 / 50) * (oEps / R) ≤ (13 / 4) * S := by
    linarith only [hgap_budget.trans (hjump.trans htotal)]
  have hroot : (1 / 5) * (oEps / R) ≤ S := by
    linarith only [hlocal, (div_pos oEps_pos hR).le]
  have hroot0 : 0 ≤ (1 / 5) * (oEps / R) :=
    mul_nonneg (by norm_num) (div_nonneg oEps_pos.le hR.le)
  have hsq := pow_le_pow_left₀ hroot0 hroot 2
  rw [show S ^ 2 = T / (oEps * R) from Real.sq_sqrt (div_nonneg hT hεR.le)] at hsq
  convert (le_div_iff₀ hεR).mp hsq using 1
  field_simp [hR.ne']
  ring

private theorem variation_point {r : R3 → ℝ} (hr : ContDiff ℝ 1 r)
    (hp : ∀ w, 0 < r w) (hgrad : ∀ w, ‖∇ r w‖ ≤ 1) {y : R3} (hy : y ∉ goodSet r) :
    ENNReal.ofReal ((r y)⁻¹ ^ 4) ≤
      ENNReal.ofReal (25 / oEps ^ 3) * (ENNReal.ofReal ((r y)⁻¹ ^ 3) *
        ∫⁻ w in radiusRegion r (23 / 5) (1 - oEps) (1 + oEps) y,
          ENNReal.ofReal (‖∇ (fun x => (r x)⁻¹) w‖ ^ 2) ∂ν) := by
  obtain ⟨z, h, g, hd, hh, hg, hgh, hgL, hgq, hgz, hjump⟩ := exists_variation_test hr hp hgrad hy
  let B := Metric.ball y ((23 / 5) * r y)
  let G := radiusRegion r (23 / 5) (1 - oEps) (1 + oEps) y
  let F := fun w => ENNReal.ofReal (‖∇ (fun x => (r x)⁻¹) w‖ ^ 2)
  have hT : oEps ^ 3 / (25 * r y) ≤ ∫ w in B, g w ^ 2 ∂ν :=
    local_energy_lower (hp y) hh hg hgh hgL hd hjump
  have hcomp : ENNReal.ofReal (∫ w in B, g w ^ 2 ∂ν) ≤ ∫⁻ w in G, F w ∂ν := by
    have hi : IntegrableOn (fun w => g w ^ 2) B ν := raw_integrableOn_ball (hg.pow 2) y _
    have hG : MeasurableSet G :=
      measurableSet_radiusRegion hr.continuous (23 / 5) (1 - oEps) (1 + oEps) y
    have hB : MeasurableSet B := measurableSet_ball
    rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _),
      ← lintegral_indicator hG]
    refine (setLIntegral_mono' hB (fun w hw => ?_)).trans
      (lintegral_mono' Measure.restrict_le_self le_rfl)
    by_cases hmem : r w ∈ Icc ((1 - oEps) * r y) ((1 + oEps) * r y)
    · have hw' : w ∈ G := ⟨by simpa only [B, Metric.mem_ball, dist_eq_norm] using hw, hmem⟩
      rw [indicator_of_mem hw']
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ((norm_nonneg _).trans (hgh w)) (hgq w) 2)
    · rw [hgz w hmem]
      simp
  have hR := hp y
  have hc : 0 ≤ 25 / oEps ^ 3 := by have := oEps_pos; positivity
  have hq : 0 ≤ (r y)⁻¹ ^ 3 := pow_nonneg (inv_nonneg.mpr hR.le) _
  have heq : (r y)⁻¹ ^ 4 = (25 / oEps ^ 3) * ((r y)⁻¹ ^ 3 * (oEps ^ 3 / (25 * r y))) := by
    field_simp [oEps_pos.ne', hR.ne']
  rw [heq, ENNReal.ofReal_mul hc, ENNReal.ofReal_mul hq]
  exact mul_le_mul_right (mul_le_mul_right ((ENNReal.ofReal_le_ofReal hT).trans hcomp) _) _

theorem variation_proof : T2OVariationStatement := by
  intro r hr hp hgrad
  let d : ℝ := 23 / 5
  let lo := 1 - oEps
  let hi := 1 + oEps
  let G := radiusRegion r d lo hi
  let S := (goodSet r)ᶜ
  let K : ℝ := 25 / oEps ^ 3
  let F : R3 → ℝ≥0∞ := fun w => ENNReal.ofReal (‖∇ (fun x => (r x)⁻¹) w‖ ^ 2)
  have hd : 0 < d := by norm_num [d]
  have hc : 0 ≤ K := by dsimp [K]; have := oEps_pos; positivity
  have hvol : (d * hi / lo) ^ 3 < 100 := by norm_num [d, hi, lo, oEps]
  have hK : K * 100 = oVarConst := by norm_num [K, oEps, oVarConst]
  have hF : Measurable F := by
    dsimp only [F]
    simp_rw [norm_gradient_eq_fderiv]
    exact (((contDiff_reciprocal hr hp).continuous_fderiv one_ne_zero).norm.pow 2).measurable.ennreal_ofReal
  have hS : MeasurableSet S := (isClosed_goodSet hr.continuous hp).isOpen_compl.measurableSet
  calc
    _ ≤ ∫⁻ y in S, ENNReal.ofReal K *
        (ENNReal.ofReal ((r y)⁻¹ ^ 3) * ∫⁻ w in G y, F w ∂ν) ∂ν :=
      setLIntegral_mono' hS fun y hy => variation_point hr hp hgrad hy
    _ = ENNReal.ofReal K *
        (∫⁻ y in S, ENNReal.ofReal ((r y)⁻¹ ^ 3) * ∫⁻ w in G y, F w ∂ν ∂ν) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal K * (ENNReal.ofReal ((d * hi / lo) ^ 3) * ∫⁻ w, F w ∂ν) :=
      mul_le_mul_right (radiusRegion_integral_le hr.continuous hp hd one_sub_oEps_pos one_add_oEps_pos S hF) _
    _ ≤ _ := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul hc]
      apply mul_le_mul_left
      exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hvol.le hc).trans_eq hK)

end

end LiebOxford.Blueprint.T2O.GEO
