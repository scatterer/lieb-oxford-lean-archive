import LO_T2O_GEO_Common

/-! Lemma S12 of the Supplemental Material: one stable observation point supplies comparison balls for both integrals. -/

open MeasureTheory Set
open scoped Classical ENNReal
open LiebOxford (R3)
open LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.T2

namespace LiebOxford.Blueprint.T2O.GEO

noncomputable section

local notation "ν" => Units.raw.space

private theorem sqrt_two_le_three_halves : Real.sqrt 2 ≤ 3 / 2 := by
  nlinarith [Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num), Real.sqrt_nonneg (2 : ℝ)]

private theorem radius_ratios {R a b : ℝ} (hR : 0 < R)
    (ha : (1 - oEps) * R ≤ a ∧ a ≤ (1 + oEps) * R)
    (hb : (1 - oEps) * R ≤ b ∧ b ≤ (1 + oEps) * R) :
    (1 - oBeta) * a ≤ b ∧ b ≤ (1 + oBeta) * a := by
  have hl : (1 - oBeta) * (1 + oEps) ≤ 1 - oEps := by norm_num [oBeta, oEps]
  have hu : 1 + oEps ≤ (1 + oBeta) * (1 - oEps) := by norm_num [oBeta, oEps]
  constructor
  · calc
      (1 - oBeta) * a ≤ (1 - oBeta) * ((1 + oEps) * R) :=
        mul_le_mul_of_nonneg_left ha.2 one_sub_oBeta_pos.le
      _ ≤ (1 - oEps) * R := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hl hR.le
      _ ≤ b := hb.1
  · calc
      b ≤ (1 + oEps) * R := hb.2
      _ ≤ (1 + oBeta) * ((1 - oEps) * R) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hu hR.le
      _ ≤ (1 + oBeta) * a := mul_le_mul_of_nonneg_left ha.1 one_add_oBeta_pos.le

/-- Exact rational certification of the factor after the common radius cancels. -/
private theorem weight_factor :
    (27 / 25) * (1 + oEps) ^ 7 <
      (2 / 5) * (Real.sqrt 2 * oA) ^ 3 * (1 - oEps) ^ 7 := by
  have hs := Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num)
  have hsq : ((27 / 25) * (1 + oEps) ^ 7 : ℝ) ^ 2 <
      8 * (((2 / 5) * oA ^ 3 * (1 - oEps) ^ 7) ^ 2) := by
    norm_num [oEps, oA]
  have hexp : ((2 / 5) * (Real.sqrt 2 * oA) ^ 3 * (1 - oEps) ^ 7) ^ 2 =
      8 * (((2 / 5) * oA ^ 3 * (1 - oEps) ^ 7) ^ 2) := by
    calc
      _ = (Real.sqrt 2 ^ 2) ^ 3 * (((2 / 5) * oA ^ 3 * (1 - oEps) ^ 7) ^ 2) := by ring
      _ = _ := by rw [hs]; norm_num
  have hnn : 0 ≤ (2 / 5) * (Real.sqrt 2 * oA) ^ 3 * (1 - oEps) ^ 7 := by
    have := oA_pos
    have := one_sub_oEps_pos
    positivity
  rw [← hexp] at hsq
  by_contra! h
  exact (not_lt_of_ge (pow_le_pow_left₀ hnn h 2)) hsq

private theorem weight_scaled {R : ℝ} (hR : 0 < R) :
    (27 / 25) * (((1 - oEps) * R)⁻¹ ^ 4 * ((1 + oEps) * R) ^ 3) ≤
      ((1 + oEps) * R)⁻¹ ^ 4 * ((2 / 5) * (Real.sqrt 2 * oA * ((1 - oEps) * R)) ^ 3) := by
  have hlo := one_sub_oEps_pos
  have hhi := one_add_oEps_pos
  have hu : (27 / 25) * (((1 - oEps) * R)⁻¹ ^ 4 * ((1 + oEps) * R) ^ 3) =
      ((27 / 25) * (1 + oEps) ^ 3 / (1 - oEps) ^ 4) / R := by
    field_simp [hlo.ne', hR.ne']
  have hl : ((1 + oEps) * R)⁻¹ ^ 4 * ((2 / 5) * (Real.sqrt 2 * oA * ((1 - oEps) * R)) ^ 3) =
      ((2 / 5) * (Real.sqrt 2 * oA) ^ 3 * (1 - oEps) ^ 3 / (1 + oEps) ^ 4) / R := by
    field_simp [hhi.ne', hR.ne']
  rw [hu, hl]
  apply div_le_div_of_nonneg_right _ hR.le
  apply (div_le_div_iff₀ (pow_pos hlo 4) (pow_pos hhi 4)).2
  convert weight_factor.le using 1 <;> ring

private theorem weight_nonneg (R : ℝ) (v : R3) : 0 ≤ blichfeldtWeight R v := by
  unfold blichfeldtWeight
  split_ifs <;> positivity

private theorem weight_zero {R : ℝ} (hR : 0 < R) {v : R3} (hv : R ≤ ‖v‖) :
    blichfeldtWeight R v = 0 := by
  rw [blichfeldtWeight, ite_eq_left hR, max_eq_right]
  exact sub_nonpos.mpr
    ((one_le_div (sq_pos_of_pos hR)).mpr (pow_le_pow_left₀ hR.le hv 2))

private theorem weight_mono {R S : ℝ} (hR : 0 < R) (hRS : R ≤ S) (v : R3) :
    blichfeldtWeight R v ≤ blichfeldtWeight S v := by
  rw [blichfeldtWeight, ite_eq_left hR, blichfeldtWeight, ite_eq_left (hR.trans_le hRS)]
  exact max_le_max
    (sub_le_sub_left (div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hR)
      (pow_le_pow_left₀ hR.le hRS 2)) _) le_rfl

private theorem weight_lintegral {ρ : ℝ} (hρ : 0 < ρ) (x : R3) :
    (∫⁻ y in Metric.ball x ρ, ENNReal.ofReal (blichfeldtWeight ρ (y - x)) ∂ν) =
      ENNReal.ofReal ((2 / 5) * ρ ^ 3) := by
  obtain ⟨hi, he⟩ := LiebOxford.Blueprint.T2O.Helpers.blichfeldtWeight_integrates hρ
  have hf : Measurable (fun v : R3 => ENNReal.ofReal (blichfeldtWeight ρ v)) := by
    simp only [blichfeldtWeight, ite_eq_left hρ]
    fun_prop
  have hfull : (∫⁻ y in Metric.ball x ρ, ENNReal.ofReal (blichfeldtWeight ρ (y - x)) ∂ν) =
      ∫⁻ y, ENNReal.ofReal (blichfeldtWeight ρ (y - x)) ∂ν := by
    rw [← lintegral_indicator measurableSet_ball]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ Metric.ball x ρ
    · rw [indicator_of_mem hy]
    · rw [indicator_of_notMem hy, weight_zero hρ, ENNReal.ofReal_zero]
      simpa only [Metric.mem_ball, dist_eq_norm, not_lt] using hy
  rw [hfull]
  simp_rw [sub_eq_add_neg]
  rw [(measurePreserving_raw_add_right (-x)).lintegral_comp hf,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (weight_nonneg ρ)), he]

theorem weight_proof : T2OWeightStatement := by
  intro r hr hp x
  change ENNReal.ofReal (27 / 25) *
        (∫⁻ y in goodSet r,
          ENNReal.ofReal ((r y)⁻¹ ^ 4 * (Metric.ball y (r y)).indicator 1 x) ∂ν) ≤ _
  by_cases hex : ∃ y₀ ∈ goodSet r, x ∈ Metric.ball y₀ (r y₀)
  · obtain ⟨y₀, hy₀, hx₀⟩ := hex
    let R := r y₀
    let lo := (1 - oEps) * R
    let hi := (1 + oEps) * R
    let ρ := Real.sqrt 2 * oA * lo
    have hR : 0 < R := hp y₀
    have hlo : 0 < lo := mul_pos one_sub_oEps_pos hR
    have hhi : 0 < hi := mul_pos one_add_oEps_pos hR
    have hρ : 0 < ρ := mul_pos (mul_pos (Real.sqrt_pos.mpr zero_lt_two) oA_pos) hlo
    have hx₀' : ‖x - y₀‖ < R := by
      simpa only [Metric.mem_ball, dist_eq_norm] using hx₀
    have hbr (z : R3) (hz : ‖z - y₀‖ ≤ 4 * R) : lo ≤ r z ∧ r z ≤ hi :=
      stable_bounds hy₀ hR hz
    have hcover (y : R3) (hy : y ∈ goodSet r) (hxy : x ∈ Metric.ball y (r y)) :
        lo ≤ r y ∧ y ∈ Metric.ball x hi := by
      have hxy' : ‖x - y‖ < r y := by
        simpa only [Metric.mem_ball, dist_eq_norm] using hxy
      have hyx : ‖y - x‖ < r y := by rwa [norm_sub_rev]
      have hlx : (1 - oEps) * r y ≤ r x :=
        (stable_bounds hy (hp y) (hxy'.le.trans (by linarith [hp y]))).1
      have hux : r x ≤ hi := (hbr x (hx₀'.le.trans (by linarith))).2
      have hry : r y ≤ ((1 + oEps) / (1 - oEps)) * R := by
        rw [div_mul_eq_mul_div, le_div_iff₀ one_sub_oEps_pos, mul_comm]
        exact hlx.trans hux
      have hsum : (1 + oEps) / (1 - oEps) + 1 ≤ 4 := by norm_num [oEps]
      have hdist : ‖y - y₀‖ ≤ 4 * R := calc
        ‖y - y₀‖ ≤ ‖y - x‖ + ‖x - y₀‖ := norm_sub_le_norm_sub_add_norm_sub y x y₀
        _ ≤ ((1 + oEps) / (1 - oEps)) * R + R :=
          add_le_add (hyx.le.trans hry) hx₀'.le
        _ ≤ 4 * R := by
          rw [← add_one_mul]
          exact mul_le_mul_of_nonneg_right hsum hR.le
      obtain ⟨hl, hu⟩ := hbr y hdist
      exact ⟨hl, by rw [Metric.mem_ball, dist_eq_norm]; exact hyx.trans_le hu⟩
    have hup :
        (∫⁻ y in goodSet r,
          ENNReal.ofReal ((r y)⁻¹ ^ 4 * (Metric.ball y (r y)).indicator 1 x) ∂ν) ≤
        ENNReal.ofReal (lo⁻¹ ^ 4 * hi ^ 3) := by
      let c := ENNReal.ofReal (lo⁻¹ ^ 4)
      have hle (y : R3) (hy : y ∈ goodSet r) :
          ENNReal.ofReal ((r y)⁻¹ ^ 4 * (Metric.ball y (r y)).indicator 1 x) ≤
            (Metric.ball x hi).indicator (fun _ => c) y := by
        by_cases hv : x ∈ Metric.ball y (r y)
        · obtain ⟨hl, hmem⟩ := hcover y hy hv
          rw [indicator_of_mem hv, indicator_of_mem hmem, Pi.one_apply, mul_one]
          exact ENNReal.ofReal_le_ofReal (inv_pow_le_of_le hlo hl 4)
        · simp [indicator_of_notMem hv]
      refine (setLIntegral_mono' (isClosed_goodSet hr hp).measurableSet hle).trans
        ((lintegral_mono' Measure.restrict_le_self le_rfl).trans_eq ?_)
      rw [lintegral_indicator measurableSet_ball, setLIntegral_const,
        LiebOxford.Blueprint.T2O.Helpers.nu_ball_eq hhi.le, ← ENNReal.ofReal_mul (by positivity : 0 ≤ lo⁻¹ ^ 4)]
    have hrad : ρ + R + (3 / 2) * hi ≤ 4 * R := by
      have hcoef : Real.sqrt 2 * oA * (1 - oEps) + 1 + (3 / 2) * (1 + oEps) ≤ 4 := by
        norm_num [oEps, oA]
        linarith [sqrt_two_le_three_halves]
      convert mul_le_mul_of_nonneg_right hcoef hR.le using 1
      dsimp [ρ, lo, hi]
      ring
    have hball (y : R3) (hy : y ∈ Metric.ball x ρ) : y ∈ packSet r ∧ lo ≤ r y ∧ r y ≤ hi := by
      have hy' : ‖y - x‖ < ρ := by simpa only [Metric.mem_ball, dist_eq_norm] using hy
      have hdist : ‖y - y₀‖ ≤ ρ + R :=
        (norm_sub_le_norm_sub_add_norm_sub y x y₀).trans (add_le_add hy'.le hx₀'.le)
      have hyb := hbr y (hdist.trans (by linarith))
      refine ⟨stable_of_bounds (hp y) (fun z hz => ?_), hyb⟩
      have hzdist : ‖z - y₀‖ ≤ 4 * R := calc
        ‖z - y₀‖ ≤ ‖z - y‖ + ‖y - y₀‖ := norm_sub_le_norm_sub_add_norm_sub z y y₀
        _ ≤ (3 / 2) * hi + (ρ + R) :=
          add_le_add (hz.trans (mul_le_mul_of_nonneg_left hyb.2 (by norm_num))) hdist
        _ ≤ 4 * R := by linarith only [hrad]
      exact radius_ratios hR hyb (hbr z hzdist)
    have hdown :
        ENNReal.ofReal (hi⁻¹ ^ 4 * ((2 / 5) * ρ ^ 3)) ≤
          ∫⁻ y in packSet r, ENNReal.ofReal ((r y)⁻¹ ^ 4 * packWeight r y x) ∂ν := by
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ hi⁻¹ ^ 4), ← weight_lintegral hρ x,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (setLIntegral_mono' measurableSet_ball (fun y hy => ?_)).trans
        (lintegral_mono' (Measure.restrict_mono (fun y hy => (hball y hy).1) le_rfl) le_rfl)
      obtain ⟨_, hl, hu⟩ := hball y hy
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ hi⁻¹ ^ 4)]
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul (inv_pow_le_of_le (hp y) hu 4)
      · unfold packWeight
        exact weight_mono hρ (mul_le_mul_of_nonneg_left hl
          (mul_nonneg (Real.sqrt_nonneg 2) oA_pos.le)) _
      · exact weight_nonneg _ _
      · positivity
    calc
      _ ≤ ENNReal.ofReal (27 / 25) * ENNReal.ofReal (lo⁻¹ ^ 4 * hi ^ 3) :=
        mul_le_mul_right hup _
      _ ≤ ENNReal.ofReal (hi⁻¹ ^ 4 * ((2 / 5) * ρ ^ 3)) := by
        rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 27 / 25)]
        exact ENNReal.ofReal_le_ofReal (weight_scaled hR)
      _ ≤ _ := hdown
  · have hzero :
        (∫⁻ y in goodSet r,
          ENNReal.ofReal ((r y)⁻¹ ^ 4 * (Metric.ball y (r y)).indicator 1 x) ∂ν) = 0 := by
      rw [← lintegral_zero (μ := Measure.restrict ν (goodSet r))]
      exact setLIntegral_congr_fun (isClosed_goodSet hr hp).measurableSet fun y hy => by
        have hx : x ∉ Metric.ball y (r y) := fun h => hex ⟨y, hy, h⟩
        simp [indicator_of_notMem hx]
    rw [hzero, mul_zero]
    exact zero_le

end

end LiebOxford.Blueprint.T2O.GEO
