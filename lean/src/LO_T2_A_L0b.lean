import LO_T2_Statement
import LO_C0_W_Coulomb
import LO_C0_Z_Setup

/-!
# Lemma 0b (`T2L0bStatement`, with Referee Fix F1)

Proves:
1. Signed capped potential continuity and explicit near/far modulus
   `|raw.pot f y - raw.pot f y'| ≤ 12 * M * r^2 + ‖y - y'‖ * oneNorm ν f / r^2`;
2. Sharp raw two-charge Coulomb continuity (0.4);
3. Unbounded raw `L¹ ∩ L^{4/3}` Coulomb integrability, a.e. finite potential, product-kernel
   representation, and explicit energy bound (0.5):
   `raw.energy h ≤ raw.mass h ^ 2 / 2 + raw.power h ^ 2 / 4 + 3 * raw.power h / 4`.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology
open LiebOxford.BlueprintVerify.ObstacleLift
open LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)

namespace LiebOxford.Blueprint.T2.A

noncomputable section

local notation "ν" => Units.raw.space

private theorem raw_pot_signed_modulus {f : R3 → ℝ} {M : ℝ}
    (hf : Integrable f ν) (hM : 0 ≤ M) (hcap : ∀ᵐ z ∂ν, |f z| ≤ M) :
    Continuous (raw.pot f) ∧
    ∀ (y y' : R3) (r : ℝ), 0 < ‖y - y'‖ → ‖y - y'‖ < r →
      |raw.pot f y - raw.pot f y'| ≤ 12 * M * r ^ 2 + ‖y - y'‖ * oneNorm ν f / r ^ 2 := by
  have hf_vol : Integrable f volume := (W.chart_integrable raw).1 hf
  have hcap_vol : ∀ᵐ z ∂volume, |f z| ≤ M := (W.chart_ae raw).1 hcap
  let fPos : R3 → ℝ := fun z => min (max (f z) 0) M
  let fNeg : R3 → ℝ := fun z => min (max (-f z) 0) M
  have hfPos_ae : fPos =ᵐ[volume] fun z => max (f z) 0 :=
    hcap_vol.mono fun z hz => min_eq_left (max_le ((le_abs_self _).trans hz) hM)
  have hfNeg_ae : fNeg =ᵐ[volume] fun z => max (-f z) 0 :=
    hcap_vol.mono fun z hz => min_eq_left (max_le ((neg_le_abs _).trans hz) hM)
  have hfPos_int : Integrable fPos volume := by
    refine hf_vol.norm.mono'
      ((hf_vol.aestronglyMeasurable.sup aestronglyMeasurable_const).congr hfPos_ae.symm)
      (ae_of_all _ fun z => ?_)
    have h0 : 0 ≤ fPos z := le_min (le_max_right _ _) hM
    rw [Real.norm_of_nonneg h0, Real.norm_eq_abs]
    exact (min_le_left _ _).trans (max_le (le_abs_self _) (abs_nonneg _))
  have hfNeg_int : Integrable fNeg volume := by
    refine hf_vol.norm.mono'
      ((hf_vol.neg.aestronglyMeasurable.sup aestronglyMeasurable_const).congr hfNeg_ae.symm)
      (ae_of_all _ fun z => ?_)
    have h0 : 0 ≤ fNeg z := le_min (le_max_right _ _) hM
    rw [Real.norm_of_nonneg h0, Real.norm_eq_abs]
    exact (min_le_left _ _).trans (max_le (neg_le_abs _) (abs_nonneg _))
  let gPos : R3 → ℝ := raw.dxDensity fPos
  let gNeg : R3 → ℝ := raw.dxDensity fNeg
  have hc3 : 0 < c ^ 3 := pow_pos c_pos 3
  have hgPos : AdmissibleBg gPos :=
    ⟨fun z => mul_nonneg hc3.le (le_min (le_max_right _ _) hM), hfPos_int.const_mul (c ^ 3),
      c ^ 3 * M, fun z => mul_le_mul_of_nonneg_left (min_le_right _ _) hc3.le⟩
  have hgNeg : AdmissibleBg gNeg :=
    ⟨fun z => mul_nonneg hc3.le (le_min (le_max_right _ _) hM), hfNeg_int.const_mul (c ^ 3),
      c ^ 3 * M, fun z => mul_le_mul_of_nonneg_left (min_le_right _ _) hc3.le⟩
  have hsplit_ae : raw.dxDensity f =ᵐ[volume] fun z => gPos z - gNeg z := by
    filter_upwards [hfPos_ae, hfNeg_ae] with z hp hn
    change c ^ 3 * f z = c ^ 3 * fPos z - c ^ 3 * fNeg z
    rw [hp, hn]
    rcases le_total (f z) 0 with hle | hge
    · rw [max_eq_right hle, max_eq_left (neg_nonneg.mpr hle)]; ring
    · rw [max_eq_left hge, max_eq_right (neg_nonpos.mpr hge)]; ring
  have hsum_ae : (fun z => gPos z + gNeg z) =ᵐ[volume] fun z => c ^ 3 * |f z| := by
    filter_upwards [hfPos_ae, hfNeg_ae] with z hp hn
    change c ^ 3 * fPos z + c ^ 3 * fNeg z = c ^ 3 * |f z|
    rw [hp, hn]
    rcases le_total (f z) 0 with hle | hge
    · rw [max_eq_right hle, max_eq_left (neg_nonneg.mpr hle), abs_of_nonpos hle]; ring
    · rw [max_eq_left hge, max_eq_right (neg_nonpos.mpr hge), abs_of_nonneg hge]; ring
  have hpot_split (y : R3) : raw.pot f y = coulombPot gPos y - coulombPot gNeg y := by
    unfold Units.pot
    rw [coulombPot_congr_ae hsplit_ae y]
    unfold coulombPot
    rw [← integral_sub (integrable_inv_norm_mul_of_admissibleBg hgPos y)
      (integrable_inv_norm_mul_of_admissibleBg hgNeg y)]
    refine integral_congr_ae (ae_of_all _ fun z => by ring)
  have hsum_int : (∫ z, gPos z) + (∫ z, gNeg z) = oneNorm ν f := by
    rw [← integral_add hgPos.integrable hgNeg.integrable, integral_congr_ae hsum_ae,
      integral_const_mul]
    unfold oneNorm
    rw [W.chart_integral raw]
    rfl
  have h4pi : 4 * Real.pi * (c ^ 3 * M) = 3 * M := by
    rw [c_cubed]
    field_simp [Real.pi_ne_zero]
  have hosc_all (y y' : R3) (r : ℝ) (hr : 0 < r) :
      |raw.pot f y - raw.pot f y'| ≤ 6 * M * r ^ 2 + ‖y - y'‖ * oneNorm ν f / r ^ 2 := by
    have hT : 0 < r⁻¹ := inv_pos.mpr hr
    have h1 := coulombPot_osc_le hgPos
      (fun z => mul_le_mul_of_nonneg_left (min_le_right _ _) hc3.le) hT y y'
    have h2 := coulombPot_osc_le hgNeg
      (fun z => mul_le_mul_of_nonneg_left (min_le_right _ _) hc3.le) hT y y'
    have htri : |raw.pot f y - raw.pot f y'| ≤
        |coulombPot gPos y - coulombPot gPos y'| + |coulombPot gNeg y - coulombPot gNeg y'| := by
      rw [hpot_split y, hpot_split y',
        show coulombPot gPos y - coulombPot gNeg y - (coulombPot gPos y' - coulombPot gNeg y') =
          (coulombPot gPos y - coulombPot gPos y') - (coulombPot gNeg y - coulombPot gNeg y') by ring]
      exact abs_sub _ _
    have hr2 : (r⁻¹) ^ 2 = (r ^ 2)⁻¹ := inv_pow r 2
    have hdiv : ∀ a : ℝ, a / (r⁻¹) ^ 2 = a * r ^ 2 := fun a => by rw [hr2, div_inv_eq_mul]
    rw [hdiv, h4pi, hr2] at h1 h2
    calc |raw.pot f y - raw.pot f y'|
        ≤ (3 * M * r ^ 2 + (r ^ 2)⁻¹ * (∫ z, gPos z) * ‖y - y'‖) +
          (3 * M * r ^ 2 + (r ^ 2)⁻¹ * (∫ z, gNeg z) * ‖y - y'‖) := htri.trans (add_le_add h1 h2)
      _ = 6 * M * r ^ 2 + ‖y - y'‖ * ((∫ z, gPos z) + (∫ z, gNeg z)) / r ^ 2 := by
          rw [div_eq_mul_inv]; ring
      _ = 6 * M * r ^ 2 + ‖y - y'‖ * oneNorm ν f / r ^ 2 := by rw [hsum_int]
  refine ⟨?_, fun y y' r _ hr => ?_⟩
  · rw [Metric.continuous_iff]
    intro y ε hε
    let r : ℝ := Real.sqrt (ε / (12 * (M + 1)))
    have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
    have hr_sq : r ^ 2 = ε / (12 * (M + 1)) := Real.sq_sqrt (by positivity)
    have hL_nn : 0 ≤ oneNorm ν f := integral_nonneg fun _ => abs_nonneg _
    let δ : ℝ := (ε / 2) * r ^ 2 / (oneNorm ν f + 1)
    have hδ : 0 < δ := by positivity
    refine ⟨δ, hδ, fun y' hy' => ?_⟩
    rw [Real.dist_eq]
    rw [dist_eq_norm, norm_sub_rev] at hy'
    have h1 := hosc_all y' y r hr
    rw [norm_sub_rev y' y] at h1
    have hterm1 : 6 * M * r ^ 2 < ε / 2 := by
      rw [hr_sq]
      have hM_lt : M < M + 1 := by linarith
      have hne : (0 : ℝ) < 12 * (M + 1) := by positivity
      calc 6 * M * (ε / (12 * (M + 1)))
          < 6 * (M + 1) * (ε / (12 * (M + 1))) := by
            have : 0 < ε / (12 * (M + 1)) := by positivity
            nlinarith
        _ = ε / 2 := by field_simp [hne.ne']; ring
    have hterm2 : ‖y - y'‖ * oneNorm ν f / r ^ 2 < ε / 2 := by
      have hlt1 : ‖y - y'‖ * oneNorm ν f < δ * (oneNorm ν f + 1) := by
        calc ‖y - y'‖ * oneNorm ν f ≤ ‖y - y'‖ * (oneNorm ν f + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
          _ < δ * (oneNorm ν f + 1) := mul_lt_mul_of_pos_right hy' (by positivity)
      have hval : δ * (oneNorm ν f + 1) / r ^ 2 = ε / 2 := by
        dsimp [δ]
        have h1ne : oneNorm ν f + 1 ≠ 0 := by positivity
        field_simp [h1ne, (sq_pos_of_pos hr).ne']
      calc ‖y - y'‖ * oneNorm ν f / r ^ 2
          < δ * (oneNorm ν f + 1) / r ^ 2 := div_lt_div_of_pos_right hlt1 (sq_pos_of_pos hr)
        _ = ε / 2 := hval
    linarith
  · have hr0 : 0 < r := lt_trans (by assumption) hr
    exact (hosc_all y y' r hr0).trans (by nlinarith [sq_nonneg r])

private theorem raw_two_charge_continuity {f g : R3 → ℝ} {Mplus : ℝ}
    (hf : Integrable f ν) (hg : Integrable g ν)
    (hfB : ∃ D : ℝ, ∀ᵐ y ∂ν, |f y| ≤ D) (hgB : ∃ D : ℝ, ∀ᵐ y ∂ν, |g y| ≤ D)
    (hMp : 0 ≤ Mplus) (hfgB : ∀ᵐ y ∂ν, |f y + g y| ≤ Mplus) :
    CoulombFinite raw f ∧ CoulombFinite raw g ∧
    Integrable (fun y => (f y - g y) * raw.pot (f + g) y) ν ∧
    raw.energy f - raw.energy g = (1 / 2) * ∫ y, (f y - g y) * raw.pot (f + g) y ∂ν ∧
    |raw.energy f - raw.energy g| ≤
      (5 / 4) * Mplus ^ (1 / 3 : ℝ) * oneNorm ν (f + g) ^ (2 / 3 : ℝ) * oneNorm ν (f - g) := by
  obtain ⟨Df, hDf⟩ := hfB
  obtain ⟨Dg, hDg⟩ := hgB
  have hfinF : CoulombFinite raw f :=
    W.coulombFinite_of_cap raw hf (abs_nonneg Df) (hDf.mono fun _ h => h.trans (le_abs_self Df))
  have hfinG : CoulombFinite raw g :=
    W.coulombFinite_of_cap raw hg (abs_nonneg Dg) (hDg.mono fun _ h => h.trans (le_abs_self Dg))
  have hpot_cont : Continuous (raw.pot (f + g)) :=
    (raw_pot_signed_modulus (hf.add hg) hMp hfgB).1
  have hpot_bnd (y : R3) :
      |raw.pot (f + g) y| ≤ (5 / 2) * Mplus ^ (1 / 3 : ℝ) * oneNorm ν (f + g) ^ (2 / 3 : ℝ) := by
    have h1 : |raw.pot (f + g) y| ≤ raw.pot (fun z => |(f + g) z|) y := by
      rw [W.pot_integral raw, W.pot_integral raw]
      refine abs_integral_le_integral_abs.trans_eq ?_
      simp only [abs_mul, abs_inv, abs_of_nonneg (norm_nonneg _)]
    have h2 := ((W.l2 raw).1 (hf.add hg) hMp hfgB).2.2.2.1 y
    have h52 : (3 / 2 : ℝ) + 1 = 5 / 2 := by norm_num
    rw [h52] at h2
    exact h1.trans h2
  have hprod_int : Integrable (fun y => (f y - g y) * raw.pot (f + g) y) ν := by
    let K := (5 / 2 : ℝ) * Mplus ^ (1 / 3 : ℝ) * oneNorm ν (f + g) ^ (2 / 3 : ℝ)
    refine ((hf.sub hg).norm.const_mul K).mono'
      ((hf.sub hg).aestronglyMeasurable.mul hpot_cont.aestronglyMeasurable)
      (ae_of_all _ fun y => ?_)
    rw [norm_mul, Real.norm_eq_abs, mul_comm K]
    exact mul_le_mul_of_nonneg_left (hpot_bnd y) (abs_nonneg _)
  have hsub_eq : raw.energy f - raw.energy g =
      (1 / 2) * ∫ y, (f y - g y) * raw.pot (f + g) y ∂ν := by
    let F := raw.dxDensity f
    let G := raw.dxDensity g
    have hF : CoulombIntegrable F := hfinF.1
    have hG : CoulombIntegrable G := hfinG.1
    have hsub : raw.dxDensity (f - g) = F - G := by
      ext x; simp only [F, G, W.dx_eq, Pi.sub_apply, mul_sub]
    have hadd : raw.dxDensity (f + g) = F + G := by
      ext x; simp only [F, G, W.dx_eq, Pi.add_apply, mul_add]
    have hi := two_mul_DirectCoulombBilinear_eq_integral_mul_coulombPot (hF.sub hG) (hF.add hG)
    have hpol : DirectCoulombBilinear (F - G) (F + G) = raw.energy f - raw.energy g := by
      change DirectCoulombBilinear (fun x => F x - G x) (F + G) = DirectCoulomb F - DirectCoulomb G
      rw [DirectCoulombBilinear_sub_left_loc hF hG (hF.add hG)]
      change DirectCoulombBilinear F (fun x => F x + G x) -
          DirectCoulombBilinear G (fun x => F x + G x) = _
      rw [DirectCoulombBilinear_add_right_loc hF hF hG,
        DirectCoulombBilinear_add_right_loc hG hF hG,
        DirectCoulomb_eq_bilinear hF, DirectCoulomb_eq_bilinear hG,
        DirectCoulombBilinear_symm hG hF]
      ring
    rw [← hpol, W.chart_integral raw, ← integral_const_mul, Units.pot, hadd]
    change 2 * DirectCoulombBilinear (F - G) (F + G) = ∫ x, (F - G) x * coulombPot (F + G) x at hi
    have hcoef (x : R3) : (F - G) x = W.weight raw * (f x - g x) := by rw [← hsub, W.dx_eq]; rfl
    simp_rw [hcoef] at hi
    simp only [mul_assoc] at hi
    linarith only [hi]
  have habs_le : |raw.energy f - raw.energy g| ≤
      (5 / 4) * Mplus ^ (1 / 3 : ℝ) * oneNorm ν (f + g) ^ (2 / 3 : ℝ) * oneNorm ν (f - g) := by
    rw [hsub_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have h := W.abs_integral_mul_le (hf.sub hg) hpot_bnd
    change |∫ y, (f y - g y) * raw.pot (f + g) y ∂ν| ≤ _ at h
    linarith only [h]
  exact ⟨hfinF, hfinG, hprod_int, hsub_eq, habs_le⟩

private theorem raw_L1_L43_energy_bound {h : R3 → ℝ}
    (hhNN : ∀ x, 0 ≤ h x) (hh1 : Integrable h ν)
    (hh43 : Integrable (fun x => h x ^ (4 / 3 : ℝ)) ν) :
    CoulombIntegrable (raw.dxDensity h) ∧
    (∀ᵐ x ∂ν, Integrable (fun y => h y * ‖x - y‖⁻¹) ν) ∧
    Integrable (hartreeKernel h h) (Measure.prod ν ν) ∧
    raw.energy h = (1 / 2) * ∫ p, hartreeKernel h h p ∂(Measure.prod ν ν) ∧
    raw.energy h ≤ raw.mass h ^ 2 / 2 + raw.power h ^ 2 / 4 + 3 * raw.power h / 4 := by
  have hc3 : 0 < c ^ 3 := pow_pos c_pos 3
  have : SFinite ν := by unfold Units.space; infer_instance
  have hh1_vol : Integrable h volume := (W.chart_integrable raw).1 hh1
  have hh43_vol : Integrable (fun x => h x ^ (4 / 3 : ℝ)) volume := (W.chart_integrable raw).1 hh43
  have hdx_nn : ∀ x, 0 ≤ raw.dxDensity h x := fun x => mul_nonneg hc3.le (hhNN x)
  have hdx_1 : Integrable (raw.dxDensity h) volume := hh1_vol.const_mul (c ^ 3)
  have hdx_43 : Integrable (fun x => raw.dxDensity h x ^ (4 / 3 : ℝ)) volume := by
    have heq : (fun x => raw.dxDensity h x ^ (4 / 3 : ℝ)) =
        fun x => (c ^ 3) ^ (4 / 3 : ℝ) * h x ^ (4 / 3 : ℝ) :=
      funext fun x => Real.mul_rpow hc3.le (hhNN x)
    rw [heq]
    exact hh43_vol.const_mul _
  have hCI : CoulombIntegrable (raw.dxDensity h) :=
    coulombIntegrable_of_L1_L43 hdx_nn hdx_1 hdx_43
  have hCI_h : CoulombIntegrable h := coulombIntegrable_of_L1_L43 hhNN hh1_vol hh43_vol
  have hHartreeInt : Integrable (hartreeKernel h h) (Measure.prod ν ν) := by
    rw [Units.space, Measure.prod_smul_left, Measure.prod_smul_right]
    exact (hCI_h.2.smul_measure ENNReal.ofReal_ne_top).smul_measure ENNReal.ofReal_ne_top
  -- a.e. finite potential via Tonelli on each ball B(0, n+1).
  have hAePot : ∀ᵐ x ∂ν, Integrable (fun y => h y * ‖x - y‖⁻¹) ν := by
    have hball_ae (n : ℕ) :
        ∀ᵐ x ∂(Measure.restrict ν (Metric.ball (0 : R3) ((n : ℝ) + 1))),
          Integrable (fun y => h y * ‖x - y‖⁻¹) ν := by
      let B := Metric.ball (0 : R3) ((n : ℝ) + 1)
      let μB : Measure R3 := Measure.restrict ν B
      have : SFinite μB := inferInstance
      let h₀ : R3 → ℝ := fun y => max (hh1.aestronglyMeasurable.mk h y) 0
      have hh0_meas : Measurable h₀ :=
        hh1.aestronglyMeasurable.stronglyMeasurable_mk.measurable.max measurable_const
      have hh_ae : h =ᵐ[ν] h₀ := hh1.aestronglyMeasurable.ae_eq_mk.mono fun y hy => by
        dsimp [h₀]; rw [← hy, max_eq_left (hhNN y)]
      have hK_meas : Measurable (fun p : R3 × R3 => ENNReal.ofReal (h₀ p.2 * ‖p.1 - p.2‖⁻¹)) :=
        ((hh0_meas.comp measurable_snd).mul
          (measurable_fst.sub measurable_snd).norm.inv).ennreal_ofReal
      have hton : (∫⁻ x, (∫⁻ y, ENNReal.ofReal (h₀ y * ‖x - y‖⁻¹) ∂ν) ∂μB) < ⊤ := by
        rw [lintegral_lintegral_swap hK_meas.aemeasurable]
        have hslice (y : R3) :
            (∫⁻ x in B, ENNReal.ofReal ‖x - y‖⁻¹ ∂ν) ≤
              ENNReal.ofReal (3 / 2 + ((n : ℝ) + 1) ^ 3) := by
          have hint_B : IntegrableOn (fun x : R3 => ‖x - y‖⁻¹) B ν := by
            have hv : IntegrableOn (fun x : R3 => ‖x - y‖⁻¹) B volume :=
              (integrableOn_ball_inv_norm_sub y 0 ((n : ℝ) + 1)).congr_fun
                (fun x _ => by rw [norm_sub_rev]) measurableSet_ball
            rw [IntegrableOn, Units.space, Measure.restrict_smul]
            exact hv.smul_measure ENNReal.ofReal_ne_top
          rw [← ofReal_integral_eq_lintegral_ofReal hint_B
            (ae_of_all _ fun _ => inv_nonneg.mpr (norm_nonneg _))]
          apply ENNReal.ofReal_le_ofReal
          have hsplit : (∫ x in B, ‖x - y‖⁻¹ ∂ν) =
              (∫ x in B ∩ Metric.ball y 1, ‖x - y‖⁻¹ ∂ν) +
              (∫ x in B \ Metric.ball y 1, ‖x - y‖⁻¹ ∂ν) := by
            have h1 := integral_add_compl (μ := Measure.restrict ν B) (s := Metric.ball y 1)
              measurableSet_ball hint_B
            rw [Measure.restrict_restrict measurableSet_ball,
              Measure.restrict_restrict measurableSet_ball.compl,
              inter_comm (Metric.ball y 1) B, ← sdiff_eq_compl_inter] at h1
            exact h1.symm
          rw [hsplit]
          have hnear : (∫ x in B ∩ Metric.ball y 1, ‖x - y‖⁻¹ ∂ν) ≤ 3 / 2 := by
            have hsub : B ∩ Metric.ball y 1 ⊆ Metric.ball y 1 := inter_subset_right
            have hint1 : IntegrableOn (fun x : R3 => ‖x - y‖⁻¹) (Metric.ball y 1) ν := by
              have h1 := integrableOn_ball_inv_norm_sub y y 1
              have h2 : IntegrableOn (fun x : R3 => ‖x - y‖⁻¹) (Metric.ball y 1) volume :=
                h1.congr_fun (fun x _ => by rw [norm_sub_rev]) measurableSet_ball
              rw [IntegrableOn, Units.space, Measure.restrict_smul]
              exact h2.smul_measure ENNReal.ofReal_ne_top
            calc (∫ x in B ∩ Metric.ball y 1, ‖x - y‖⁻¹ ∂ν)
                ≤ ∫ x in Metric.ball y 1, ‖x - y‖⁻¹ ∂ν :=
                  setIntegral_mono_set hint1 (ae_of_all _ fun _ => inv_nonneg.mpr (norm_nonneg _))
                    (.of_forall hsub)
              _ = c ^ 3 * ∫ x in Metric.ball y 1, ‖y - x‖⁻¹ := by
                  rw [Units.space, Measure.restrict_smul, integral_smul_measure,
                    ENNReal.toReal_ofReal hc3.le, smul_eq_mul]
                  congr 1
                  exact setIntegral_congr_fun measurableSet_ball fun x _ => by rw [norm_sub_rev]
              _ = 3 / 2 := by
                  rw [integral_ball_inv_norm_sub_eq y zero_le_one, c_cubed]
                  field_simp [Real.pi_ne_zero]; ring
          have hfar : (∫ x in B \ Metric.ball y 1, ‖x - y‖⁻¹ ∂ν) ≤ ((n : ℝ) + 1) ^ 3 := by
            have hB_meas : ν B = ENNReal.ofReal (((n : ℝ) + 1) ^ 3) := by
              rw [Units.space, smul_apply, smul_eq_mul,
                EuclideanSpace.volume_ball_fin_three, ← ENNReal.ofReal_pow (by positivity),
                ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hc3.le, c_cubed]
              congr 1
              field_simp [Real.pi_ne_zero]
            have hB_fin : ν B ≠ ⊤ := by rw [hB_meas]; exact ENNReal.ofReal_ne_top
            calc (∫ x in B \ Metric.ball y 1, ‖x - y‖⁻¹ ∂ν)
                ≤ ∫ _ in B \ Metric.ball y 1, (1 : ℝ) ∂ν := by
                  refine setIntegral_mono_on (hint_B.mono_set sdiff_subset)
                    (integrableOn_const (lt_of_le_of_lt (measure_mono sdiff_subset) hB_fin.lt_top).ne)
                    (measurableSet_ball.diff measurableSet_ball) fun x hx => ?_
                  have hge : 1 ≤ ‖x - y‖ := by
                    simpa [Metric.mem_ball, dist_eq_norm] using hx.2
                  exact inv_le_one_of_one_le₀ hge
              _ ≤ ∫ _ in B, (1 : ℝ) ∂ν :=
                  setIntegral_mono_set (integrableOn_const hB_fin)
                    (ae_of_all _ fun _ => zero_le_one) (.of_forall sdiff_subset)
              _ = ((n : ℝ) + 1) ^ 3 := by
                  rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, hB_meas,
                    ENNReal.toReal_ofReal (by positivity)]
          linarith
        have hstep : (∫⁻ y, ∫⁻ x, ENNReal.ofReal (h₀ y * ‖x - y‖⁻¹) ∂μB ∂ν) ≤
            ENNReal.ofReal (3 / 2 + ((n : ℝ) + 1) ^ 3) * ∫⁻ y, ENNReal.ofReal (h₀ y) ∂ν := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_mono fun y => ?_
          have heq : (fun x => ENNReal.ofReal (h₀ y * ‖x - y‖⁻¹)) =
              fun x => ENNReal.ofReal (h₀ y) * ENNReal.ofReal ‖x - y‖⁻¹ :=
            funext fun x => ENNReal.ofReal_mul (le_max_right _ _)
          rw [heq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_comm]
          exact mul_le_mul' (hslice y) le_rfl
        have hh0_fin : (∫⁻ y, ENNReal.ofReal (h₀ y) ∂ν) < ⊤ := by
          rw [← ofReal_integral_eq_lintegral_ofReal (hh1.congr hh_ae)
            (ae_of_all _ fun _ => le_max_right _ _)]
          exact ENNReal.ofReal_lt_top
        exact lt_of_le_of_lt hstep (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hh0_fin)
      have hae_fin := ae_lt_top (hK_meas.lintegral_prod_right') hton.ne
      filter_upwards [hae_fin] with x hx
      have hcongr : (fun y => h y * ‖x - y‖⁻¹) =ᵐ[ν] fun y => h₀ y * ‖x - y‖⁻¹ :=
        hh_ae.mono fun y hy => by dsimp only; rw [hy]
      refine (Integrable.congr ?_ hcongr.symm)
      refine ⟨(hh0_meas.mul (by fun_prop : Continuous fun y : R3 => ‖x - y‖).measurable.inv).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ =>
        mul_nonneg (le_max_right _ _) (inv_nonneg.mpr (norm_nonneg _)))]
      exact hx
    have hall : ∀ n : ℕ, ∀ᵐ x ∂ν, x ∈ Metric.ball (0 : R3) ((n : ℝ) + 1) →
        Integrable (fun y => h y * ‖x - y‖⁻¹) ν :=
      fun n => (ae_restrict_iff' measurableSet_ball).mp (hball_ae n)
    filter_upwards [ae_all_iff.mpr hall] with x hx
    obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
    exact hx n (by simpa [Metric.mem_ball, dist_zero_right] using lt_trans hn (by linarith))
  -- Product-kernel representation of raw.energy h.
  have hEn_prod : raw.energy h = (1 / 2) * ∫ p, hartreeKernel h h p ∂(Measure.prod ν ν) := by
    have hprod_vol : (∫ p, hartreeKernel h h p ∂(Measure.prod ν ν)) =
        c ^ 6 * ∫ p, h p.1 * h p.2 * ‖p.1 - p.2‖⁻¹ ∂(volume.prod volume) := by
      rw [Units.space, Measure.prod_smul_left, Measure.prod_smul_right, integral_smul_measure,
        integral_smul_measure, ENNReal.toReal_ofReal hc3.le, smul_eq_mul, smul_eq_mul]
      change c ^ 3 * (c ^ 3 * ∫ p, h p.1 * h p.2 * ‖p.1 - p.2‖⁻¹ ∂(volume.prod volume)) = _
      ring
    rw [hprod_vol]
    change (1 / 2) * ∫ x : R3, ∫ y : R3, (c ^ 3 * h x) * (c ^ 3 * h y) * ‖x - y‖⁻¹ =
      (1 / 2) * (c ^ 6 * ∫ p, h p.1 * h p.2 * ‖p.1 - p.2‖⁻¹ ∂(volume.prod volume))
    rw [integral_prod _ hCI_h.2]
    congr 1
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => by ring)
  -- Explicit L¹ ∩ L^{4/3} energy bound (0.5).
  let Ksq : R3 → ℝ := fun z => if ‖z‖ ≤ 1 then ‖z‖⁻¹ ^ 2 else 0
  have hKsq_vol : Integrable Ksq volume := by
    let g : ℝ → ℝ := fun r => if r ≤ 1 then r⁻¹ ^ 2 else 0
    change Integrable (fun z : R3 => g ‖z‖) volume
    rw [MeasureTheory.integrable_fun_norm_addHaar]
    have hdim : Module.finrank ℝ R3 - 1 = 2 := by simp
    rw [hdim]
    have hmaj : IntegrableOn (fun r : ℝ => if r ≤ 1 then (1 : ℝ) else 0) (Ioi 0) volume := by
      have heq : EqOn (fun r : ℝ => if r ≤ 1 then (1 : ℝ) else 0)
          ((Ioc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ))) (Ioi 0) := by
        intro r hr
        by_cases hle : r ≤ 1 <;> simp [hle, indicator, mem_Ioc, hr.out]
      refine IntegrableOn.congr_fun ?_ heq.symm measurableSet_Ioi
      exact ((integrable_indicator_iff measurableSet_Ioc).mpr
        (integrableOn_const (by simp))).integrableOn
    refine hmaj.congr_fun (fun r hr => ?_) measurableSet_Ioi
    have hr0 : r ≠ 0 := ne_of_gt hr
    dsimp [g]
    split_ifs with hle
    · simp; field_simp [hr0]
    · simp
  have hKsq_nu : Integrable Ksq ν := (W.chart_integrable raw).2 hKsq_vol
  have hKsq_val : (∫ z, Ksq z ∂ν) = 3 := by
    rw [Z.raw_polar hKsq_nu (0 : R3)]
    have hrew : EqOn (fun r => 3 * r ^ 2 * ∫ ω : Metric.sphere (0 : R3) 1,
        Ksq ((0 : R3) + r • (ω : R3)) ∂unitSphereMeasure)
        ((Ioc (0 : ℝ) 1).indicator (fun _ => (3 : ℝ))) (Ioi 0) := by
      intro r hr
      have hr0 : 0 < r := hr
      have hconst (ω : Metric.sphere (0 : R3) 1) :
          Ksq ((0 : R3) + r • (ω : R3)) = if r ≤ 1 then r⁻¹ ^ 2 else 0 := by
        dsimp [Ksq]
        rw [zero_add, norm_smul, Real.norm_of_nonneg hr0.le, norm_eq_of_mem_sphere ω, mul_one]
      simp_rw [hconst]
      rw [integral_const, probReal_univ, one_smul]
      by_cases hle : r ≤ 1
      · have hmem : r ∈ Ioc (0 : ℝ) 1 := ⟨hr0, hle⟩
        rw [ite_eq_left hle, indicator_of_mem hmem]
        field_simp [hr0.ne']
      · rw [ite_eq_right hle, indicator_of_notMem (show r ∉ Ioc (0 : ℝ) 1 from fun h => hle h.2), mul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi hrew, integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc,
      show Ioc (0 : ℝ) 1 ∩ Ioi (0 : ℝ) = Ioc (0 : ℝ) 1 by
        ext r; simp only [mem_inter_iff, mem_Ioc, mem_Ioi]; exact ⟨fun h => h.1, fun h => ⟨h, h.1⟩⟩,
      setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc]
    norm_num
  -- Build the four majorizing terms on ν × ν.
  let e : (R3 × R3) ≃ᵐ (R3 × R3) :=
    { toFun := fun p => (p.1, p.1 - p.2)
      invFun := fun p => (p.1, p.1 - p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp
      measurable_toFun := measurable_fst.prodMk (measurable_fst.sub measurable_snd)
      measurable_invFun := measurable_fst.prodMk (measurable_fst.sub measurable_snd) }
  have hmp_nu : MeasurePreserving e (Measure.prod ν ν) (Measure.prod ν ν) := by
    have hmp_vol : MeasurePreserving e (volume.prod volume) (volume.prod volume) := by
      refine ⟨e.measurable, ?_⟩
      symm
      refine Measure.prod_eq fun s t hs ht => ?_
      rw [e.map_apply, Measure.prod_apply (e.measurable (hs.prod ht))]
      have hslice : ∀ x : R3, volume (Prod.mk x ⁻¹' (e ⁻¹' (s ×ˢ t))) =
          s.indicator (fun _ => volume t) x := by
        intro x
        by_cases hx : x ∈ s
        · have hpre : Prod.mk x ⁻¹' (e ⁻¹' (s ×ˢ t)) = (fun y => x - y) ⁻¹' t := by
            ext y; simp [e, hx]
          rw [hpre, indicator_of_mem hx]
          exact (Measure.measurePreserving_sub_left volume x).measure_preimage ht.nullMeasurableSet
        · have hpre : Prod.mk x ⁻¹' (e ⁻¹' (s ×ˢ t)) = ∅ := by ext y; simp [e, hx]
          rw [hpre, measure_empty, indicator_of_notMem hx]
      simp_rw [hslice]
      rw [lintegral_indicator hs, setLIntegral_const, mul_comm]
    refine ⟨e.measurable, ?_⟩
    rw [Units.space, Measure.prod_smul_left, Measure.prod_smul_right,
      Measure.map_smul, Measure.map_smul, hmp_vol.map_eq]
    all_goals exact e.measurable.aemeasurable
  have hm1 : Integrable (fun p : R3 × R3 => h p.1 * h p.2) (Measure.prod ν ν) := hh1.mul_prod hh1
  have hm2 : Integrable (fun p : R3 × R3 => (1 / 2 : ℝ) * (h p.1 ^ (4 / 3 : ℝ) * h p.2 ^ (4 / 3 : ℝ)))
      (Measure.prod ν ν) := (hh43.mul_prod hh43).const_mul (1 / 2)
  have hm3 : Integrable (fun p : R3 × R3 => (1 / 4 : ℝ) * (h p.1 ^ (4 / 3 : ℝ) * Ksq (p.1 - p.2)))
      (Measure.prod ν ν) :=
    (hmp_nu.integrable_comp_emb e.measurableEmbedding).mpr ((hh43.mul_prod hKsq_nu).const_mul (1 / 4))
  have hm4 : Integrable (fun p : R3 × R3 => (1 / 4 : ℝ) * (h p.2 ^ (4 / 3 : ℝ) * Ksq (p.1 - p.2)))
      (Measure.prod ν ν) := by
    refine hm3.swap.congr (ae_of_all _ fun p => ?_)
    dsimp only [Function.comp_def, Prod.swap, Ksq]
    simp only [norm_sub_rev p.2 p.1]
  have hm12 : Integrable (fun p : R3 × R3 =>
      h p.1 * h p.2 + (1 / 2 : ℝ) * (h p.1 ^ (4 / 3 : ℝ) * h p.2 ^ (4 / 3 : ℝ))) (Measure.prod ν ν) :=
    hm1.add hm2
  have hm123 : Integrable (fun p : R3 × R3 =>
      h p.1 * h p.2 + (1 / 2 : ℝ) * (h p.1 ^ (4 / 3 : ℝ) * h p.2 ^ (4 / 3 : ℝ)) +
        (1 / 4 : ℝ) * (h p.1 ^ (4 / 3 : ℝ) * Ksq (p.1 - p.2))) (Measure.prod ν ν) :=
    hm12.add hm3
  have hmaj_int : Integrable (fun p : R3 × R3 =>
      h p.1 * h p.2 + (1 / 2 : ℝ) * (h p.1 ^ (4 / 3 : ℝ) * h p.2 ^ (4 / 3 : ℝ)) +
        (1 / 4 : ℝ) * (h p.1 ^ (4 / 3 : ℝ) * Ksq (p.1 - p.2)) +
        (1 / 4 : ℝ) * (h p.2 ^ (4 / 3 : ℝ) * Ksq (p.1 - p.2))) (Measure.prod ν ν) :=
    hm123.add hm4
  have hpt (p : R3 × R3) :
      hartreeKernel h h p ≤
        h p.1 * h p.2 + (1 / 2 : ℝ) * (h p.1 ^ (4 / 3 : ℝ) * h p.2 ^ (4 / 3 : ℝ)) +
        (1 / 4 : ℝ) * (h p.1 ^ (4 / 3 : ℝ) * Ksq (p.1 - p.2)) +
        (1 / 4 : ℝ) * (h p.2 ^ (4 / 3 : ℝ) * Ksq (p.1 - p.2)) := by
    have ha := hhNN p.1
    have hb := hhNN p.2
    have hk : 0 ≤ ‖p.1 - p.2‖⁻¹ := inv_nonneg.mpr (norm_nonneg _)
    have hn1 : 0 ≤ h p.1 * h p.2 := mul_nonneg ha hb
    have hn2 : 0 ≤ h p.1 ^ (4 / 3 : ℝ) := Real.rpow_nonneg ha _
    have hn3 : 0 ≤ h p.2 ^ (4 / 3 : ℝ) := Real.rpow_nonneg hb _
    dsimp [hartreeKernel, coulombKernel, Ksq]
    split_ifs with hle
    · let u : ℝ := h p.1 ^ (2 / 3 : ℝ) * h p.2 ^ (2 / 3 : ℝ)
      let v : ℝ := h p.1 ^ (1 / 3 : ℝ) * (‖p.1 - p.2‖⁻¹) ^ (1 / 2 : ℝ)
      let w : ℝ := h p.2 ^ (1 / 3 : ℝ) * (‖p.1 - p.2‖⁻¹) ^ (1 / 2 : ℝ)
      have hu2 : u ^ 2 = h p.1 ^ (4 / 3 : ℝ) * h p.2 ^ (4 / 3 : ℝ) := by
        dsimp [u]
        rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
          ← Real.rpow_mul ha, ← Real.rpow_mul hb]; norm_num
      have hv4 : v ^ 4 = h p.1 ^ (4 / 3 : ℝ) * ‖p.1 - p.2‖⁻¹ ^ 2 := by
        dsimp [v]
        rw [mul_pow, ← Real.rpow_natCast (h p.1 ^ _), ← Real.rpow_natCast (‖p.1 - p.2‖⁻¹ ^ _),
          ← Real.rpow_mul ha, ← Real.rpow_mul hk]; norm_num
      have hw4 : w ^ 4 = h p.2 ^ (4 / 3 : ℝ) * ‖p.1 - p.2‖⁻¹ ^ 2 := by
        dsimp [w]
        rw [mul_pow, ← Real.rpow_natCast (h p.2 ^ _), ← Real.rpow_natCast (‖p.1 - p.2‖⁻¹ ^ _),
          ← Real.rpow_mul hb, ← Real.rpow_mul hk]; norm_num
      have hprod : u * v * w = h p.1 * h p.2 * ‖p.1 - p.2‖⁻¹ := by
        have ha1 : h p.1 ^ (2 / 3 : ℝ) * h p.1 ^ (1 / 3 : ℝ) = h p.1 := by
          rw [← Real.rpow_add_of_nonneg ha (by positivity) (by positivity)]; norm_num
        have hb1 : h p.2 ^ (2 / 3 : ℝ) * h p.2 ^ (1 / 3 : ℝ) = h p.2 := by
          rw [← Real.rpow_add_of_nonneg hb (by positivity) (by positivity)]; norm_num
        have hk1 : (‖p.1 - p.2‖⁻¹) ^ (1 / 2 : ℝ) * (‖p.1 - p.2‖⁻¹) ^ (1 / 2 : ℝ) = ‖p.1 - p.2‖⁻¹ := by
          rw [← Real.rpow_add_of_nonneg hk (by positivity) (by positivity)]; norm_num
        calc u * v * w = (h p.1 ^ (2 / 3 : ℝ) * h p.1 ^ (1 / 3 : ℝ)) *
              (h p.2 ^ (2 / 3 : ℝ) * h p.2 ^ (1 / 3 : ℝ)) *
              ((‖p.1 - p.2‖⁻¹) ^ (1 / 2 : ℝ) * (‖p.1 - p.2‖⁻¹) ^ (1 / 2 : ℝ)) := by
              dsimp [u, v, w]; ring
          _ = h p.1 * h p.2 * ‖p.1 - p.2‖⁻¹ := by rw [ha1, hb1, hk1]
      have hyoung : u * v * w ≤ (1 / 2 : ℝ) * u ^ 2 + (1 / 4 : ℝ) * v ^ 4 + (1 / 4 : ℝ) * w ^ 4 := by
        nlinarith [sq_nonneg (u - v * w), sq_nonneg (v ^ 2 - w ^ 2)]
      rw [hprod, hu2, hv4, hw4] at hyoung
      linarith
    · have hinv_le : ‖p.1 - p.2‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (lt_of_not_ge hle).le
      have hle1 : h p.1 * h p.2 * ‖p.1 - p.2‖⁻¹ ≤ h p.1 * h p.2 :=
        mul_le_of_le_one_right hn1 hinv_le
      linarith [mul_nonneg hn2 hn3]
  have hI1 : (∫ p, h p.1 * h p.2 ∂(Measure.prod ν ν)) = raw.mass h ^ 2 := by
    rw [integral_prod_mul]; unfold Units.mass; ring
  have hI2 : (∫ p, (1 / 2 : ℝ) * (h p.1 ^ (4 / 3 : ℝ) * h p.2 ^ (4 / 3 : ℝ)) ∂(Measure.prod ν ν)) =
      (1 / 2 : ℝ) * raw.power h ^ 2 := by
    rw [integral_const_mul, integral_prod_mul (f := fun x => h x ^ (4 / 3 : ℝ))
      (g := fun x => h x ^ (4 / 3 : ℝ))]
    unfold Units.power; ring
  have hI3 : (∫ p, (1 / 4 : ℝ) * (h p.1 ^ (4 / 3 : ℝ) * Ksq (p.1 - p.2)) ∂(Measure.prod ν ν)) =
      (3 / 4 : ℝ) * raw.power h := by
    have hcomp := hmp_nu.integral_comp' (fun p : R3 × R3 => (1 / 4 : ℝ) * (h p.1 ^ (4 / 3 : ℝ) * Ksq p.2))
    dsimp [e] at hcomp
    rw [hcomp, integral_const_mul,
      integral_prod_mul (f := fun x => h x ^ (4 / 3 : ℝ)) (g := Ksq), hKsq_val]
    unfold Units.power; ring
  have hI4 : (∫ p, (1 / 4 : ℝ) * (h p.2 ^ (4 / 3 : ℝ) * Ksq (p.1 - p.2)) ∂(Measure.prod ν ν)) =
      (3 / 4 : ℝ) * raw.power h := by
    rw [← hI3, integral_prod_symm _ hm4, integral_prod _ hm3]
    refine integral_congr_ae (ae_of_all _ fun x => integral_congr_ae (ae_of_all _ fun y => ?_))
    dsimp [Ksq]; simp only [norm_sub_rev]
  have hbound : raw.energy h ≤ raw.mass h ^ 2 / 2 + raw.power h ^ 2 / 4 + 3 * raw.power h / 4 := by
    rw [hEn_prod]
    have hmono := integral_mono hHartreeInt hmaj_int hpt
    rw [integral_add hm123 hm4, integral_add hm12 hm3, integral_add hm1 hm2,
      hI1, hI2, hI3, hI4] at hmono
    linarith
  exact ⟨hCI, hAePot, hHartreeInt, hEn_prod, hbound⟩

/-- Target hand-off `l0b`: Lemma 0b (`T2L0bStatement`, with referee fix F1). -/
theorem l0b : T2L0bStatement :=
  ⟨fun hf hM hcap => raw_pot_signed_modulus hf hM hcap,
   fun hf hg hfB hgB hMp hfgB => raw_two_charge_continuity hf hg hfB hgB hMp hfgB,
   fun hhNN hh1 hh43 => raw_L1_L43_energy_bound hhNN hh1 hh43⟩

end

end LiebOxford.Blueprint.T2.A
