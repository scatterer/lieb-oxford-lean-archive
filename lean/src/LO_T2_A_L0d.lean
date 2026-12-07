import LO_T2_A_L0a
import LO_T2_A_L0b
import LO_T2_A_L0dGauss
import LO_C0_X_Ball
import LO1486_S_Mollifier
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Lemma 0d (`T2L0dStatement`)

Independent Gaussian jitter of a compactly supported capped raw state:
- R1 wiring theorem `l0d_of (h0a : T2L0aStatement) (h0b : T2L0bStatement) : T2L0dStatement`;
- Unconditional instantiation `l0d : T2L0dStatement`.
-/

open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology
open LiebOxford.BlueprintVerify.ObstacleLift
open LiebOxford.Blueprint.OneSided
open LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)

namespace LiebOxford.Blueprint.T2.A

noncomputable section

local notation "ν" => Units.raw.space
local notation "πVol" => fun N => Measure.pi (fun _ : Fin N => (volume : Measure R3))

/-! ### 1. Basic Product-Measure and Scaling Helpers -/

private theorem vol_eq_smul_raw :
    (volume : Measure R3) = ENNReal.ofReal ((c ^ 3)⁻¹) • ν := by
  change (volume : Measure R3) = ENNReal.ofReal ((c ^ 3)⁻¹) • (ENNReal.ofReal (c ^ 3) • volume)
  rw [smul_smul, ← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg c_pos.le 3)),
    inv_mul_cancel₀ (pow_ne_zero 3 c_pos.ne'), ENNReal.ofReal_one, one_smul]

private theorem measurePreserving_piVol_add_left {N : ℕ} (X : Config N) :
    MeasurePreserving (fun Z : Config N => fun i => X i + Z i) (πVol N) (πVol N) := by
  have hm : Measurable (fun Z : Config N => fun i => X i + Z i) :=
    Measurable.of_eval fun i => by fun_prop
  refine ⟨hm, ?_⟩
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hpre : (fun Z : Config N => fun i => X i + Z i) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i => (fun z => X i + z) ⁻¹' s i) := by
    ext Z; simp
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact (measurePreserving_add_left (volume : Measure R3) (X i)).measure_preimage
    (hs i).nullMeasurableSet

private theorem piVol_diag_zero {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    πVol N {Y : Config N | Y i = Y j} = 0 := by
  cases N with
  | zero => exact Fin.elim0 i
  | succ n =>
    obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hij.symm
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => R3) i
    have hmp := MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin (n + 1) => (volume : Measure R3)) i
    let S : Set (R3 × Config n) := {p | p.1 = p.2 j'}
    have hS : MeasurableSet S := by
      have hc : Continuous (fun p : Config n => p j') := continuous_apply j'
      simpa [S] using (isClosed_eq continuous_fst (hc.comp continuous_snd)).measurableSet
    have hpre : {Y : Config (n + 1) | Y i = Y (i.succAbove j')} = e ⁻¹' S := by
      ext Y; rfl
    rw [hpre, hmp.measure_preimage hS.nullMeasurableSet, Measure.prod_apply_symm hS]
    have hzero (z : Config n) : (volume : Measure R3) ((fun x : R3 => (x, z)) ⁻¹' S) = 0 := by
      have hset : ((fun x : R3 => (x, z)) ⁻¹' S) = ({z j'} : Set R3) := by
        ext x; simp [S]
      rw [hset, measure_singleton]
    simp_rw [hzero, lintegral_zero]

private theorem jitterGaussian_le_const {ε : ℝ} (hε : 0 < ε) (z : R3) :
    jitterGaussian ε z ≤ (2 * Real.pi * ε ^ 2) ^ (-(3 / 2 : ℝ)) := by
  rw [jitterGaussian, ite_eq_left hε]
  exact mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg ‖z‖]) (by positivity)))

private theorem jitterGaussian_rescale {ε : ℝ} (hε : 0 < ε) (w : R3) :
    ε ^ 3 * jitterGaussian ε (ε • w) = jitterGaussian 1 w := by
  rw [jitterGaussian, ite_eq_left hε, jitterGaussian, ite_eq_left zero_lt_one]
  have hnorm : -‖ε • w‖ ^ 2 / (2 * ε ^ 2) = -‖w‖ ^ 2 / (2 * 1 ^ 2) := by
    rw [norm_smul, Real.norm_of_nonneg hε.le, mul_pow]
    field_simp [hε.ne']
  have hcoeff : ε ^ 3 * (2 * Real.pi * ε ^ 2) ^ (-(3 / 2 : ℝ)) =
      (2 * Real.pi * 1 ^ 2) ^ (-(3 / 2 : ℝ)) := by
    rw [one_pow, mul_one, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast ε 2, ← Real.rpow_mul hε.le,
      show ((2 : ℕ) : ℝ) * -(3 / 2 : ℝ) = -3 by norm_num, Real.rpow_neg hε.le,
      ← mul_assoc, mul_comm (ε ^ 3), mul_assoc]
    norm_cast
    rw [mul_inv_cancel₀ (pow_ne_zero 3 hε.ne'), mul_one]
  rw [hnorm, ← mul_assoc, hcoeff]

private theorem integral_smul_R3 {ε : ℝ} (hε : 0 < ε) (f : R3 → ℝ) :
    (∫ z : R3, f z) = ε ^ 3 * ∫ w : R3, f (ε • w) := by
  let e : R3 ≃ᵐ R3 :=
    { toFun := fun w => ε • w
      invFun := fun z => ε⁻¹ • z
      left_inv := fun w => by dsimp only; rw [smul_smul, inv_mul_cancel₀ hε.ne', one_smul]
      right_inv := fun z => by dsimp only; rw [smul_smul, mul_inv_cancel₀ hε.ne', one_smul]
      measurable_toFun := by change Measurable (fun w : R3 => ε • w); fun_prop
      measurable_invFun := by change Measurable (fun z : R3 => ε⁻¹ • z); fun_prop }
  have hmp : MeasurePreserving e (ENNReal.ofReal (ε ^ 3) • (volume : Measure R3)) volume := by
    refine ⟨e.measurable, ?_⟩
    rw [Measure.map_smul]
    · change ENNReal.ofReal (ε ^ 3) • Measure.map (fun w : R3 => ε • w) volume = volume
      rw [Measure.map_addHaar_smul volume hε.ne', finrank_euclideanSpace_fin,
        abs_of_pos (inv_pos.mpr (pow_pos hε 3)), smul_smul,
        ← ENNReal.ofReal_mul (pow_nonneg hε.le 3), mul_inv_cancel₀ (pow_ne_zero 3 hε.ne'),
        ENNReal.ofReal_one, one_smul]
    · exact e.measurable.aemeasurable
  have hcomp := (hmp.integral_comp e.measurableEmbedding f).symm
  rw [integral_smul_measure, ENNReal.toReal_ofReal (pow_nonneg hε.le 3), smul_eq_mul] at hcomp
  exact hcomp

private theorem jitterDensity_eq_unit {h' : R3 → ℝ} {ε : ℝ} (hε : 0 < ε) (y : R3) :
    jitterDensity h' ε y = ∫ w : R3, h' (y - ε • w) * jitterGaussian 1 w := by
  unfold jitterDensity
  have hsub : (∫ x : R3, h' x * jitterGaussian ε (y - x)) =
      ∫ z : R3, h' (y - z) * jitterGaussian ε z := by
    have h := MeasureTheory.integral_sub_left_eq_self
      (fun z : R3 => h' (y - z) * jitterGaussian ε z) (volume : Measure R3) y
    simpa only [sub_sub_cancel] using h
  rw [hsub, integral_smul_R3 hε, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  dsimp only
  rw [← jitterGaussian_rescale hε w]
  ring

/-! ### 2. Support Extraction and Joint Density / SmoothLaw -/

private theorem measure_finset_sum_apply_0d {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

private theorem support_of_configBall {N : ℕ} {P' : Measure (Config N)} {h' : R3 → ℝ} {R : ℝ}
    (h0a : T2L0aStatement) (hS' : RawState P' h') (hsupp : P' (configBall N R)ᶜ = 0) :
    ∀ᵐ x ∂(volume : Measure R3), x ∉ Metric.closedBall (0 : R3) R → h' x = 0 := by
  obtain ⟨hh'_int, _, hh'_nn, hmarg, _⟩ := h0a.1 hS'
  let E : Set R3 := (Metric.closedBall (0 : R3) R)ᶜ
  have hE : MeasurableSet E := Metric.isClosed_closedBall.measurableSet.compl
  have hmargE := congrArg (fun μ : Measure R3 => μ E) hmarg
  rw [measure_finset_sum_apply_0d, withDensity_apply _ hE] at hmargE
  have hzero : (∑ i : Fin N, Measure.map (fun X : Config N => X i) P' E) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Measure.map_apply (measurable_pi_apply i) hE]
    refine measure_mono_null
      (show (fun X : Config N => X i) ⁻¹' E ⊆ (configBall N R)ᶜ from
        fun X hX hball => hX (hball i)) hsupp
  rw [hzero] at hmargE
  have hlin0 : (∫⁻ x in E, ENNReal.ofReal (h' x) ∂ν) = 0 := hmargE.symm
  have hae_nu : ∀ᵐ x ∂(Measure.restrict ν E), ENNReal.ofReal (h' x) = 0 :=
    (lintegral_eq_zero_iff' hh'_int.aemeasurable.ennreal_ofReal.restrict).mp hlin0
  have hae_nu' : ∀ᵐ x ∂ν, x ∉ Metric.closedBall (0 : R3) R → h' x = 0 := by
    rw [ae_restrict_iff' hE] at hae_nu
    exact hae_nu.mono fun x hx hxE => le_antisymm (ENNReal.ofReal_eq_zero.mp (hx hxE)) (hh'_nn x)
  rw [ae_iff] at hae_nu' ⊢
  rw [vol_eq_smul_raw, smul_apply, smul_eq_mul, hae_nu', mul_zero]

private theorem jitterJoint_smooth_and_law {N : ℕ} {P' : Measure (Config N)} {R ε : ℝ}
    [IsProbabilityMeasure P'] (hsupp : P' (configBall N R)ᶜ = 0) (hε : 0 < ε) :
    let Pε := jitterLaw P' ε
    let pε := jitterJointDensity P' ε
    (∀ Y : Config N, Integrable (fun X => ∏ i : Fin N, jitterGaussian ε (Y i - X i)) P') ∧
    ContDiff ℝ ⊤ pε ∧ (∀ Y, 0 ≤ pε Y) ∧ Integrable pε (πVol N) ∧
    Pε = (πVol N).withDensity (fun Y => ENNReal.ofReal (pε Y)) ∧
    SmoothLaw Pε := by
  dsimp only
  let Pε := jitterLaw P' ε
  let pε := jitterJointDensity P' ε
  let a : ℝ := (2 * Real.pi * ε ^ 2) ^ (-(3 / 2 : ℝ))
  have ha_nn : 0 ≤ a := by dsimp [a]; positivity
  have hint (Y : Config N) : Integrable (fun X => ∏ i : Fin N, jitterGaussian ε (Y i - X i)) P' := by
    refine (integrable_const (a ^ N)).mono' ?_ (ae_of_all _ fun X => ?_)
    · exact (by have := (jitterGaussian_contDiff ε).continuous; fun_prop :
        Continuous fun X : Config N => ∏ i : Fin N, jitterGaussian ε (Y i - X i)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => jitterGaussian_nonneg ε _)]
      calc (∏ i : Fin N, jitterGaussian ε (Y i - X i))
          ≤ ∏ _i : Fin N, a :=
            prod_le_prod_of_nonneg Finset.univ (fun i _ => jitterGaussian_nonneg ε _)
              (fun i _ => jitterGaussian_le_const hε _)
        _ = a ^ N := by simp
  have hp_nn (Y : Config N) : 0 ≤ pε Y :=
    integral_nonneg fun X => Finset.prod_nonneg fun i _ => jitterGaussian_nonneg ε _
  have hp_cd : ContDiff ℝ ⊤ pε := by
    let w : Config N → ℝ := fun X => a ^ N * Real.exp (-(∑ i : Fin N, ‖X i‖ ^ 2) / (2 * ε ^ 2))
    let L : Config N → (Config N →L[ℝ] ℝ) := fun X =>
      (ε ^ 2)⁻¹ • ∑ i : Fin N, (innerSL ℝ (X i)).comp (ContinuousLinearMap.proj (R := ℝ) i)
    have hw_cont : Continuous w := by dsimp [w]; fun_prop
    have hw_int : Integrable w P' := by
      refine (integrable_const (a ^ N)).mono' hw_cont.aestronglyMeasurable (ae_of_all _ fun X => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg ha_nn N) (Real.exp_pos _).le)]
      refine mul_le_of_le_one_right (pow_nonneg ha_nn N) (Real.exp_le_one_iff.mpr ?_)
      exact div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (Finset.sum_nonneg fun i _ => sq_nonneg _)) (by positivity)
    have hL_meas (V : Config N) : AEStronglyMeasurable (fun X => L X V) P' := by
      have heq : (fun X => L X V) = fun X => (ε ^ 2)⁻¹ * ∑ i : Fin N, inner ℝ (X i) (V i) := by
        funext X
        simp [L, smul_apply, sum_apply]
      rw [heq]
      exact (by fun_prop :
        Continuous fun X : Config N => (ε ^ 2)⁻¹ * ∑ i : Fin N, inner ℝ (X i) (V i)).aestronglyMeasurable
    have hL_bd : ∀ᵐ X ∂P', ‖L X‖ ≤ (N : ℝ) * max R 0 / ε ^ 2 := by
      have hm : ∀ᵐ X ∂P', X ∈ configBall N R := by rw [ae_iff]; exact hsupp
      filter_upwards [hm] with X hX
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun V => ?_
      have hval : L X V = (ε ^ 2)⁻¹ * ∑ i : Fin N, inner ℝ (X i) (V i) := by
        simp [L, smul_apply, sum_apply]
      rw [hval, Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg ε))]
      have hsum : |∑ i : Fin N, inner ℝ (X i) (V i)| ≤ (N : ℝ) * max R 0 * ‖V‖ := by
        calc |∑ i : Fin N, inner ℝ (X i) (V i)|
            ≤ ∑ i : Fin N, |inner ℝ (X i) (V i)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin N, (max R 0 * ‖V‖) := Finset.sum_le_sum fun i _ => by
              have hXi : ‖X i‖ ≤ max R 0 := by
                have h1 : ‖X i‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hX i
                exact h1.trans (le_max_left R 0)
              have hVi : ‖V i‖ ≤ ‖V‖ := norm_le_pi_norm V i
              exact (abs_real_inner_le_norm (X i) (V i)).trans
                (mul_le_mul hXi hVi (norm_nonneg _) (le_max_right R 0))
          _ = (N : ℝ) * max R 0 * ‖V‖ := by simp [mul_assoc]
      calc (ε ^ 2)⁻¹ * |∑ i : Fin N, inner ℝ (X i) (V i)|
          ≤ (ε ^ 2)⁻¹ * ((N : ℝ) * max R 0 * ‖V‖) :=
            mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (sq_nonneg ε))
        _ = (N : ℝ) * max R 0 / ε ^ 2 * ‖V‖ := by ring
    have hlap := contDiff_top_laplace_integral (by positivity) hw_int hL_meas hL_bd
    have hpre_cd : ContDiff ℝ ⊤ (fun Y : Config N => Real.exp (-(∑ i : Fin N, ‖Y i‖ ^ 2) / (2 * ε ^ 2))) :=
      (((ContDiff.sum fun i _ => ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => R3) i).contDiff.norm_sq ℝ)).neg).div_const _).exp
    have hp_eq : pε = fun Y => Real.exp (-(∑ i : Fin N, ‖Y i‖ ^ 2) / (2 * ε ^ 2)) *
        ∫ X, w X * Real.exp (L X Y) ∂P' := by
      funext Y
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun X => ?_)
      have hprod : (∏ i : Fin N, jitterGaussian ε (Y i - X i)) =
          a ^ N * Real.exp (∑ i : Fin N, -‖Y i - X i‖ ^ 2 / (2 * ε ^ 2)) := by
        simp_rw [jitterGaussian, ite_eq_left hε]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.exp_sum]
      have hexp : (∑ i : Fin N, -‖Y i - X i‖ ^ 2 / (2 * ε ^ 2)) =
          -(∑ i : Fin N, ‖Y i‖ ^ 2) / (2 * ε ^ 2) +
            (-(∑ i : Fin N, ‖X i‖ ^ 2) / (2 * ε ^ 2) + L X Y) := by
        have hval : L X Y = (ε ^ 2)⁻¹ * ∑ i : Fin N, inner ℝ (X i) (Y i) := by
          simp [L, smul_apply, sum_apply]
        rw [hval]
        have hterm (i : Fin N) : -‖Y i - X i‖ ^ 2 / (2 * ε ^ 2) =
            (-‖Y i‖ ^ 2 / (2 * ε ^ 2) + -‖X i‖ ^ 2 / (2 * ε ^ 2)) +
              (ε ^ 2)⁻¹ * inner ℝ (X i) (Y i) := by
          rw [norm_sub_sq_real, real_inner_comm (Y i) (X i)]
          field_simp [hε.ne']; ring
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_neg_distrib, ← Finset.mul_sum]
        ring
      dsimp only
      rw [hprod, hexp, Real.exp_add, Real.exp_add]
      dsimp [w]; ring
    rw [hp_eq]
    exact hpre_cd.mul hlap
  have : IsProbabilityMeasure (jitterNoise N ε) := jitterNoise_prob N hε
  have hadd_m : Measurable (fun p : Config N × Config N => fun i => p.1 i + p.2 i) :=
    Measurable.of_eval fun i => by fun_prop
  have hwd : Pε = (πVol N).withDensity (fun Y => ENNReal.ofReal (pε Y)) := by
    ext E hE
    dsimp only [Pε]
    rw [jitterLaw, Measure.map_apply hadd_m hE, Measure.prod_apply (hadd_m hE),
      withDensity_apply _ hE]
    have hinner (X : Config N) :
        jitterNoise N ε (Prod.mk X ⁻¹' ((fun p : Config N × Config N => fun i => p.1 i + p.2 i) ⁻¹' E)) =
          ∫⁻ Y in E, ENNReal.ofReal (∏ i : Fin N, jitterGaussian ε (Y i - X i)) ∂(πVol N) := by
      let eX : Config N ≃ᵐ Config N :=
        { toFun := fun Z i => X i + Z i
          invFun := fun Y i => Y i - X i
          left_inv := fun Z => funext fun i => add_sub_cancel_left (X i) (Z i)
          right_inv := fun Y => funext fun i => add_sub_cancel (X i) (Y i)
          measurable_toFun := by
            change Measurable (fun Z : Config N => fun i => X i + Z i)
            exact Measurable.of_eval fun i => by fun_prop
          measurable_invFun := by
            change Measurable (fun Y : Config N => fun i => Y i - X i)
            exact Measurable.of_eval fun i => by fun_prop }
      have hset : Prod.mk X ⁻¹' ((fun p : Config N × Config N => fun i => p.1 i + p.2 i) ⁻¹' E) =
          eX ⁻¹' E := rfl
      rw [hset, jitterNoise_eq_withDensity N hε, withDensity_apply _ (eX.measurable hE)]
      have hmp := measurePreserving_piVol_add_left X
      have hcomp := hmp.setLIntegral_comp_preimage_emb eX.measurableEmbedding
        (fun Y => ENNReal.ofReal (∏ i : Fin N, jitterGaussian ε (Y i - X i))) E
      rw [← hcomp]
      refine setLIntegral_congr_fun (eX.measurable hE) fun Z _ => ?_
      apply congrArg ENNReal.ofReal
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [add_sub_cancel_left]
    simp_rw [hinner]
    have hprod_m : Measurable (fun q : Config N × Config N =>
        ENNReal.ofReal (∏ i : Fin N, jitterGaussian ε (q.2 i - q.1 i))) :=
      (Finset.measurable_prod _ fun i _ =>
        (jitterGaussian_contDiff ε).continuous.measurable.comp
          (((measurable_pi_apply i).comp measurable_snd).sub
            ((measurable_pi_apply i).comp measurable_fst))).ennreal_ofReal
    rw [← lintegral_prod _ hprod_m.aemeasurable, lintegral_prod_symm _ hprod_m.aemeasurable]
    refine setLIntegral_congr_fun hE fun Y _ => ?_
    exact (ofReal_integral_eq_lintegral_ofReal (hint Y)
      (ae_of_all _ fun X => Finset.prod_nonneg fun i _ => jitterGaussian_nonneg ε _)).symm
  have hp_int : Integrable pε (πVol N) := by
    refine ⟨hp_cd.continuous.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    simp_rw [Real.eNorm_eq_ofReal (hp_nn _)]
    have h1 : (∫⁻ Y, ENNReal.ofReal (pε Y) ∂(πVol N)) = Pε univ := by
      rw [hwd, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rw [h1]
    dsimp only [Pε]
    rw [jitterLaw, Measure.map_apply hadd_m MeasurableSet.univ, preimage_univ, measure_univ]
    exact ENNReal.one_lt_top
  exact ⟨hint, hp_cd, hp_nn, hp_int, hwd, ⟨pε, hp_cd, hp_nn, hp_int, hwd⟩⟩

/-! ### 3. Jittered Density Regularity, Decay, Positivity, and Cap -/

private theorem jitterDensity_regularity {N : ℕ} {h' : R3 → ℝ} {R M ε : ℝ}
    (hN : 0 < N) (hR : 0 ≤ R) (hM : 0 < M) (hεpos : 0 < ε)
    (hh'_nn : ∀ x, 0 ≤ h' x) (hh'_cap : ∀ x, h' x ≤ M)
    (hh'_vol : Integrable h' volume) (hmass_vol : (∫ x : R3, h' x) = (N : ℝ) / c ^ 3)
    (hsupp : ∀ᵐ x ∂(volume : Measure R3), x ∉ Metric.closedBall (0 : R3) R → h' x = 0) :
    let hε := jitterDensity h' ε
    (∀ y : R3, Integrable (fun x => h' x * jitterGaussian ε (y - x)) volume) ∧
    (∀ y : R3, hε y ≤ M) ∧
    PositiveSchwartz hε ∧
    PositiveDensity hε M (jitterDecay N R ε) := by
  dsimp only
  let hε := jitterDensity h' ε
  let a : ℝ := (2 * Real.pi * ε ^ 2) ^ (-(3 / 2 : ℝ))
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have hint (y : R3) : Integrable (fun x => h' x * jitterGaussian ε (y - x)) volume := by
    refine (hh'_vol.const_mul a).mono' ?_ (ae_of_all _ fun x => ?_)
    · exact hh'_vol.aestronglyMeasurable.mul
        ((jitterGaussian_contDiff ε).continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (hh'_nn x) (jitterGaussian_nonneg ε _)), mul_comm a]
      exact mul_le_mul_of_nonneg_left (jitterGaussian_le_const hεpos _) (hh'_nn x)
  have hleM (y : R3) : hε y ≤ M := by
    have hg_shift : Integrable (fun x => jitterGaussian ε (y - x)) volume := by
      have h := (jitterGaussian_integrable ε).comp_sub_left y
      exact h
    have h1 : hε y ≤ ∫ x, M * jitterGaussian ε (y - x) :=
      integral_mono (hint y) (hg_shift.const_mul M) fun x =>
        mul_le_mul_of_nonneg_right (hh'_cap x) (jitterGaussian_nonneg ε _)
    refine h1.trans_eq ?_
    rw [integral_const_mul, MeasureTheory.integral_sub_left_eq_self (jitterGaussian ε) volume y,
      jitterGaussian_integral hεpos, mul_one]
  have hpos (y : R3) : 0 < hε y := by
    by_contra hle
    push Not at hle
    have h0 : (∫ x, h' x * jitterGaussian ε (y - x)) = 0 :=
      le_antisymm hle (integral_nonneg fun x => mul_nonneg (hh'_nn x) (jitterGaussian_nonneg ε _))
    have hae0 := (integral_eq_zero_iff_of_nonneg
      (fun x => mul_nonneg (hh'_nn x) (jitterGaussian_nonneg ε _)) (hint y)).mp h0
    have hh0 : ∀ᵐ x ∂(volume : Measure R3), h' x = 0 :=
      hae0.mono fun x hx => (mul_eq_zero.mp hx).resolve_right (jitterGaussian_pos hεpos _).ne'
    have hint0 : (∫ x : R3, h' x) = 0 := by
      rw [integral_congr_ae hh0, integral_zero]
    rw [hmass_vol] at hint0
    have hpos_m : (0 : ℝ) < (N : ℝ) / c ^ 3 := div_pos (Nat.cast_pos.mpr hN) (pow_pos c_pos 3)
    linarith
  have hbd_g (j : ℕ) : ∃ B : ℝ, ∀ z : R3, ‖iteratedFDeriv ℝ j (jitterGaussian ε) z‖ ≤ B := by
    refine ⟨a * (ε ^ j)⁻¹ * (j.factorial : ℝ) * jitterMomentBound j, fun z => ?_⟩
    refine (iteratedFDeriv_jitterGaussian_le hεpos j z).trans ?_
    have hmb : 0 ≤ jitterMomentBound j := (rpow_exp_le_jitterMomentBound j le_rfl).trans' (by positivity)
    exact mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg ‖z‖]) (by positivity)))
  have hcd : ContDiff ℝ ⊤ hε := by
    let w : R3 → ℝ := fun x => a * h' x * Real.exp (-‖x‖ ^ 2 / (2 * ε ^ 2))
    let L : R3 → (R3 →L[ℝ] ℝ) := fun x =>
      if ‖x‖ ≤ R then (ε ^ 2)⁻¹ • innerSL ℝ x else 0
    have hw_int : Integrable w volume := by
      refine (hh'_vol.const_mul a).mono'
        (((hh'_vol.aestronglyMeasurable.const_mul a).mul
          (Real.continuous_exp.comp (((continuous_norm.pow 2).neg).div_const _)).aestronglyMeasurable))
        (ae_of_all _ fun x => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg ha_pos.le (hh'_nn x)) (Real.exp_pos _).le)]
      exact mul_le_of_le_one_right (mul_nonneg ha_pos.le (hh'_nn x))
        (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg ‖x‖]) (by positivity)))
    have hL_meas (v : R3) : AEStronglyMeasurable (fun x => L x v) volume := by
      have heq : (fun x => L x v) = fun x => if ‖x‖ ≤ R then (ε ^ 2)⁻¹ * inner ℝ x v else 0 := by
        funext x; dsimp [L]; split_ifs <;> simp
      rw [heq]
      exact (Measurable.ite (measurableSet_le continuous_norm.measurable measurable_const)
        (continuous_const.mul (continuous_id.inner continuous_const)).measurable
        measurable_const).aestronglyMeasurable
    have hL_bd : ∀ᵐ x ∂(volume : Measure R3), ‖L x‖ ≤ R / ε ^ 2 := by
      refine ae_of_all _ fun x => ?_
      dsimp [L]
      split_ifs with hx
      · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
        simp only [smul_apply, smul_eq_mul, innerSL_apply_apply,
          Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg ε))]
        calc (ε ^ 2)⁻¹ * |inner ℝ x v|
            ≤ (ε ^ 2)⁻¹ * (‖x‖ * ‖v‖) :=
              mul_le_mul_of_nonneg_left (abs_real_inner_le_norm x v) (inv_nonneg.mpr (sq_nonneg ε))
          _ ≤ (ε ^ 2)⁻¹ * (R * ‖v‖) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx (norm_nonneg v))
                (inv_nonneg.mpr (sq_nonneg ε))
          _ = R / ε ^ 2 * ‖v‖ := by ring
      · rw [norm_zero]; positivity
    have hlap := contDiff_top_laplace_integral (by positivity) hw_int hL_meas hL_bd
    have hpre_cd : ContDiff ℝ ⊤ (fun y : R3 => Real.exp (-‖y‖ ^ 2 / (2 * ε ^ 2))) :=
      (((contDiff_id.norm_sq ℝ).neg).div_const _).exp
    have hh_eq : hε = fun y => Real.exp (-‖y‖ ^ 2 / (2 * ε ^ 2)) * ∫ x, w x * Real.exp (L x y) := by
      funext y
      dsimp [hε, jitterDensity]
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hsupp] with x hx
      by_cases hxb : ‖x‖ ≤ R
      · have hLx : L x y = (ε ^ 2)⁻¹ * inner ℝ x y := by dsimp [L]; rw [ite_eq_left hxb]; simp
        rw [jitterGaussian, ite_eq_left hεpos, hLx]
        have hexp : -‖y - x‖ ^ 2 / (2 * ε ^ 2) =
            -‖y‖ ^ 2 / (2 * ε ^ 2) + (-‖x‖ ^ 2 / (2 * ε ^ 2) + (ε ^ 2)⁻¹ * inner ℝ x y) := by
          rw [norm_sub_sq_real, real_inner_comm y x]
          field_simp [hεpos.ne']; ring
        rw [hexp, Real.exp_add, Real.exp_add]
        dsimp [w]; ring
      · have h0 : h' x = 0 := hx (by simpa [Metric.mem_closedBall, dist_eq_norm] using hxb)
        dsimp [w]
        rw [h0, zero_mul, mul_zero, zero_mul, zero_mul, mul_zero]
    rw [hh_eq]
    exact hpre_cd.mul hlap
  have hitf := iteratedFDeriv_conv hh'_vol (jitterGaussian_contDiff ε) hbd_g
  have hmb_pos (k : ℕ) : 0 < jitterMomentBound k := by
    cases k with
    | zero => simp [jitterMomentBound]
    | succ k => dsimp [jitterMomentBound]; positivity
  -- Unified all-order rapid decay bound for every j, k : ℕ and y : R3.
  have hdecay_all (j k : ℕ) (y : R3) :
      ‖iteratedFDeriv ℝ j hε y‖ ≤
        (((N : ℝ) / c ^ 3) * a * (1 + R) ^ k * (1 + ε) ^ k * jitterMomentBound k *
          ((ε ^ j)⁻¹ * (j.factorial : ℝ) * jitterMomentBound j)) / (1 + ‖y‖) ^ k := by
    change ‖iteratedFDeriv ℝ j (fun y => ∫ x, h' x * jitterGaussian ε (y - x)) y‖ ≤ _
    rw [hitf j y]
    set r : ℝ := max (‖y‖ - R) 0
    have hr_nn : 0 ≤ r := le_max_right _ _
    have h1y_le : 1 + ‖y‖ ≤ (1 + R) * (1 + ε) * (1 + r / ε) := by
      have hy_le : ‖y‖ ≤ R + r := by linarith [le_max_left (‖y‖ - R) 0]
      have hdiff : (1 + R) * (1 + ε) * (1 + r / ε) - (1 + R + r) =
          (1 + R) * ε + (1 + R) * (r / ε) + R * r := by
        field_simp [hεpos.ne']; ring
      have hnn : 0 ≤ (1 + R) * ε + (1 + R) * (r / ε) + R * r := by positivity
      linarith
    have hexp_bd : Real.exp (-(r / ε) ^ 2 / 4) ≤
        (1 + R) ^ k * (1 + ε) ^ k * jitterMomentBound k / (1 + ‖y‖) ^ k := by
      rw [le_div_iff₀ (pow_pos (by linarith [norm_nonneg y]) k)]
      have hpow : (1 + ‖y‖) ^ k ≤ (1 + R) ^ k * (1 + ε) ^ k * (1 + r / ε) ^ k := by
        calc (1 + ‖y‖) ^ k
            ≤ ((1 + R) * (1 + ε) * (1 + r / ε)) ^ k :=
              pow_le_pow_left₀ (by linarith [norm_nonneg y]) h1y_le k
          _ = (1 + R) ^ k * (1 + ε) ^ k * (1 + r / ε) ^ k := by rw [mul_pow, mul_pow]
      have hmom := rpow_exp_le_jitterMomentBound k (div_nonneg hr_nn hεpos.le)
      calc Real.exp (-(r / ε) ^ 2 / 4) * (1 + ‖y‖) ^ k
          ≤ Real.exp (-(r / ε) ^ 2 / 4) * ((1 + R) ^ k * (1 + ε) ^ k * (1 + r / ε) ^ k) :=
            mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
        _ = (1 + R) ^ k * (1 + ε) ^ k * ((1 + r / ε) ^ k * Real.exp (-(r / ε) ^ 2 / 4)) := by ring
        _ ≤ (1 + R) ^ k * (1 + ε) ^ k * jitterMomentBound k :=
            mul_le_mul_of_nonneg_left hmom (by positivity)
    let Cj : ℝ := a * (ε ^ j)⁻¹ * (j.factorial : ℝ) * jitterMomentBound j *
        Real.exp (-(r / ε) ^ 2 / 4)
    have hnorm_le : ‖∫ x, h' x • iteratedFDeriv ℝ j (jitterGaussian ε) (y - x)‖ ≤
        ∫ x, Cj * h' x := by
      refine norm_integral_le_of_norm_le (hh'_vol.const_mul Cj) ?_
      filter_upwards [hsupp] with x hx
      by_cases hxb : x ∈ Metric.closedBall (0 : R3) R
      · have hxR : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hxb
        have hr_le : r ≤ ‖y - x‖ := by
          refine max_le ?_ (norm_nonneg _)
          linarith [norm_sub_norm_le y x]
        have hexp_le : Real.exp (-‖y - x‖ ^ 2 / (4 * ε ^ 2)) ≤ Real.exp (-(r / ε) ^ 2 / 4) := by
          apply Real.exp_le_exp.mpr
          have hsq : r ^ 2 ≤ ‖y - x‖ ^ 2 := pow_le_pow_left₀ hr_nn hr_le 2
          rw [div_pow, show -(r ^ 2 / ε ^ 2) / 4 = -r ^ 2 / (4 * ε ^ 2) by ring]
          exact div_le_div_of_nonneg_right (by linarith) (by positivity)
        rw [norm_smul, Real.norm_of_nonneg (hh'_nn x), mul_comm Cj]
        refine mul_le_mul_of_nonneg_left ?_ (hh'_nn x)
        refine (iteratedFDeriv_jitterGaussian_le hεpos j (y - x)).trans ?_
        have hmb_j := hmb_pos j
        exact mul_le_mul_of_nonneg_left hexp_le (by positivity)
      · rw [hx hxb, zero_smul, norm_zero, mul_zero]
    refine hnorm_le.trans ?_
    rw [integral_const_mul, hmass_vol]
    have hmb_j := hmb_pos j
    have hrew : Cj * ((N : ℝ) / c ^ 3) =
        (((N : ℝ) / c ^ 3) * a * ((ε ^ j)⁻¹ * (j.factorial : ℝ) * jitterMomentBound j)) *
          Real.exp (-(r / ε) ^ 2 / 4) := by
      dsimp [Cj]; ring
    rw [hrew]
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hc_pos : 0 < c := c_pos
    calc (((N : ℝ) / c ^ 3) * a * ((ε ^ j)⁻¹ * (j.factorial : ℝ) * jitterMomentBound j)) *
          Real.exp (-(r / ε) ^ 2 / 4)
        ≤ (((N : ℝ) / c ^ 3) * a * ((ε ^ j)⁻¹ * (j.factorial : ℝ) * jitterMomentBound j)) *
            ((1 + R) ^ k * (1 + ε) ^ k * jitterMomentBound k / (1 + ‖y‖) ^ k) :=
          mul_le_mul_of_nonneg_left hexp_bd (by positivity)
      _ = _ := by ring
  have hsch : PositiveSchwartz hε := by
    refine ⟨hcd, hpos, fun j k => ?_⟩
    have hmb_j := hmb_pos j
    have hmb_k := hmb_pos k
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    refine ⟨((N : ℝ) / c ^ 3) * a * (1 + R) ^ k * (1 + ε) ^ k * jitterMomentBound k *
        ((ε ^ j)⁻¹ * (j.factorial : ℝ) * jitterMomentBound j), ?_, hdecay_all j k⟩
    have := c_pos
    positivity
  have hpd : PositiveDensity hε M (jitterDecay N R ε) := by
    let m : ℝ := Finset.sup' (Finset.range 5) ⟨0, by simp⟩
      (fun j => (3 : ℝ) ^ j * (ε ^ j)⁻¹ * (j.factorial : ℝ) * jitterMomentBound j)
    have hm_pos : 0 < m := by
      have h0 : (3 : ℝ) ^ 0 * (ε ^ 0)⁻¹ * ((0 : ℕ).factorial : ℝ) * jitterMomentBound 0 ≤ m :=
        Finset.le_sup' (f := fun j => (3 : ℝ) ^ j * (ε ^ j)⁻¹ * (j.factorial : ℝ) * jitterMomentBound j)
          (by simp : (0 : ℕ) ∈ Finset.range 5)
      simp only [pow_zero, inv_one, Nat.factorial_zero, Nat.cast_one, jitterMomentBound, mul_one] at h0
      linarith
    have hd_pos : 0 < jitterDecay N R ε := by
      unfold jitterDecay
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have hmb8 := hmb_pos 8
      have := c_pos
      positivity
    refine ⟨hM, hd_pos, hcd.of_le (by simp), hpos, hleM, fun j hj y => ?_⟩
    refine (hdecay_all j 8 y).trans ?_
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hj_mem : j ∈ Finset.range 5 := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
    have h3j : (1 : ℝ) ≤ (3 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    have hmb_j := hmb_pos j
    have hterm_le : (ε ^ j)⁻¹ * (j.factorial : ℝ) * jitterMomentBound j ≤ m := by
      calc (ε ^ j)⁻¹ * (j.factorial : ℝ) * jitterMomentBound j
          = 1 * ((ε ^ j)⁻¹ * (j.factorial : ℝ) * jitterMomentBound j) := (one_mul _).symm
        _ ≤ (3 : ℝ) ^ j * ((ε ^ j)⁻¹ * (j.factorial : ℝ) * jitterMomentBound j) :=
            mul_le_mul_of_nonneg_right h3j (by positivity)
        _ = (3 : ℝ) ^ j * (ε ^ j)⁻¹ * (j.factorial : ℝ) * jitterMomentBound j := by ring
        _ ≤ m := Finset.le_sup'
            (f := fun j => (3 : ℝ) ^ j * (ε ^ j)⁻¹ * (j.factorial : ℝ) * jitterMomentBound j) hj_mem
    unfold jitterDecay
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hmb8 := hmb_pos 8
    have := c_pos
    exact mul_le_mul_of_nonneg_left hterm_le (by positivity)
  exact ⟨hint, hleM, hsch, hpd⟩

/-! ### 4. Marginal Identity, Pair Energy, and Power Inequality -/

private theorem jitter_rawMarginal {N : ℕ} {P' : Measure (Config N)} {h' : R3 → ℝ} {ε : ℝ}
    (h0a : T2L0aStatement) (hS' : RawState P' h') (hε : 0 < ε)
    (hhε_int : ∀ y : R3, Integrable (fun x => h' x * jitterGaussian ε (y - x)) volume) :
    RawMarginal (jitterLaw P' ε) (jitterDensity h' ε) := by
  obtain ⟨_, _, hh'_nn, _, _, _, hext, _⟩ := h0a.1 hS'
  have : IsProbabilityMeasure P' := hS'.prob
  have : IsProbabilityMeasure (jitterNoise N ε) := jitterNoise_prob N hε
  have hadd_m : Measurable (fun p : Config N × Config N => fun i => p.1 i + p.2 i) :=
    Measurable.of_eval fun i => by fun_prop
  ext E hE
  rw [measure_finset_sum_apply_0d, withDensity_apply _ hE]
  let G : R3 → ℝ≥0∞ := fun x =>
    ∫⁻ y in E, ENNReal.ofReal (jitterGaussian ε (y - x)) ∂volume
  have hG_m : Measurable G := by
    have hm : Measurable (fun p : R3 × R3 => ENNReal.ofReal (jitterGaussian ε (p.2 - p.1))) :=
      ((jitterGaussian_contDiff ε).continuous.measurable.comp
        (measurable_snd.sub measurable_fst)).ennreal_ofReal
    exact hm.lintegral_prod_right'
  have hcoord (i : Fin N) :
      Measure.map (fun Y : Config N => Y i) (jitterLaw P' ε) E = ∫⁻ X, G (X i) ∂P' := by
    rw [jitterLaw, Measure.map_map (measurable_pi_apply i) hadd_m]
    change Measure.map (fun p : Config N × Config N => p.1 i + p.2 i) (P'.prod (jitterNoise N ε)) E = _
    have hpi_add : Measurable (fun p : Config N × Config N => p.1 i + p.2 i) :=
      ((measurable_pi_apply i).comp measurable_fst).add ((measurable_pi_apply i).comp measurable_snd)
    rw [Measure.map_apply hpi_add hE, Measure.prod_apply (hpi_add hE)]
    refine lintegral_congr fun X => ?_
    have hpre : Prod.mk X ⁻¹' ((fun p : Config N × Config N => p.1 i + p.2 i) ⁻¹' E) =
        (fun Z : Config N => Z i) ⁻¹' ((fun z : R3 => X i + z) ⁻¹' E) := rfl
    have hsh_m : Measurable (fun z : R3 => X i + z) := measurable_const.add measurable_id
    rw [hpre, ← Measure.map_apply (measurable_pi_apply i) (hsh_m hE), jitterNoise_map_coord hε i,
      withDensity_apply _ (hsh_m hE)]
    let eX : R3 ≃ᵐ R3 :=
      { toFun := fun z => X i + z
        invFun := fun y => y - X i
        left_inv := fun z => add_sub_cancel_left (X i) z
        right_inv := fun y => add_sub_cancel (X i) y
        measurable_toFun := hsh_m
        measurable_invFun := measurable_id.sub measurable_const }
    have hcomp := (measurePreserving_add_left (volume : Measure R3) (X i)).setLIntegral_comp_preimage_emb
      eX.measurableEmbedding (fun y => ENNReal.ofReal (jitterGaussian ε (y - X i))) E
    dsimp only [G]
    rw [← hcomp]
    refine setLIntegral_congr_fun (hsh_m hE) fun z _ => ?_
    rw [add_sub_cancel_left]
  simp_rw [hcoord]
  have hGi_m (i : Fin N) : Measurable (fun X : Config N => G (X i)) := hG_m.comp (measurable_pi_apply i)
  rw [← lintegral_finsetSum _ fun i _ => hGi_m i, hext G hG_m]
  -- Swap integrals via Borel representative `h₀` and transfer `c^3` from `x` (`ν`) to `y` (`ν`).
  obtain ⟨h₀, hh₀_m, hh₀_nn, hh'_ae, _⟩ := (h0a.1 hS').2.2.2.2.2.2.2.2
  have hh'_ae_vol : h' =ᵐ[volume] h₀ := by
    rw [Filter.EventuallyEq, ae_iff] at hh'_ae ⊢
    rw [vol_eq_smul_raw, smul_apply, smul_eq_mul, hh'_ae, mul_zero]
  have hswap : (∫⁻ x, ENNReal.ofReal (h' x) * G x ∂ν) =
      ∫⁻ y in E, (∫⁻ x, ENNReal.ofReal (h' x * jitterGaussian ε (y - x)) ∂volume) ∂ν := by
    have h1 : (∫⁻ x, ENNReal.ofReal (h' x) * G x ∂ν) =
        ∫⁻ x, ENNReal.ofReal (h₀ x) * G x ∂ν :=
      lintegral_congr_ae (hh'_ae.mono fun x hx => by dsimp only; rw [hx])
    rw [h1]
    have hpull (x : R3) : ENNReal.ofReal (h₀ x) * G x =
        ∫⁻ y in E, ENNReal.ofReal (h₀ x) * ENNReal.ofReal (jitterGaussian ε (y - x)) ∂volume := by
      dsimp [G]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    simp_rw [hpull]
    have hnu_def : ν = ENNReal.ofReal (c ^ 3) • (volume : Measure R3) := rfl
    have hm_prod : Measurable (fun p : R3 × R3 =>
        ENNReal.ofReal (h₀ p.1) * ENNReal.ofReal (jitterGaussian ε (p.2 - p.1))) :=
      (hh₀_m.comp measurable_fst).ennreal_ofReal.mul
        (((jitterGaussian_contDiff ε).continuous.measurable.comp
          (measurable_snd.sub measurable_fst)).ennreal_ofReal)
    rw [hnu_def, lintegral_smul_measure, smul_eq_mul,
      ← lintegral_prod _ hm_prod.aemeasurable, lintegral_prod_symm _ hm_prod.aemeasurable,
      Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
    congr 1
    refine setLIntegral_congr_fun hE fun y _ => ?_
    refine lintegral_congr_ae (hh'_ae_vol.mono fun x hx => ?_)
    dsimp only
    rw [← hx, ENNReal.ofReal_mul (hh'_nn x)]
  rw [hswap]
  refine setLIntegral_congr_fun hE fun y _ => ?_
  exact (ofReal_integral_eq_lintegral_ofReal (hhε_int y)
    (ae_of_all _ fun x => mul_nonneg (hh'_nn x) (jitterGaussian_nonneg ε _))).symm

private theorem jitter_pair_inner {ε : ℝ} (hε : 0 < ε) (a : R3) :
    let μg := (volume : Measure R3).withDensity (fun z => ENNReal.ofReal (jitterGaussian ε z))
    (∫⁻ q : R3 × R3, ENNReal.ofReal ‖a + (q.1 - q.2)‖⁻¹ ∂(μg.prod μg)) =
      ENNReal.ofReal (jitterPairKernel ε a) := by
  dsimp only
  let μg := (volume : Measure R3).withDensity (fun z => ENNReal.ofReal (jitterGaussian ε z))
  have : IsProbabilityMeasure μg := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (jitterGaussian_integrable ε)
        (ae_of_all _ (jitterGaussian_nonneg ε)), jitterGaussian_integral hε, ENNReal.ofReal_one]
  have hpair_m : Measurable (fun q : R3 × R3 => ENNReal.ofReal ‖a + (q.1 - q.2)‖⁻¹) := by
    have : Measurable (fun q : R3 × R3 => a + (q.1 - q.2)) :=
      measurable_const.add (measurable_fst.sub measurable_snd)
    exact (this.norm.inv).ennreal_ofReal
  rw [lintegral_prod_symm _ hpair_m.aemeasurable]
  have hstep_z2 (z2 : R3) :
      (∫⁻ z1, ENNReal.ofReal ‖a + (z1 - z2)‖⁻¹ ∂μg) =
        ∫⁻ u, ENNReal.ofReal ‖a + u‖⁻¹ *
          ENNReal.ofReal (jitterGaussian ε (z2 + u)) ∂volume := by
    have hfm : Measurable (fun z1 : R3 => ENNReal.ofReal ‖a + (z1 - z2)‖⁻¹) :=
      (((measurable_const.add (measurable_id.sub measurable_const)).norm).inv).ennreal_ofReal
    dsimp only [μg]
    rw [lintegral_withDensity_eq_lintegral_mul _
      (jitterGaussian_contDiff ε).continuous.measurable.ennreal_ofReal hfm]
    have hmp := measurePreserving_add_left (volume : Measure R3) z2
    have hcomp := hmp.lintegral_comp (f := fun z1 : R3 =>
      ENNReal.ofReal (jitterGaussian ε z1) * ENNReal.ofReal ‖a + (z1 - z2)‖⁻¹)
      ((jitterGaussian_contDiff ε).continuous.measurable.ennreal_ofReal.mul hfm)
    dsimp only [Pi.mul_apply]
    rw [← hcomp]
    refine lintegral_congr fun u => ?_
    rw [add_sub_cancel_left, mul_comm]
  have hstep_int :
      (∫⁻ z2, ∫⁻ z1, ENNReal.ofReal ‖a + ((z1, z2).1 - (z1, z2).2)‖⁻¹ ∂μg ∂μg) =
      ∫⁻ z2, ∫⁻ u, ENNReal.ofReal ‖a + u‖⁻¹ * ENNReal.ofReal (jitterGaussian ε (z2 + u)) ∂volume ∂μg :=
    lintegral_congr hstep_z2
  rw [hstep_int]
  have hinner_m : Measurable (fun z2 : R3 =>
      ∫⁻ u, ENNReal.ofReal ‖a + u‖⁻¹ *
        ENNReal.ofReal (jitterGaussian ε (z2 + u)) ∂volume) :=
    (((((measurable_const.add measurable_snd).norm).inv).ennreal_ofReal).mul
      (((jitterGaussian_contDiff ε).continuous.measurable.comp
        (measurable_fst.add measurable_snd)).ennreal_ofReal)).lintegral_prod_right'
  rw [lintegral_withDensity_eq_lintegral_mul _
    (jitterGaussian_contDiff ε).continuous.measurable.ennreal_ofReal hinner_m]
  have hpull (z2 : R3) :
      ENNReal.ofReal (jitterGaussian ε z2) *
        (∫⁻ u, ENNReal.ofReal ‖a + u‖⁻¹ * ENNReal.ofReal (jitterGaussian ε (z2 + u)) ∂volume) =
      ∫⁻ u, ENNReal.ofReal ‖a + u‖⁻¹ *
        (ENNReal.ofReal (jitterGaussian ε (z2 + u)) * ENNReal.ofReal (jitterGaussian ε z2)) ∂volume := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun u => by ring
  have hpull_int :
      (∫⁻ z2, ((fun z => ENNReal.ofReal (jitterGaussian ε z)) *
        fun z2 => ∫⁻ u, ENNReal.ofReal ‖a + u‖⁻¹ * ENNReal.ofReal (jitterGaussian ε (z2 + u)) ∂volume) z2 ∂volume) =
      ∫⁻ z2, ∫⁻ u, ENNReal.ofReal ‖a + u‖⁻¹ *
        (ENNReal.ofReal (jitterGaussian ε (z2 + u)) * ENNReal.ofReal (jitterGaussian ε z2)) ∂volume ∂volume :=
    lintegral_congr hpull
  rw [hpull_int]
  have hm_z2u : Measurable (fun q : R3 × R3 =>
      ENNReal.ofReal ‖a + q.2‖⁻¹ *
        (ENNReal.ofReal (jitterGaussian ε (q.1 + q.2)) * ENNReal.ofReal (jitterGaussian ε q.1))) :=
    (((((measurable_const.add measurable_snd).norm).inv).ennreal_ofReal).mul
      (((jitterGaussian_contDiff ε).continuous.measurable.comp
        (measurable_fst.add measurable_snd)).ennreal_ofReal.mul
        ((jitterGaussian_contDiff ε).continuous.measurable.comp measurable_fst).ennreal_ofReal))
  rw [← lintegral_prod _ hm_z2u.aemeasurable, lintegral_prod_symm _ hm_z2u.aemeasurable]
  have hconv_u (u : R3) :
      (∫⁻ z2, ENNReal.ofReal ‖a + u‖⁻¹ *
        (ENNReal.ofReal (jitterGaussian ε (z2 + u)) * ENNReal.ofReal (jitterGaussian ε z2)) ∂volume) =
      ENNReal.ofReal (‖a + u‖⁻¹ * jitterGaussian (Real.sqrt 2 * ε) u) := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hprod_int : Integrable (fun z2 : R3 => jitterGaussian ε (z2 + u) * jitterGaussian ε z2) volume := by
      let c0 : ℝ := (2 * Real.pi * ε ^ 2) ^ (-(3 / 2 : ℝ))
      refine ((jitterGaussian_integrable ε).const_mul c0).mono' ?_ (ae_of_all _ fun z2 => ?_)
      · exact (((jitterGaussian_contDiff ε).continuous.comp (continuous_id.add continuous_const)).mul
          (jitterGaussian_contDiff ε).continuous).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (mul_nonneg (jitterGaussian_nonneg ε _) (jitterGaussian_nonneg ε _))]
        exact mul_le_mul_of_nonneg_right (jitterGaussian_le_const hε _) (jitterGaussian_nonneg ε _)
    have hlin : (∫⁻ z2, ENNReal.ofReal (jitterGaussian ε (z2 + u)) *
        ENNReal.ofReal (jitterGaussian ε z2) ∂volume) =
        ENNReal.ofReal (jitterGaussian (Real.sqrt 2 * ε) u) := by
      have hrew2 : (fun z2 : R3 => ENNReal.ofReal (jitterGaussian ε (z2 + u)) *
          ENNReal.ofReal (jitterGaussian ε z2)) =
          fun z2 => ENNReal.ofReal (jitterGaussian ε (z2 + u) * jitterGaussian ε z2) :=
        funext fun z2 => (ENNReal.ofReal_mul (jitterGaussian_nonneg ε _)).symm
      rw [hrew2, ← ofReal_integral_eq_lintegral_ofReal hprod_int
        (ae_of_all _ fun z2 => mul_nonneg (jitterGaussian_nonneg ε _) (jitterGaussian_nonneg ε _)),
        jitterGaussian_self_conv hε u]
    rw [hlin, ← ENNReal.ofReal_mul (inv_nonneg.mpr (norm_nonneg _))]
  have hconv_int :
      (∫⁻ u, ∫⁻ z2, ENNReal.ofReal ‖a + (z2, u).2‖⁻¹ *
        (ENNReal.ofReal (jitterGaussian ε ((z2, u).1 + (z2, u).2)) *
          ENNReal.ofReal (jitterGaussian ε (z2, u).1)) ∂volume ∂volume) =
      ∫⁻ u, ENNReal.ofReal (‖a + u‖⁻¹ * jitterGaussian (Real.sqrt 2 * ε) u) ∂volume :=
    lintegral_congr hconv_u
  rw [hconv_int]
  have hint_u : Integrable (fun u : R3 => ‖a + u‖⁻¹ * jitterGaussian (Real.sqrt 2 * ε) u) volume := by
    have hsq2 : 0 < Real.sqrt 2 * ε := mul_pos (Real.sqrt_pos.mpr zero_lt_two) hε
    have hbg : AdmissibleBg (jitterGaussian (Real.sqrt 2 * ε)) :=
      ⟨jitterGaussian_nonneg _, jitterGaussian_integrable _,
        (2 * Real.pi * (Real.sqrt 2 * ε) ^ 2) ^ (-(3 / 2 : ℝ)), jitterGaussian_le_const hsq2⟩
    refine (integrable_inv_norm_mul_of_admissibleBg hbg (-a)).congr (ae_of_all _ fun u => ?_)
    dsimp only
    have hneg : -a - u = -(a + u) := by
      ext k; simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.add_apply]; ring
    rw [hneg, norm_neg, mul_comm]
  exact (ofReal_integral_eq_lintegral_ofReal hint_u
    (ae_of_all _ fun u => mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
      (jitterGaussian_nonneg _ u))).symm

private theorem config_add_measurable (N : ℕ) :
    Measurable (fun p : Config N × Config N => fun k : Fin N => p.1 k + p.2 k) :=
  Measurable.of_eval fun k => by fun_prop

private theorem coulombKernel_pair_measurable {N : ℕ} (i j : Fin N) :
    Measurable (fun Y : Config N => ENNReal.ofReal (coulombKernel (Y i) (Y j))) :=
  ((((measurable_pi_apply i).sub (measurable_pi_apply j)).norm).inv).ennreal_ofReal

private theorem pair_shift_coulomb_measurable (a : R3) :
    Measurable (fun q : R3 × R3 => ENNReal.ofReal ‖a + (q.1 - q.2)‖⁻¹) :=
  (((measurable_const.add (measurable_fst.sub measurable_snd)).norm).inv).ennreal_ofReal

private theorem jitter_pair_slice {N : ℕ} {ε : ℝ} (hε : 0 < ε)
    {i j : Fin N} (hij : i ≠ j) (X : Config N) :
    (∫⁻ Z : Config N, ENNReal.ofReal (coulombKernel (X i + Z i) (X j + Z j)) ∂jitterNoise N ε) =
      ENNReal.ofReal (jitterPairKernel ε (X i - X j)) := by
  have hpair_m := pair_shift_coulomb_measurable (X i - X j)
  have hmap := lintegral_map (μ := jitterNoise N ε) hpair_m
    ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
  have hrew : (∫⁻ Z : Config N, ENNReal.ofReal (coulombKernel (X i + Z i) (X j + Z j)) ∂jitterNoise N ε) =
      ∫⁻ Z : Config N, ENNReal.ofReal ‖(X i - X j) + (Z i - Z j)‖⁻¹ ∂jitterNoise N ε := by
    refine lintegral_congr fun Z => ?_
    unfold coulombKernel
    have heq : (X i + Z i) - (X j + Z j) = (X i - X j) + (Z i - Z j) := by
      ext k; simp only [PiLp.add_apply, PiLp.sub_apply]; ring
    rw [heq]
  rw [hrew, ← hmap, jitterNoise_map_pair hε hij]
  exact jitter_pair_inner hε (X i - X j)

private theorem pair_add_coulomb_measurable {N : ℕ} (i j : Fin N) :
    Measurable (fun p : Config N × Config N =>
      ENNReal.ofReal (coulombKernel (p.1 i + p.2 i) (p.1 j + p.2 j))) := by
  have hi : Measurable (fun p : Config N × Config N => p.1 i + p.2 i) :=
    ((measurable_pi_apply i).comp measurable_fst).add ((measurable_pi_apply i).comp measurable_snd)
  have hj : Measurable (fun p : Config N × Config N => p.1 j + p.2 j) :=
    ((measurable_pi_apply j).comp measurable_fst).add ((measurable_pi_apply j).comp measurable_snd)
  exact ((hi.sub hj).norm.inv).ennreal_ofReal

private theorem jitter_pair_expectation {N : ℕ} {P' : Measure (Config N)} {ε : ℝ}
    [IsProbabilityMeasure P'] (hε : 0 < ε) {i j : Fin N} (hij : i ≠ j) :
    (∫⁻ Y, ENNReal.ofReal (coulombKernel (Y i) (Y j)) ∂(jitterLaw P' ε)) =
      ∫⁻ X, ENNReal.ofReal (jitterPairKernel ε (X i - X j)) ∂P' := by
  have : IsProbabilityMeasure (jitterNoise N ε) := jitterNoise_prob N hε
  have h1 : (∫⁻ Y, ENNReal.ofReal (coulombKernel (Y i) (Y j)) ∂(jitterLaw P' ε)) =
      ∫⁻ p : Config N × Config N,
        ENNReal.ofReal (coulombKernel (p.1 i + p.2 i) (p.1 j + p.2 j)) ∂(P'.prod (jitterNoise N ε)) :=
    lintegral_map (coulombKernel_pair_measurable i j) (config_add_measurable N)
  have h2 : (∫⁻ p : Config N × Config N,
        ENNReal.ofReal (coulombKernel (p.1 i + p.2 i) (p.1 j + p.2 j)) ∂(P'.prod (jitterNoise N ε))) =
      ∫⁻ X, ∫⁻ Z, ENNReal.ofReal (coulombKernel (X i + Z i) (X j + Z j)) ∂(jitterNoise N ε) ∂P' :=
    lintegral_prod _ (pair_add_coulomb_measurable i j).aemeasurable
  exact h1.trans (h2.trans (lintegral_congr fun X => jitter_pair_slice hε hij X))

private theorem jitter_pairEnergy_bounds {N : ℕ} {P' : Measure (Config N)} {h' : R3 → ℝ}
    (hS' : RawState P' h') :
    (∀ ε : ℝ, 0 < ε → Integrable pairSum (jitterLaw P' ε) ∧
      pairEnergy (jitterLaw P' ε) =
        ∫ X, (∑ i : Fin N, ∑ j ∈ Finset.Ioi i, jitterPairKernel ε (X i - X j)) ∂P' ∧
      pairEnergy (jitterLaw P' ε) ≤ pairEnergy P') ∧
    Tendsto (fun ε => pairEnergy (jitterLaw P' ε)) (𝓝[>] 0) (𝓝 (pairEnergy P')) := by
  have : IsProbabilityMeasure P' := hS'.prob
  have hpair_ne : ∀ᵐ X ∂P', ∀ i j : Fin N, i ≠ j → X i ≠ X j := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    by_cases hij : i = j
    · exact ae_of_all _ fun _ h => (h hij).elim
    · exact (hS'.pair_ne_ae i j hij).mono fun X hX _ => hX
  have hpairSum_nn (X : Config N) : 0 ≤ pairSum X :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => inv_nonneg.mpr (norm_nonneg _)
  have hpairSum_m : Measurable (pairSum (N := N)) :=
    Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
      (((measurable_pi_apply i).sub (measurable_pi_apply j)).norm).inv
  have hjk_m (ε : ℝ) : Measurable (fun a : R3 => jitterPairKernel ε a) := by
    unfold jitterPairKernel
    have hm : Measurable (fun p : R3 × R3 => ‖p.1 + p.2‖⁻¹ * jitterGaussian (Real.sqrt 2 * ε) p.2) :=
      (((measurable_fst.add measurable_snd).norm).inv).mul
        ((jitterGaussian_contDiff _).continuous.measurable.comp measurable_snd)
    exact hm.stronglyMeasurable.integral_prod_right'.measurable
  have hfixed (ε : ℝ) (hε : 0 < ε) :
      Integrable pairSum (jitterLaw P' ε) ∧
      pairEnergy (jitterLaw P' ε) =
        ∫ X, (∑ i : Fin N, ∑ j ∈ Finset.Ioi i, jitterPairKernel ε (X i - X j)) ∂P' ∧
      pairEnergy (jitterLaw P' ε) ≤ pairEnergy P' := by
    let Sε : Config N → ℝ := fun X => ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, jitterPairKernel ε (X i - X j)
    have hSε_m : Measurable Sε :=
      Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
        (hjk_m ε).comp ((measurable_pi_apply i).sub (measurable_pi_apply j))
    have hSε_nn (X : Config N) : 0 ≤ Sε X :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => jitterPairKernel_nonneg hε _
    have hSε_le : ∀ᵐ X ∂P', Sε X ≤ pairSum X :=
      hpair_ne.mono fun X hX => Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj =>
        jitterPairKernel_le hε (sub_ne_zero.mpr (hX i j (Finset.mem_Ioi.mp hj).ne))
    have hSε_int : Integrable Sε P' :=
      hS'.coulomb_integrable.mono' hSε_m.aestronglyMeasurable (hSε_le.mono fun X hX => by
        rw [Real.norm_of_nonneg (hSε_nn X)]; exact hX)
    have hlin_eq : (∫⁻ Y, ENNReal.ofReal (pairSum Y) ∂(jitterLaw P' ε)) =
        ∫⁻ X, ENNReal.ofReal (Sε X) ∂P' := by
      have hck_nn (x y : R3) : 0 ≤ coulombKernel x y := inv_nonneg.mpr (norm_nonneg _)
      have h1 : (fun Y : Config N => ENNReal.ofReal (pairSum Y)) =
          fun Y => ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, ENNReal.ofReal (coulombKernel (Y i) (Y j)) := by
        funext Y
        unfold pairSum
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => hck_nn _ _)]
        refine Finset.sum_congr rfl fun i _ => ?_
        exact ENNReal.ofReal_sum_of_nonneg (fun _ _ => hck_nn _ _)
      have h2 : (fun X : Config N => ENNReal.ofReal (Sε X)) =
          fun X => ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, ENNReal.ofReal (jitterPairKernel ε (X i - X j)) := by
        funext X
        dsimp only [Sε]
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => jitterPairKernel_nonneg hε _)]
        refine Finset.sum_congr rfl fun i _ => ?_
        exact ENNReal.ofReal_sum_of_nonneg (fun _ _ => jitterPairKernel_nonneg hε _)
      have hm1 (i j : Fin N) : Measurable (fun Y : Config N => ENNReal.ofReal (coulombKernel (Y i) (Y j))) :=
        ((((measurable_pi_apply i).sub (measurable_pi_apply j)).norm).inv).ennreal_ofReal
      have hm2 (i j : Fin N) : Measurable (fun X : Config N => ENNReal.ofReal (jitterPairKernel ε (X i - X j))) :=
        ((hjk_m ε).comp ((measurable_pi_apply i).sub (measurable_pi_apply j))).ennreal_ofReal
      rw [h1, h2,
        lintegral_finsetSum _ (fun i _ => Finset.measurable_sum _ fun j _ => hm1 i j),
        lintegral_finsetSum _ (fun i _ => Finset.measurable_sum _ fun j _ => hm2 i j)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [lintegral_finsetSum _ (fun j _ => hm1 i j),
        lintegral_finsetSum _ (fun j _ => hm2 i j)]
      refine Finset.sum_congr rfl fun j hj => jitter_pair_expectation hε (Finset.mem_Ioi.mp hj).ne
    have hpair_int : Integrable pairSum (jitterLaw P' ε) := by
      refine ⟨hpairSum_m.aestronglyMeasurable, ?_⟩
      unfold HasFiniteIntegral
      simp_rw [Real.eNorm_eq_ofReal (hpairSum_nn _)]
      rw [hlin_eq, ← ofReal_integral_eq_lintegral_ofReal hSε_int (ae_of_all _ hSε_nn)]
      exact ENNReal.ofReal_lt_top
    have hpe_eq : pairEnergy (jitterLaw P' ε) = ∫ X, Sε X ∂P' := by
      rw [← ofReal_integral_eq_lintegral_ofReal hpair_int (ae_of_all _ hpairSum_nn),
        ← ofReal_integral_eq_lintegral_ofReal hSε_int (ae_of_all _ hSε_nn)] at hlin_eq
      have hreal := congrArg ENNReal.toReal hlin_eq
      rw [ENNReal.toReal_ofReal (integral_nonneg hpairSum_nn),
        ENNReal.toReal_ofReal (integral_nonneg hSε_nn)] at hreal
      exact hreal
    refine ⟨hpair_int, hpe_eq, ?_⟩
    rw [hpe_eq]
    exact integral_mono_ae hSε_int hS'.coulomb_integrable hSε_le
  refine ⟨hfixed, ?_⟩
  have hcongr : (fun ε => pairEnergy (jitterLaw P' ε)) =ᶠ[𝓝[>] 0]
      fun ε => ∫ X, (∑ i : Fin N, ∑ j ∈ Finset.Ioi i, jitterPairKernel ε (X i - X j)) ∂P' :=
    Filter.Eventually.mono self_mem_nhdsWithin fun ε hε => (hfixed ε hε).2.1
  refine Tendsto.congr' hcongr.symm ?_
  refine tendsto_integral_filter_of_dominated_convergence pairSum
    (Eventually.of_forall fun ε =>
      (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
        (hjk_m ε).comp ((measurable_pi_apply i).sub (measurable_pi_apply j))).aestronglyMeasurable)
    (Filter.Eventually.mono self_mem_nhdsWithin fun ε hε => hpair_ne.mono fun X hX => by
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        jitterPairKernel_nonneg hε _)]
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj =>
        jitterPairKernel_le hε (sub_ne_zero.mpr (hX i j (Finset.mem_Ioi.mp hj).ne)))
    hS'.coulomb_integrable ?_
  filter_upwards [hpair_ne] with X hX
  unfold pairSum
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j hj => ?_
  exact jitterPairKernel_tendsto (sub_ne_zero.mpr (hX i j (Finset.mem_Ioi.mp hj).ne))

private theorem measurePreserving_shearSub :
    MeasurePreserving (fun p : R3 × R3 => (p.1 - p.2, p.2))
      (Measure.prod ν volume) (Measure.prod ν volume) := by
  have : IsFiniteMeasureOnCompacts ν := by
    change IsFiniteMeasureOnCompacts (ENNReal.ofReal (c ^ 3) • (volume : Measure R3))
    exact ⟨fun K hK => by rw [smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top⟩
  have : SigmaFinite ν := inferInstance
  have hm : Measurable (fun p : R3 × R3 => (p.1 - p.2, p.2)) :=
    (measurable_fst.sub measurable_snd).prodMk measurable_snd
  refine ⟨hm, ?_⟩
  symm
  refine Measure.prod_eq fun s t hs ht => ?_
  rw [Measure.map_apply hm (hs.prod ht), Measure.prod_apply_symm (hm (hs.prod ht))]
  have hslice (z : R3) : ν ((fun y : R3 => (y, z)) ⁻¹' ((fun p : R3 × R3 => (p.1 - p.2, p.2)) ⁻¹' (s ×ˢ t))) =
      t.indicator (fun _ => ν s) z := by
    by_cases hz : z ∈ t
    · rw [indicator_of_mem hz]
      have hpre : ((fun y : R3 => (y, z)) ⁻¹' ((fun p : R3 × R3 => (p.1 - p.2, p.2)) ⁻¹' (s ×ˢ t))) =
          (fun y : R3 => y - z) ⁻¹' s := by
        ext y; simp [hz]
      rw [hpre]
      have hmpz : MeasurePreserving (fun y : R3 => y - z) ν ν := by
        refine ⟨by fun_prop, ?_⟩
        change Measure.map (fun y => y - z) (ENNReal.ofReal (c ^ 3) • volume) = _
        rw [Measure.map_smul, (measurePreserving_sub_right (volume : Measure R3) z).map_eq]
        · rfl
        · fun_prop
      exact hmpz.measure_preimage hs.nullMeasurableSet
    · rw [indicator_of_notMem hz]
      have hpre : ((fun y : R3 => (y, z)) ⁻¹' ((fun p : R3 × R3 => (p.1 - p.2, p.2)) ⁻¹' (s ×ˢ t))) = ∅ := by
        ext y; simp [hz]
      rw [hpre, measure_empty]
  simp_rw [hslice]
  rw [lintegral_indicator ht, setLIntegral_const, mul_comm]

private theorem jitter_power_le {h' : R3 → ℝ} {M ε : ℝ} (hε : 0 < ε)
    (hh'_nn : ∀ x, 0 ≤ h' x) (hh'_cap : ∀ x, h' x ≤ M)
    (hh'_int : Integrable h' ν) (hh'_43 : Integrable (fun x => h' x ^ (4 / 3 : ℝ)) ν)
    (hhε_43 : Integrable (fun y => jitterDensity h' ε y ^ (4 / 3 : ℝ)) ν)
    (hhε_int : ∀ y : R3, Integrable (fun x => h' x * jitterGaussian ε (y - x)) volume) :
    raw.power (jitterDensity h' ε) ≤ raw.power h' := by
  have hpt (y : R3) : jitterDensity h' ε y ^ (4 / 3 : ℝ) ≤
      ∫ z : R3, h' (y - z) ^ (4 / 3 : ℝ) * jitterGaussian ε z := by
    set a : ℝ := jitterDensity h' ε y
    have ha_nn : 0 ≤ a := integral_nonneg fun x => mul_nonneg (hh'_nn x) (jitterGaussian_nonneg ε _)
    have hsub_eq : a = ∫ z : R3, h' (y - z) * jitterGaussian ε z := by
      have h := MeasureTheory.integral_sub_left_eq_self
        (fun z : R3 => h' (y - z) * jitterGaussian ε z) (volume : Measure R3) y
      simpa only [a, jitterDensity, sub_sub_cancel] using h
    have hint1 : Integrable (fun z : R3 => h' (y - z) * jitterGaussian ε z) volume := by
      have h := (hhε_int y).comp_sub_left y
      simpa only [sub_sub_cancel] using h
    have hint43 : Integrable (fun z : R3 => h' (y - z) ^ (4 / 3 : ℝ) * jitterGaussian ε z) volume := by
      have hMnn : 0 ≤ M := (hh'_nn 0).trans (hh'_cap 0)
      refine ((jitterGaussian_integrable ε).const_mul (M ^ (4 / 3 : ℝ))).mono' ?_ (ae_of_all _ fun z => ?_)
      · have hm : AEStronglyMeasurable (fun z : R3 => h' (y - z)) volume := by
          have hv : Integrable h' volume := by rw [vol_eq_smul_raw]; exact hh'_int.smul_measure ENNReal.ofReal_ne_top
          exact (hv.comp_sub_left y).aestronglyMeasurable
        exact (hm.aemeasurable.pow_const (4 / 3 : ℝ)).aestronglyMeasurable.mul
          (jitterGaussian_contDiff ε).continuous.aestronglyMeasurable
      · rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (hh'_nn _) _) (jitterGaussian_nonneg ε _))]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (hh'_nn _) (hh'_cap _) (by norm_num)) (jitterGaussian_nonneg ε _)
    have hyoung (z : R3) :
        (h' (y - z) * jitterGaussian ε z) * a ^ (1 / 3 : ℝ) ≤
          (3 / 4 : ℝ) * (h' (y - z) ^ (4 / 3 : ℝ) * jitterGaussian ε z) +
            (1 / 4 : ℝ) * a ^ (4 / 3 : ℝ) * jitterGaussian ε z := by
      have hg := Real.geom_mean_le_arith_mean2_weighted (by norm_num : (0 : ℝ) ≤ 3 / 4)
        (by norm_num : (0 : ℝ) ≤ 1 / 4) (Real.rpow_nonneg (hh'_nn (y - z)) (4 / 3))
        (Real.rpow_nonneg ha_nn (4 / 3)) (by norm_num)
      rw [← Real.rpow_mul (hh'_nn (y - z)), ← Real.rpow_mul ha_nn,
        show (4 / 3 : ℝ) * (3 / 4 : ℝ) = 1 by norm_num, Real.rpow_one,
        show (4 / 3 : ℝ) * (1 / 4 : ℝ) = 1 / 3 by norm_num] at hg
      have hmul := mul_le_mul_of_nonneg_right hg (jitterGaussian_nonneg ε z)
      linarith
    have hint_rhs : Integrable (fun z : R3 =>
        (3 / 4 : ℝ) * (h' (y - z) ^ (4 / 3 : ℝ) * jitterGaussian ε z) +
          (1 / 4 : ℝ) * a ^ (4 / 3 : ℝ) * jitterGaussian ε z) volume :=
      (hint43.const_mul _).add ((jitterGaussian_integrable ε).const_mul _)
    have hint_le := integral_mono (hint1.mul_const (a ^ (1 / 3 : ℝ))) hint_rhs hyoung
    rw [integral_mul_const, ← hsub_eq,
      integral_add (hint43.const_mul _) ((jitterGaussian_integrable ε).const_mul _),
      integral_const_mul, integral_const_mul, jitterGaussian_integral hε, mul_one] at hint_le
    have ha43 : a * a ^ (1 / 3 : ℝ) = a ^ (4 / 3 : ℝ) := by
      rcases eq_or_lt_of_le ha_nn with ha0 | ha_pos
      · rw [← ha0, zero_mul, Real.zero_rpow (by norm_num)]
      · conv_lhs => arg 1; rw [← Real.rpow_one a]
        rw [← Real.rpow_add ha_pos]; norm_num
    linarith
  -- Integrate pointwise bound over `y ∂ν` via Tonelli.
  have hh'_43_ae : AEMeasurable (fun x => h' x ^ (4 / 3 : ℝ)) ν := hh'_43.aemeasurable
  have : SFinite ν := by unfold Units.space; infer_instance
  -- Pass through `lintegral` with `h' =ᵐ[ν] h₀` (Borel) or `AEMeasurable`? Use `ofReal` + `lintegral`!
  have hlin : ENNReal.ofReal (raw.power (jitterDensity h' ε)) ≤ ENNReal.ofReal (raw.power h') := by
    rw [Units.power, Units.power,
      ofReal_integral_eq_lintegral_ofReal hhε_43 (ae_of_all _ fun y => Real.rpow_nonneg
        (integral_nonneg fun x => mul_nonneg (hh'_nn x) (jitterGaussian_nonneg ε _)) _),
      ofReal_integral_eq_lintegral_ofReal hh'_43 (ae_of_all _ fun x => Real.rpow_nonneg (hh'_nn x) _)]
    have hstep1 : (∫⁻ y, ENNReal.ofReal (jitterDensity h' ε y ^ (4 / 3 : ℝ)) ∂ν) ≤
        ∫⁻ y, (∫⁻ z, ENNReal.ofReal (h' (y - z) ^ (4 / 3 : ℝ) * jitterGaussian ε z) ∂volume) ∂ν := by
      refine lintegral_mono fun y => (ENNReal.ofReal_le_ofReal (hpt y)).trans_eq ?_
      have hMnn : 0 ≤ M := (hh'_nn 0).trans (hh'_cap 0)
      have hint43 : Integrable (fun z : R3 => h' (y - z) ^ (4 / 3 : ℝ) * jitterGaussian ε z) volume := by
        refine ((jitterGaussian_integrable ε).const_mul (M ^ (4 / 3 : ℝ))).mono' ?_ (ae_of_all _ fun z => ?_)
        · have hv : Integrable h' volume := by rw [vol_eq_smul_raw]; exact hh'_int.smul_measure ENNReal.ofReal_ne_top
          exact ((hv.comp_sub_left y).aemeasurable.pow_const (4 / 3 : ℝ)).aestronglyMeasurable.mul
            (jitterGaussian_contDiff ε).continuous.aestronglyMeasurable
        · rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (hh'_nn _) _) (jitterGaussian_nonneg ε _))]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (hh'_nn _) (hh'_cap _) (by norm_num)) (jitterGaussian_nonneg ε _)
      exact ofReal_integral_eq_lintegral_ofReal hint43
        (ae_of_all _ fun z => mul_nonneg (Real.rpow_nonneg (hh'_nn _) _) (jitterGaussian_nonneg ε _))
    refine hstep1.trans_eq ?_
    have : IsFiniteMeasureOnCompacts ν := by
      change IsFiniteMeasureOnCompacts (ENNReal.ofReal (c ^ 3) • (volume : Measure R3))
      exact ⟨fun K hK => by rw [smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top⟩
    have : SigmaFinite ν := inferInstance
    have hmp_sub := measurePreserving_shearSub
    let G : R3 × R3 → ℝ≥0∞ := fun q => ENNReal.ofReal (h' q.1 ^ (4 / 3 : ℝ) * jitterGaussian ε q.2)
    have hae_g : AEMeasurable G (Measure.prod ν volume) := by
      have h1 : AEMeasurable (fun q : R3 × R3 => h' q.1 ^ (4 / 3 : ℝ)) (Measure.prod ν volume) :=
        hh'_43_ae.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
      have h2 : AEMeasurable (fun q : R3 × R3 => jitterGaussian ε q.2) (Measure.prod ν volume) :=
        ((jitterGaussian_contDiff ε).continuous.measurable.comp measurable_snd).aemeasurable
      exact (h1.mul h2).ennreal_ofReal
    let G₀ : R3 × R3 → ℝ≥0∞ := hae_g.mk G
    have hG₀_m : Measurable G₀ := hae_g.measurable_mk
    have hG₀_ae : G =ᵐ[Measure.prod ν volume] G₀ := hae_g.ae_eq_mk
    have hG₀_comp_ae : (fun p : R3 × R3 => G (p.1 - p.2, p.2)) =ᵐ[Measure.prod ν volume]
        fun p : R3 × R3 => G₀ (p.1 - p.2, p.2) :=
      hmp_sub.quasiMeasurePreserving.ae_eq_comp hG₀_ae
    have hae_comp : AEMeasurable (fun p : R3 × R3 => G (p.1 - p.2, p.2)) (Measure.prod ν volume) :=
      (hG₀_m.comp hmp_sub.measurable).aemeasurable.congr hG₀_comp_ae.symm
    have hcomp_eq : (∫⁻ p, G (p.1 - p.2, p.2) ∂Measure.prod ν volume) = ∫⁻ q, G q ∂Measure.prod ν volume := by
      rw [lintegral_congr_ae hG₀_comp_ae, hmp_sub.lintegral_comp hG₀_m, lintegral_congr_ae hG₀_ae.symm]
    rw [← lintegral_prod _ hae_comp, hcomp_eq, lintegral_prod _ hae_g]
    have hsplit (x : R3) :
        (∫⁻ z, ENNReal.ofReal (h' x ^ (4 / 3 : ℝ) * jitterGaussian ε z) ∂volume) =
          ENNReal.ofReal (h' x ^ (4 / 3 : ℝ)) := by
      have hrew : (fun z : R3 => ENNReal.ofReal (h' x ^ (4 / 3 : ℝ) * jitterGaussian ε z)) =
          fun z => ENNReal.ofReal (h' x ^ (4 / 3 : ℝ)) * ENNReal.ofReal (jitterGaussian ε z) :=
        funext fun z => ENNReal.ofReal_mul (Real.rpow_nonneg (hh'_nn x) _)
      rw [hrew, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← ofReal_integral_eq_lintegral_ofReal (jitterGaussian_integrable ε)
          (ae_of_all _ (jitterGaussian_nonneg ε)),
        jitterGaussian_integral hε, ENNReal.ofReal_one, mul_one]
    dsimp only [G]
    simp_rw [hsplit]
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun x => Real.rpow_nonneg (hh'_nn x) _)).mp hlin

/-! ### 5. `L¹`, Hartree Energy, and `L^{4/3}` Limits as `ε ↓ 0` -/

private theorem l1_translation_tendsto {g : R3 → ℝ} (hgm : Measurable g) (hgi : Integrable g volume)
    {M : ℝ} (hM : ∀ x, g x ∈ Icc 0 M) (hgs : HasCompactSupport g) :
    Tendsto (fun v : R3 => ∫ y : R3, |g (y - v) - g y|) (𝓝 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hmoll := OneSided.S.mollify_L1_tendsto hgm hgi hM hgs
  rw [Metric.tendsto_atTop] at hmoll
  obtain ⟨n, hn⟩ := hmoll (δ / 3) (by linarith)
  have hmn : (∫ y : R3, |OneSided.S.mollify g n y - g y|) < δ / 3 := by
    have h := hn n le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)] at h
    exact h
  let φ : R3 → ℝ := OneSided.S.mollify g n
  have hφ_cont : Continuous φ := (OneSided.S.mollify_contDiff hgi n).continuous
  obtain ⟨R₁, hR₁_pos, hR₁⟩ := OneSided.S.exists_mollify_common_support hgs
  have hφ_cs : HasCompactSupport φ := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) R₁) ?_
    intro x hx
    by_contra hx'
    exact hx ((hR₁ x hx').2 n)
  have hφ_uc : UniformContinuous φ := hφ_cs.uniformContinuous_of_continuous hφ_cont
  have hφ_int : Integrable φ volume := hφ_cont.integrable_of_hasCompactSupport hφ_cs
  let K := Metric.closedBall (0 : R3) (R₁ + 1)
  have hK_fin : (volume : Measure R3) K ≠ ⊤ := ne_of_lt measure_closedBall_lt_top
  let V : ℝ := ((volume : Measure R3) K).toReal
  have hV_nn : 0 ≤ V := ENNReal.toReal_nonneg
  rw [Metric.uniformContinuous_iff] at hφ_uc
  obtain ⟨η, hη_pos, hη⟩ := hφ_uc (δ / (3 * (V + 1))) (by positivity)
  refine Metric.eventually_nhds_iff.mpr ⟨min η 1, lt_min hη_pos zero_lt_one, fun v hv => ?_⟩
  rw [dist_zero_right] at hv
  have hv_η : ‖v‖ < η := hv.trans_le (min_le_left _ _)
  have hv_1 : ‖v‖ < 1 := hv.trans_le (min_le_right _ _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  have htri (y : R3) : |g (y - v) - g y| ≤ |g (y - v) - φ (y - v)| + |φ (y - v) - φ y| + |φ y - g y| := by
    have h1 := abs_sub_le (g (y - v)) (φ (y - v)) (φ y)
    have h2 := abs_sub_le (g (y - v)) (φ y) (g y)
    linarith
  have hi1 : Integrable (fun y : R3 => |g (y - v) - φ (y - v)|) volume := by
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using ((hgi.sub hφ_int).comp_sub_right v).norm
  have hi2 : Integrable (fun y : R3 => |φ (y - v) - φ y|) volume := by
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using ((hφ_int.comp_sub_right v).sub hφ_int).norm
  have hi3 : Integrable (fun y : R3 => |φ y - g y|) volume := by
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using (hφ_int.sub hgi).norm
  have hiL : Integrable (fun y : R3 => |g (y - v) - g y|) volume := by
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using ((hgi.comp_sub_right v).sub hgi).norm
  have hI1 : (∫ y : R3, |g (y - v) - φ (y - v)|) < δ / 3 := by
    have heq : (∫ y : R3, |g (y - v) - φ (y - v)|) = ∫ y : R3, |φ y - g y| := by
      rw [MeasureTheory.integral_sub_right_eq_self (fun y => |g y - φ y|) v]
      refine integral_congr_ae (ae_of_all _ fun y => abs_sub_comm _ _)
    rw [heq]; exact hmn
  have hI2 : (∫ y : R3, |φ (y - v) - φ y|) < δ / 3 := by
    have hbound (y : R3) : |φ (y - v) - φ y| ≤ K.indicator (fun _ => δ / (3 * (V + 1))) y := by
      by_cases hy : y ∈ K
      · rw [indicator_of_mem hy]
        have hdist : dist (y - v) y < η := by
          rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hv_η
        exact (hη hdist).le
      · rw [indicator_of_notMem hy]
        have hy_gt : R₁ + 1 < ‖y‖ := by
          simpa [K, Metric.mem_closedBall, dist_eq_norm] using hy
        have h1 : φ y = 0 := (hR₁ y (by simp [Metric.mem_closedBall, dist_eq_norm]; linarith)).2 n
        have h2 : φ (y - v) = 0 := by
          refine (hR₁ (y - v) ?_).2 n
          simp only [Metric.mem_closedBall, dist_eq_norm, sub_zero, not_le]
          have htri' := norm_sub_norm_le y v
          linarith
        rw [h1, h2, sub_self, abs_zero]
    have hKi : Integrable (K.indicator (fun _ => δ / (3 * (V + 1)))) volume :=
      (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).mpr
        (integrableOn_const hK_fin)
    have hle := integral_mono hi2 hKi hbound
    rw [integral_indicator Metric.isClosed_closedBall.measurableSet, setIntegral_const,
      measureReal_def, smul_eq_mul] at hle
    have hlt : V * (δ / (3 * (V + 1))) < δ / 3 := by
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    exact hle.trans_lt hlt
  have hi12 : Integrable (fun y : R3 => |g (y - v) - φ (y - v)| + |φ (y - v) - φ y|) volume :=
    hi1.add hi2
  have hsum := integral_mono hiL (hi12.add hi3) htri
  dsimp only [Pi.add_apply] at hsum
  rw [integral_add hi12 hi3, integral_add hi1 hi2] at hsum
  linarith

private theorem jitter_l1_tendsto {h' : R3 → ℝ} {R M : ℝ}
    (hh'_m : Measurable h') (hh'_vol : Integrable h' volume)
    (hh'_nn : ∀ x, 0 ≤ h' x) (hh'_cap : ∀ x, h' x ≤ M)
    (hsupp : ∀ x, x ∉ Metric.closedBall (0 : R3) R → h' x = 0) :
    Tendsto (fun ε => ∫ y : R3, |jitterDensity h' ε y - h' y|) (𝓝[>] 0) (𝓝 0) := by
  have hcs : HasCompactSupport h' :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) R) fun x hx =>
      by_contra fun hx' => hx (hsupp x hx')
  have htrans := l1_translation_tendsto hh'_m hh'_vol (fun x => ⟨hh'_nn x, hh'_cap x⟩) hcs
  let F : ℝ → R3 → ℝ := fun ε w => (∫ y : R3, |h' (y - ε • w) - h' y|) * jitterGaussian 1 w
  have hF_bound (ε : ℝ) (w : R3) :
      0 ≤ F ε w ∧ F ε w ≤ (2 * ∫ y : R3, h' y) * jitterGaussian 1 w := by
    refine ⟨mul_nonneg (integral_nonneg fun _ => abs_nonneg _) (jitterGaussian_nonneg 1 w), ?_⟩
    refine mul_le_mul_of_nonneg_right ?_ (jitterGaussian_nonneg 1 w)
    have hle : (∫ y : R3, |h' (y - ε • w) - h' y|) ≤ ∫ y : R3, (h' (y - ε • w) + h' y) := by
      refine integral_mono (by simpa only [Real.norm_eq_abs, Pi.sub_apply] using ((hh'_vol.comp_sub_right (ε • w)).sub hh'_vol).norm)
        ((hh'_vol.comp_sub_right (ε • w)).add hh'_vol) fun y => ?_
      exact (abs_sub _ _).trans (by rw [abs_of_nonneg (hh'_nn _), abs_of_nonneg (hh'_nn _)])
    refine hle.trans_eq ?_
    rw [integral_add (hh'_vol.comp_sub_right (ε • w)) hh'_vol,
      MeasureTheory.integral_sub_right_eq_self h' (ε • w)]
    ring
  have hF_lim : Tendsto (fun ε => ∫ w : R3, F ε w) (𝓝[>] 0) (𝓝 0) := by
    suffices Tendsto (fun ε => ∫ w : R3, F ε w) (𝓝[>] 0) (𝓝 (∫ _w : R3, (0 : ℝ))) by
      simpa only [integral_zero] using this
    refine tendsto_integral_filter_of_dominated_convergence
      (fun w => (2 * ∫ y : R3, h' y) * jitterGaussian 1 w)
      (Eventually.of_forall fun ε => ?_)
      (Eventually.of_forall fun ε => ae_of_all _ fun w => by
        rw [Real.norm_of_nonneg (hF_bound ε w).1]; exact (hF_bound ε w).2)
      ((jitterGaussian_integrable 1).const_mul _) ?_
    · have hm : Measurable (fun p : R3 × R3 => |h' (p.2 - ε • p.1) - h' p.2|) :=
        continuous_abs.measurable.comp
          ((hh'_m.comp (by fun_prop : Measurable fun p : R3 × R3 => p.2 - ε • p.1)).sub
            (hh'_m.comp measurable_snd))
      exact (hm.stronglyMeasurable.integral_prod_right'.measurable.mul
        (jitterGaussian_contDiff 1).continuous.measurable).aestronglyMeasurable
    · refine ae_of_all _ fun w => ?_
      have harg : Tendsto (fun ε : ℝ => ε • w) (𝓝[>] 0) (𝓝 (0 : R3)) := by
        have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
          tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
        simpa only [zero_smul] using hid.smul_const w
      simpa only [F, Function.comp_def, zero_mul] using (htrans.comp harg).mul_const (jitterGaussian 1 w)
  refine squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _)
    (Filter.Eventually.mono self_mem_nhdsWithin fun ε hε => ?_) hF_lim
  -- Upper bound ∫ |hε(y) - h'(y)| dy ≤ ∫ F ε w dw via Fubini/Tonelli.
  have hpt (y : R3) : |jitterDensity h' ε y - h' y| ≤
      ∫ w : R3, |h' (y - ε • w) - h' y| * jitterGaussian 1 w := by
    have hconst : h' y = ∫ w : R3, h' y * jitterGaussian 1 w := by
      rw [integral_const_mul, jitterGaussian_integral zero_lt_one, mul_one]
    have hint1 : Integrable (fun w : R3 => h' (y - ε • w) * jitterGaussian 1 w) volume := by
      have hMnn : 0 ≤ M := (hh'_nn 0).trans (hh'_cap 0)
      refine ((jitterGaussian_integrable 1).const_mul M).mono' ?_ (ae_of_all _ fun w => ?_)
      · exact ((hh'_m.comp (by fun_prop : Measurable fun w : R3 => y - ε • w)).mul
          (jitterGaussian_contDiff 1).continuous.measurable).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (mul_nonneg (hh'_nn _) (jitterGaussian_nonneg 1 w))]
        exact mul_le_mul_of_nonneg_right (hh'_cap _) (jitterGaussian_nonneg 1 w)
    have hint2 : Integrable (fun w : R3 => h' y * jitterGaussian 1 w) volume :=
      (jitterGaussian_integrable 1).const_mul (h' y)
    have hdiff_eq : jitterDensity h' ε y - h' y =
        ∫ w : R3, (h' (y - ε • w) - h' y) * jitterGaussian 1 w := by
      calc jitterDensity h' ε y - h' y
          = (∫ w : R3, h' (y - ε • w) * jitterGaussian 1 w) - ∫ w : R3, h' y * jitterGaussian 1 w := by
            rw [jitterDensity_eq_unit hε y, ← hconst]
        _ = ∫ w : R3, (h' (y - ε • w) * jitterGaussian 1 w - h' y * jitterGaussian 1 w) :=
            (integral_sub hint1 hint2).symm
        _ = ∫ w : R3, (h' (y - ε • w) - h' y) * jitterGaussian 1 w :=
            integral_congr_ae (ae_of_all _ fun w => by ring)
    rw [hdiff_eq]
    refine abs_integral_le_integral_abs.trans_eq ?_
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    dsimp only
    rw [abs_mul, abs_of_nonneg (jitterGaussian_nonneg 1 w)]
  have hprod_int : Integrable (fun p : R3 × R3 => |h' (p.1 - ε • p.2) - h' p.1| * jitterGaussian 1 p.2)
      (Measure.prod volume volume) := by
    have hm : Measurable (fun p : R3 × R3 => |h' (p.1 - ε • p.2) - h' p.1| * jitterGaussian 1 p.2) :=
      (continuous_abs.measurable.comp
        ((hh'_m.comp (by fun_prop : Measurable fun p : R3 × R3 => p.1 - ε • p.2)).sub
          (hh'_m.comp measurable_fst))).mul
        ((jitterGaussian_contDiff 1).continuous.measurable.comp measurable_snd)
    refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr ⟨ae_of_all _ fun w => ?_, ?_⟩
    · dsimp only
      have h1 : Integrable (fun y : R3 => |h' (y - ε • w) - h' y|) volume := by
        simpa only [Real.norm_eq_abs, Pi.sub_apply] using ((hh'_vol.comp_sub_right (ε • w)).sub hh'_vol).norm
      exact h1.mul_const _
    · refine ((jitterGaussian_integrable 1).const_mul (2 * ∫ y : R3, h' y)).mono' ?_ (ae_of_all _ fun w => ?_)
      · exact (hm.stronglyMeasurable.norm.integral_prod_left'.measurable).aestronglyMeasurable
      · have hnn (y : R3) : ‖|h' (y - ε • w) - h' y| * jitterGaussian 1 w‖ =
            |h' (y - ε • w) - h' y| * jitterGaussian 1 w :=
          Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (jitterGaussian_nonneg 1 w))
        simp_rw [hnn, integral_mul_const]
        rw [Real.norm_of_nonneg (hF_bound ε w).1]
        exact (hF_bound ε w).2
  have hhε_int_l1 : Integrable (fun y : R3 => |jitterDensity h' ε y - h' y|) volume := by
    refine hprod_int.integral_prod_left.mono' ?_ (ae_of_all _ fun y => ?_)
    · have hm_hε : Measurable (jitterDensity h' ε) := by
        unfold jitterDensity
        have hm : Measurable (fun p : R3 × R3 => h' p.2 * jitterGaussian ε (p.1 - p.2)) :=
          (hh'_m.comp measurable_snd).mul
            ((jitterGaussian_contDiff ε).continuous.measurable.comp (measurable_fst.sub measurable_snd))
        exact hm.stronglyMeasurable.integral_prod_right'.measurable
      exact (continuous_abs.measurable.comp (hm_hε.sub hh'_m)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (abs_nonneg _)]
      exact hpt y
  calc (∫ y : R3, |jitterDensity h' ε y - h' y|)
      ≤ ∫ y : R3, (∫ w : R3, |h' (y - ε • w) - h' y| * jitterGaussian 1 w) :=
        integral_mono hhε_int_l1 hprod_int.integral_prod_left hpt
    _ = ∫ p : R3 × R3, |h' (p.1 - ε • p.2) - h' p.1| * jitterGaussian 1 p.2 ∂(Measure.prod volume volume) :=
        (integral_prod _ hprod_int).symm
    _ = ∫ w : R3, (∫ y : R3, |h' (y - ε • w) - h' y| * jitterGaussian 1 w) :=
        integral_prod_symm _ hprod_int
    _ = ∫ w : R3, F ε w := by
        refine integral_congr_ae (ae_of_all _ fun w => integral_mul_const _ _)

private lemma norm_rpow_four_thirds_sub_le {M a b : ℝ} (ha : a ∈ Icc 0 M) (hb : b ∈ Icc 0 M) :
    |a ^ (4 / 3 : ℝ) - b ^ (4 / 3 : ℝ)| ≤ ((4 / 3 : ℝ) * M ^ (1 / 3 : ℝ)) * |a - b| := by
  let p : ℝ → ℝ := fun u => u ^ (4 / 3 : ℝ)
  have hp (u : ℝ) : HasDerivAt p ((4 / 3 : ℝ) * u ^ (1 / 3 : ℝ)) u := by
    have he : (4 / 3 : ℝ) - 1 = 1 / 3 := by norm_num
    simpa only [he] using Real.hasDerivAt_rpow_const (x := u) (p := (4 / 3 : ℝ)) (Or.inr (by norm_num))
  have h := (convex_Icc 0 M).norm_image_sub_le_of_norm_deriv_le
    (fun u _ => (hp u).differentiableAt) (fun u hu => by
      rw [(hp u).deriv, Real.norm_of_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hu.1 _))]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hu.1 hu.2 (by norm_num)) (by norm_num))
    hb ha
  simpa only [Real.norm_eq_abs] using h

/-! ### 6. Main Lemma 0d Wiring (`l0d_of`) and Unconditional Instantiation (`l0d`) -/

/-- R1 wiring: derives `T2L0dStatement` from `T2L0aStatement` and `T2L0bStatement`. -/
theorem l0d_of (h0a : T2L0aStatement) (h0b : T2L0bStatement) : T2L0dStatement := by
  intro N P' h' R M hN hR hM hS' hsuppP hcap
  have : IsProbabilityMeasure P' := hS'.prob
  obtain ⟨hh'_int, hh'_43, hh'_nn, _, hmass', _, _, _, ⟨h₀, hh₀_m, hh₀_nn, hh'_ae, _⟩⟩ := h0a.1 hS'
  have hh'_vol : Integrable h' volume := by
    rw [vol_eq_smul_raw]; exact hh'_int.smul_measure ENNReal.ofReal_ne_top
  have hmass_vol : (∫ x : R3, h' x) = (N : ℝ) / c ^ 3 := by
    have hm := hmass'.2
    change (∫ x : R3, h' x ∂(ENNReal.ofReal (c ^ 3) • volume)) = (N : ℝ) at hm
    rw [integral_smul_measure, ENNReal.toReal_ofReal (pow_nonneg c_pos.le 3), smul_eq_mul] at hm
    exact (eq_div_iff (pow_ne_zero 3 c_pos.ne')).mpr (by linarith)
  have hsupp_h' := support_of_configBall h0a hS' hsuppP
  obtain ⟨hpair_fixed, hpair_lim⟩ := jitter_pairEnergy_bounds hS'
  have hfixed (ε : ℝ) (hε : 0 < ε) :
      let Pε := jitterLaw P' ε
      let hε := jitterDensity h' ε
      let pε := jitterJointDensity P' ε
      (∀ y : R3, Integrable (fun x => h' x * jitterGaussian ε (y - x)) volume) ∧
      (∀ Y : Config N, Integrable (fun X => ∏ i : Fin N, jitterGaussian ε (Y i - X i)) P') ∧
      ContDiff ℝ ⊤ pε ∧ (∀ Y, 0 ≤ pε Y) ∧ Integrable pε (πVol N) ∧
      Pε = (πVol N).withDensity (fun Y => ENNReal.ofReal (pε Y)) ∧
      SmoothLaw Pε ∧ PositiveSchwartz hε ∧ PositiveDensity hε M (jitterDecay N R ε) ∧
      RawState Pε hε ∧ raw.mass hε = (N : ℝ) ∧ (∀ y, hε y ≤ M) ∧
      pairEnergy Pε ≤ pairEnergy P' ∧ raw.power hε ≤ raw.power h' := by
    dsimp only
    obtain ⟨hp_int_Y, hp_cd, hp_nn, hp_int, hP_wd, hP_sm⟩ := jitterJoint_smooth_and_law hsuppP hε
    obtain ⟨hh_int_y, hh_leM, hh_sch, hh_pd⟩ :=
      jitterDensity_regularity hN hR hM hε hh'_nn hcap hh'_vol hmass_vol hsupp_h'
    have hmargε := jitter_rawMarginal h0a hS' hε hh_int_y
    obtain ⟨hhε_int, hhε_43, _⟩ := X.densityIntegrability hh_pd
    obtain ⟨hpair_int, _, hpair_le⟩ := hpair_fixed ε hε
    have : IsProbabilityMeasure (jitterNoise N ε) := jitterNoise_prob N hε
    have hPε_prob : IsProbabilityMeasure (jitterLaw P' ε) := by
      constructor
      have hadd_m : Measurable (fun p : Config N × Config N => fun i => p.1 i + p.2 i) :=
        Measurable.of_eval fun i => by fun_prop
      rw [jitterLaw, Measure.map_apply hadd_m MeasurableSet.univ, preimage_univ, measure_univ]
    have hPε_ne : ∀ i j : Fin N, i ≠ j → ∀ᵐ Y ∂(jitterLaw P' ε), Y i ≠ Y j := fun i j hij => by
      rw [ae_iff]
      have hset : {Y : Config N | ¬ Y i ≠ Y j} = {Y : Config N | Y i = Y j} := by ext Y; simp
      rw [hset, hP_wd, withDensity_apply _ (isClosed_eq (continuous_apply i) (continuous_apply j)).measurableSet,
        Measure.restrict_eq_zero.mpr (piVol_diag_zero hij), lintegral_zero_measure]
    have hSε : RawState (jitterLaw P' ε) (jitterDensity h' ε) :=
      h0a.2.1 hPε_prob (fun y => (hh_pd.pos y).le) hhε_int hhε_43 hPε_ne hpair_int hmargε
    have hmassε : raw.mass (jitterDensity h' ε) = (N : ℝ) := (h0a.1 hSε).2.2.2.2.1.2
    have hpowε : raw.power (jitterDensity h' ε) ≤ raw.power h' :=
      jitter_power_le hε hh'_nn hcap hh'_int hh'_43 hhε_43 hh_int_y
    exact ⟨hh_int_y, hp_int_Y, hp_cd, hp_nn, hp_int, hP_wd, hP_sm, hh_sch, hh_pd,
      hSε, hmassε, hh_leM, hpair_le, hpowε⟩
  -- Build a Borel, compactly supported, `[0, M]`-valued representative `h₀'` a.e. equal to `h'`.
  let h₀' : R3 → ℝ := (Metric.closedBall (0 : R3) R).indicator (fun x => min (h₀ x) M)
  have hh₀'_m : Measurable h₀' :=
    (hh₀_m.min measurable_const).indicator Metric.isClosed_closedBall.measurableSet
  have hh₀'_nn (x : R3) : 0 ≤ h₀' x :=
    indicator_nonneg (fun y _ => le_min (hh₀_nn y) hM.le) x
  have hh₀'_cap (x : R3) : h₀' x ≤ M := by
    by_cases hx : x ∈ Metric.closedBall (0 : R3) R
    · dsimp [h₀']; rw [indicator_of_mem hx]; exact min_le_right _ _
    · dsimp [h₀']; rw [indicator_of_notMem hx]; exact hM.le
  have hh₀'_supp (x : R3) (hx : x ∉ Metric.closedBall (0 : R3) R) : h₀' x = 0 :=
    indicator_of_notMem hx _
  have hh'_ae_vol : h' =ᵐ[volume] h₀ := by
    rw [Filter.EventuallyEq, ae_iff] at hh'_ae ⊢
    rw [vol_eq_smul_raw, smul_apply, smul_eq_mul, hh'_ae, mul_zero]
  have hh'_eq_h₀'_vol : h' =ᵐ[volume] h₀' := by
    filter_upwards [hh'_ae_vol, hsupp_h'] with x hxe hxs
    dsimp [h₀']
    by_cases hxb : x ∈ Metric.closedBall (0 : R3) R
    · rw [indicator_of_mem hxb, ← hxe, min_eq_left (hcap x)]
    · rw [indicator_of_notMem hxb, hxs hxb]
  have hh'_eq_h₀'_nu : h' =ᵐ[ν] h₀' := by
    rw [Filter.EventuallyEq, ae_iff] at hh'_eq_h₀'_vol ⊢
    change (ENNReal.ofReal (c ^ 3) • volume) _ = 0
    rw [smul_apply, smul_eq_mul, hh'_eq_h₀'_vol, mul_zero]
  have hh₀'_vol : Integrable h₀' volume := hh'_vol.congr hh'_eq_h₀'_vol
  have hjd_eq (ε : ℝ) (y : R3) : jitterDensity h' ε y = jitterDensity h₀' ε y := by
    unfold jitterDensity
    exact integral_congr_ae (hh'_eq_h₀'_vol.mono fun x hx => by dsimp only; rw [hx])
  have hl1_vol := jitter_l1_tendsto hh₀'_m hh₀'_vol hh₀'_nn hh₀'_cap hh₀'_supp
  have hl1_nu : Tendsto (fun ε => oneNorm ν (jitterDensity h' ε - h')) (𝓝[>] 0) (𝓝 0) := by
    have heq (ε : ℝ) : oneNorm ν (jitterDensity h' ε - h') =
        c ^ 3 * ∫ y : R3, |jitterDensity h₀' ε y - h₀' y| := by
      unfold oneNorm
      change (∫ y : R3, |jitterDensity h' ε y - h' y| ∂(ENNReal.ofReal (c ^ 3) • volume)) = _
      rw [integral_smul_measure, ENNReal.toReal_ofReal (pow_nonneg c_pos.le 3), smul_eq_mul]
      congr 1
      refine integral_congr_ae (hh'_eq_h₀'_vol.mono fun y hy => by dsimp only; rw [hjd_eq ε y, hy])
    simp_rw [heq]
    simpa only [mul_zero] using hl1_vol.const_mul (c ^ 3)
  have henergy_lim : Tendsto (fun ε => raw.energy (jitterDensity h' ε)) (𝓝[>] 0) (𝓝 (raw.energy h')) := by
    rw [tendsto_iff_dist_tendsto_zero]
    let C : ℝ := (5 / 4) * (2 * M) ^ (1 / 3 : ℝ) * (2 * (N : ℝ)) ^ (2 / 3 : ℝ)
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
      (Filter.Eventually.mono self_mem_nhdsWithin fun ε hε => ?_)
      (by simpa only [mul_zero] using hl1_nu.const_mul C)
    obtain ⟨_, _, _, _, _, _, _, _, hh_pd, hSε, hmassε, hh_leM, _, _⟩ := hfixed ε hε
    obtain ⟨hhε_int, _⟩ := X.densityIntegrability hh_pd
    have h04 := h0b.2.1 hhε_int hh'_int
      ⟨M, ae_of_all _ fun y => by rw [abs_of_nonneg (hh_pd.pos y).le]; exact hh_leM y⟩
      ⟨M, ae_of_all _ fun y => by rw [abs_of_nonneg (hh'_nn y)]; exact hcap y⟩
      (by linarith : 0 ≤ 2 * M)
      (ae_of_all _ fun y => by
        rw [abs_of_nonneg (add_nonneg (hh_pd.pos y).le (hh'_nn y))]
        linarith [hh_leM y, hcap y])
    have hsum_norm : oneNorm ν (jitterDensity h' ε + h') = 2 * (N : ℝ) := by
      unfold oneNorm
      have heq : (fun y => |(jitterDensity h' ε + h') y|) = fun y => jitterDensity h' ε y + h' y :=
        funext fun y => abs_of_nonneg (add_nonneg (hh_pd.pos y).le (hh'_nn y))
      rw [heq, integral_add hhε_int hh'_int]
      have hm1 : (∫ y, jitterDensity h' ε y ∂ν) = (N : ℝ) := hmassε
      have hm2 : (∫ y, h' y ∂ν) = (N : ℝ) := hmass'.2
      linarith
    rw [Real.dist_eq]
    simpa only [hsum_norm, C] using h04.2.2.2.2
  have hpower_lim : Tendsto (fun ε => raw.power (jitterDensity h' ε)) (𝓝[>] 0) (𝓝 (raw.power h')) := by
    rw [tendsto_iff_dist_tendsto_zero]
    let C : ℝ := (4 / 3 : ℝ) * M ^ (1 / 3 : ℝ)
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
      (Filter.Eventually.mono self_mem_nhdsWithin fun ε hε => ?_)
      (by simpa only [mul_zero] using hl1_nu.const_mul C)
    obtain ⟨_, _, _, _, _, _, _, _, hh_pd, _, _, hh_leM, _, _⟩ := hfixed ε hε
    obtain ⟨hhε_int, hhε_43, _⟩ := X.densityIntegrability hh_pd
    rw [Real.dist_eq, Units.power, Units.power, ← integral_sub hhε_43 hh'_43, ← Real.norm_eq_abs]
    have h1 : ‖∫ y, (jitterDensity h' ε y ^ (4 / 3 : ℝ) - h' y ^ (4 / 3 : ℝ)) ∂ν‖ ≤
        ∫ y, C * |jitterDensity h' ε y - h' y| ∂ν := by
      refine norm_integral_le_of_norm_le ((hhε_int.sub hh'_int).norm.const_mul C)
        (ae_of_all _ fun y => ?_)
      rw [Real.norm_eq_abs]
      exact norm_rpow_four_thirds_sub_le ⟨(hh_pd.pos y).le, hh_leM y⟩ ⟨hh'_nn y, hcap y⟩
    refine h1.trans_eq ?_
    rw [integral_const_mul]; rfl
  exact ⟨hfixed, hpair_lim, hl1_nu, henergy_lim, hpower_lim⟩

/-- Unconditional Lemma 0d (`T2L0dStatement`). -/
theorem l0d : T2L0dStatement := l0d_of l0a l0b

end

end LiebOxford.Blueprint.T2.A