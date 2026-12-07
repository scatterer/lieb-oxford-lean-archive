import LO_T2_Statement
import LO_C0_W_Coulomb

/-!
# Lemma 0a (`T2L0aStatement`)

Proves the raw-state marginal measure identity, extended and signed test formulas (0.1)
without assuming Borel measurability of signed test functions, Borel representative extraction,
the converse from `RawMarginal`, physical-to-raw dilation transfer (0.2), and the `N = 0` case.
-/

open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology
open LiebOxford.BlueprintVerify.ObstacleLift
open LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw phys)

namespace LiebOxford.Blueprint.T2.A

noncomputable section

local notation "ν" => Units.raw.space

private theorem lintegral_finset_sum_measure_aux {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (f : α → ℝ≥0∞) :
    (∫⁻ x, f x ∂(∑ i ∈ s, μ i)) = ∑ i ∈ s, ∫⁻ x, f x ∂(μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, lintegral_add_measure, ih]

private theorem measure_finset_sum_apply_aux {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

private theorem marginal_measure_of_nbody {N : ℕ} {P : Measure (Config N)} {ρ : R3 → ℝ}
    (hS : NBodyState N P ρ) :
    (∑ i : Fin N, Measure.map (fun X : Config N => X i) P) =
      volume.withDensity (fun x => ENNReal.ofReal (ρ x)) := by
  have : IsProbabilityMeasure P := hS.prob
  ext A hA
  rw [measure_finset_sum_apply_aux, withDensity_apply _ hA]
  let f : R3 → ℝ := A.indicator (fun _ => (1 : ℝ))
  have hf_meas : Measurable f := measurable_const.indicator hA
  have hrf_int : Integrable (fun x => ρ x * f x) volume := by
    refine hS.rho_integrable.mono'
      (hS.rho_integrable.aestronglyMeasurable.mul hf_meas.aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    dsimp [f]
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx, mul_one, abs_of_nonneg (hS.rho_nonneg x)]
    · rw [indicator_of_notMem hx, mul_zero, abs_zero]
      exact hS.rho_nonneg x
  have hms := hS.marginal_sum f hrf_int
  have hfi_int (i : Fin N) : Integrable (fun X : Config N => f (X i)) P := by
    refine (integrable_const (1 : ℝ)).mono'
      (hf_meas.comp (measurable_pi_apply i)).aestronglyMeasurable (ae_of_all _ fun X => ?_)
    dsimp [f]
    by_cases hx : X i ∈ A <;> simp [hx]
  have hLHS_real : (∫ X : Config N, (∑ i : Fin N, f (X i)) ∂P) =
      ∑ i : Fin N, (Measure.map (fun X : Config N => X i) P A).toReal := by
    rw [integral_finsetSum _ fun i _ => hfi_int i]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hpre : (fun X : Config N => f (X i)) =
        ((fun X : Config N => X i) ⁻¹' A).indicator (fun _ => (1 : ℝ)) := by
      funext X; dsimp [f]
      by_cases hx : X i ∈ A <;> simp [hx]
    rw [hpre, integral_indicator (measurable_pi_apply i hA), setIntegral_const, smul_eq_mul,
      mul_one, measureReal_def, Measure.map_apply (measurable_pi_apply i) hA]
  have hRHS_real : (∫ x : R3, ρ x * f x) = ∫ x in A, ρ x := by
    have heq : (fun x : R3 => ρ x * f x) = A.indicator ρ := by
      funext x; dsimp [f]
      by_cases hx : x ∈ A <;> simp [hx]
    rw [heq, integral_indicator hA]
  rw [hLHS_real, hRHS_real] at hms
  have hLHS_enn : (∑ i : Fin N, Measure.map (fun X : Config N => X i) P A) =
      ENNReal.ofReal (∑ i : Fin N, (Measure.map (fun X : Config N => X i) P A).toReal) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ENNReal.ofReal_toReal]
    rw [Measure.map_apply (measurable_pi_apply i) hA]
    exact measure_ne_top P _
  rw [hLHS_enn, hms, ofReal_integral_eq_lintegral_ofReal hS.rho_integrable.integrableOn
    (ae_of_all _ hS.rho_nonneg)]

private theorem rawMarginal_of_rawState {N : ℕ} {P : Measure (Config N)} {h : R3 → ℝ}
    (hS : RawState P h) : RawMarginal P h := by
  unfold RawMarginal
  rw [marginal_measure_of_nbody hS]
  ext A hA
  rw [withDensity_apply _ hA, withDensity_apply _ hA, Units.space, Measure.restrict_smul,
    lintegral_smul_measure, smul_eq_mul, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun hA fun x _ => ?_
  unfold Units.dxDensity
  rw [ENNReal.ofReal_mul (pow_nonneg c_pos.le 3)]

private theorem extended_test_of_rawMarginal {N : ℕ} {P : Measure (Config N)} {h : R3 → ℝ}
    (hhNN : ∀ x, 0 ≤ h x) (hhInt : Integrable h ν) (hMarg : RawMarginal P h)
    (G : R3 → ℝ≥0∞) (hG : Measurable G) :
    (∫⁻ X, ∑ i : Fin N, G (X i) ∂P) = ∫⁻ x, ENNReal.ofReal (h x) * G x ∂ν := by
  let h₀ : R3 → ℝ := fun x => max (hhInt.aestronglyMeasurable.mk h x) 0
  have hh0_meas : Measurable h₀ :=
    hhInt.aestronglyMeasurable.stronglyMeasurable_mk.measurable.max measurable_const
  have hh_ae : h =ᵐ[ν] h₀ := hhInt.aestronglyMeasurable.ae_eq_mk.mono fun x hx => by
    dsimp [h₀]; rw [← hx, max_eq_left (hhNN x)]
  have hwd : Measure.withDensity ν (fun x => ENNReal.ofReal (h x)) =
      Measure.withDensity ν (fun x => ENNReal.ofReal (h₀ x)) :=
    withDensity_congr_ae (hh_ae.mono fun x hx => by dsimp only; rw [hx])
  calc
    (∫⁻ X, ∑ i : Fin N, G (X i) ∂P)
        = ∑ i : Fin N, ∫⁻ X, G (X i) ∂P :=
          lintegral_finsetSum _ fun i _ => hG.comp (measurable_pi_apply i)
    _ = ∑ i : Fin N, ∫⁻ x, G x ∂(Measure.map (fun X : Config N => X i) P) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          exact (lintegral_map hG (measurable_pi_apply i)).symm
    _ = ∫⁻ x, G x ∂(∑ i : Fin N, Measure.map (fun X : Config N => X i) P) :=
          (lintegral_finset_sum_measure_aux _ _ _).symm
    _ = ∫⁻ x, G x ∂(Measure.withDensity ν (fun x => ENNReal.ofReal (h₀ x))) := by
          rw [hMarg, hwd]
    _ = ∫⁻ x, ENNReal.ofReal (h₀ x) * G x ∂ν :=
          lintegral_withDensity_eq_lintegral_mul _ hh0_meas.ennreal_ofReal hG
    _ = ∫⁻ x, ENNReal.ofReal (h x) * G x ∂ν :=
          lintegral_congr_ae (hh_ae.mono fun x hx => by dsimp only; rw [hx])

private theorem ae_notMem_of_rawMarginal {N : ℕ} {P : Measure (Config N)} {h : R3 → ℝ}
    (hhNN : ∀ x, 0 ≤ h x) (hhInt : Integrable h ν) (hMarg : RawMarginal P h)
    {E : Set R3} (hE : MeasurableSet E) (hzero : ∀ᵐ x ∂ν, x ∈ E → h x = 0) :
    ∀ᵐ X : Config N ∂P, ∀ i : Fin N, X i ∉ E := by
  let G : R3 → ℝ≥0∞ := E.indicator (fun _ => 1)
  have hG : Measurable G := measurable_const.indicator hE
  have hEq := extended_test_of_rawMarginal hhNN hhInt hMarg G hG
  have hRHS : (∫⁻ x, ENNReal.ofReal (h x) * G x ∂ν) = 0 := by
    rw [lintegral_eq_zero_iff' (by
      have h0 : (fun x => ENNReal.ofReal (h x) * G x) =ᵐ[ν] 0 := by
        filter_upwards [hzero] with x hx
        dsimp [G]
        by_cases hxE : x ∈ E
        · simp [hxE, hx hxE]
        · simp [hxE]
      exact (aemeasurable_const.congr h0.symm))]
    filter_upwards [hzero] with x hx
    dsimp [G]
    by_cases hxE : x ∈ E
    · simp [hxE, hx hxE]
    · simp [hxE]
  rw [hRHS] at hEq
  have hsum_meas : Measurable (fun X : Config N => ∑ i : Fin N, G (X i)) :=
    Finset.measurable_sum _ fun i _ => hG.comp (measurable_pi_apply i)
  have hae0 : (fun X : Config N => ∑ i : Fin N, G (X i)) =ᵐ[P] 0 :=
    (lintegral_eq_zero_iff hsum_meas).mp hEq
  filter_upwards [hae0] with X hX i hi
  have hle : (1 : ℝ≥0∞) ≤ ∑ j : Fin N, G (X j) := by
    calc (1 : ℝ≥0∞) = G (X i) := by simp [G, hi]
      _ ≤ ∑ j : Fin N, G (X j) :=
          Finset.single_le_sum (f := fun j => G (X j)) (fun _ _ => zero_le) (Finset.mem_univ i)
  change (∑ j : Fin N, G (X j)) = 0 at hX
  rw [hX] at hle
  exact absurd hle (by simp)

private theorem nonneg_test_of_rawMarginal {N : ℕ} {P : Measure (Config N)} {h : R3 → ℝ}
    (hhNN : ∀ x, 0 ≤ h x) (hhInt : Integrable h ν) (hMarg : RawMarginal P h)
    {g : R3 → ℝ} (hgM : Measurable g) (hgNN : ∀ x, 0 ≤ g x)
    (hgInt : Integrable (fun x => h x * g x) ν) :
    Integrable (fun X : Config N => ∑ i : Fin N, g (X i)) P ∧
    (∫ X : Config N, ∑ i : Fin N, g (X i) ∂P) = ∫ x, h x * g x ∂ν := by
  have hEq := extended_test_of_rawMarginal hhNN hhInt hMarg (fun x => ENNReal.ofReal (g x))
    hgM.ennreal_ofReal
  have hLHS_rew : (fun X : Config N => ∑ i : Fin N, ENNReal.ofReal (g (X i))) =
      fun X => ENNReal.ofReal (∑ i : Fin N, g (X i)) := by
    funext X
    exact (ENNReal.ofReal_sum_of_nonneg fun i _ => hgNN (X i)).symm
  have hRHS_rew : (fun x : R3 => ENNReal.ofReal (h x) * ENNReal.ofReal (g x)) =
      fun x => ENNReal.ofReal (h x * g x) := by
    funext x
    exact (ENNReal.ofReal_mul (hhNN x)).symm
  rw [hLHS_rew, hRHS_rew, ← ofReal_integral_eq_lintegral_ofReal hgInt
    (ae_of_all _ fun x => mul_nonneg (hhNN x) (hgNN x))] at hEq
  have hsum_meas : Measurable (fun X : Config N => ∑ i : Fin N, g (X i)) :=
    Finset.measurable_sum _ fun i _ => hgM.comp (measurable_pi_apply i)
  have hsum_nn (X : Config N) : 0 ≤ ∑ i : Fin N, g (X i) :=
    Finset.sum_nonneg fun i _ => hgNN (X i)
  have hInt : Integrable (fun X : Config N => ∑ i : Fin N, g (X i)) P := by
    refine ⟨hsum_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hsum_nn), hEq]
    exact ENNReal.ofReal_lt_top
  refine ⟨hInt, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ hsum_nn)] at hEq
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hsum_nn)
    (integral_nonneg fun x => mul_nonneg (hhNN x) (hgNN x))).mp hEq

private theorem signed_test_of_rawMarginal {N : ℕ} {P : Measure (Config N)} {h : R3 → ℝ}
    (hhNN : ∀ x, 0 ≤ h x) (hhInt : Integrable h ν) (hMarg : RawMarginal P h)
    (G : R3 → ℝ) (hGInt : Integrable (fun x => h x * G x) ν) :
    Integrable (fun X : Config N => ∑ i : Fin N, G (X i)) P ∧
    (∫ X : Config N, ∑ i : Fin N, G (X i) ∂P) = ∫ x, h x * G x ∂ν := by
  let h₀ : R3 → ℝ := fun x => max (hhInt.aestronglyMeasurable.mk h x) 0
  have hh0_meas : Measurable h₀ :=
    hhInt.aestronglyMeasurable.stronglyMeasurable_mk.measurable.max measurable_const
  have hh_ae : h =ᵐ[ν] h₀ := hhInt.aestronglyMeasurable.ae_eq_mk.mono fun x hx => by
    dsimp [h₀]; rw [← hx, max_eq_left (hhNN x)]
  let p₀ : R3 → ℝ := hGInt.aestronglyMeasurable.mk (fun x => h x * G x)
  have hp0_meas : Measurable p₀ := hGInt.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hp_ae : (fun x => h x * G x) =ᵐ[ν] p₀ := hGInt.aestronglyMeasurable.ae_eq_mk
  let G₀ : R3 → ℝ := fun x => if 0 < h₀ x then p₀ x / h₀ x else 0
  have hG0_meas : Measurable G₀ :=
    Measurable.ite (measurableSet_lt measurable_const hh0_meas) (hp0_meas.div hh0_meas) measurable_const
  let N1 : Set R3 := toMeasurable ν {x | h x ≠ h₀ x}
  let N2 : Set R3 := toMeasurable ν {x | h x * G x ≠ p₀ x}
  let E : Set R3 := N1 ∪ N2 ∪ {x | h₀ x ≤ 0}
  have hE_meas : MeasurableSet E :=
    ((measurableSet_toMeasurable _ _).union (measurableSet_toMeasurable _ _)).union
      (measurableSet_le hh0_meas measurable_const)
  have hN1_zero : ν N1 = 0 := by rw [measure_toMeasurable]; exact ae_iff.mp hh_ae
  have hN2_zero : ν N2 = 0 := by rw [measure_toMeasurable]; exact ae_iff.mp hp_ae
  have hE_zero : ∀ᵐ x ∂ν, x ∈ E → h x = 0 := by
    filter_upwards [compl_mem_ae_iff.mpr hN1_zero, compl_mem_ae_iff.mpr hN2_zero] with x hx1 hx2 hxE
    have hxeq : h x = h₀ x := by
      by_contra hne; exact hx1 (subset_toMeasurable ν _ hne)
    rcases hxE with (h1 | h2) | hle
    · exact False.elim (hx1 h1)
    · exact False.elim (hx2 h2)
    · exact le_antisymm (hxeq.trans_le hle) (hhNN x)
  have hP_avoid := ae_notMem_of_rawMarginal hhNN hhInt hMarg hE_meas hE_zero
  have hP_ae : (fun X : Config N => ∑ i : Fin N, G (X i)) =ᵐ[P]
      fun X : Config N => ∑ i : Fin N, G₀ (X i) := by
    filter_upwards [hP_avoid] with X hX
    refine Finset.sum_congr rfl fun i _ => ?_
    have hni := hX i
    simp only [E, mem_union, mem_ofPred_eq, not_or, not_le] at hni
    have hxeq : h (X i) = h₀ (X i) := by
      by_contra hne; exact hni.1.1 (subset_toMeasurable ν _ hne)
    have hpeq : h (X i) * G (X i) = p₀ (X i) := by
      by_contra hne; exact hni.1.2 (subset_toMeasurable ν _ hne)
    have hpos : 0 < h₀ (X i) := hni.2
    dsimp [G₀]
    rw [ite_eq_left hpos, ← hpeq, hxeq, mul_div_cancel_left₀ _ hpos.ne']
  have hnu_ae : (fun x => h x * G₀ x) =ᵐ[ν] fun x => h x * G x := by
    filter_upwards [hh_ae, hp_ae] with x hx hp
    dsimp [G₀]
    by_cases hpos : 0 < h₀ x
    · rw [ite_eq_left hpos, ← hp, hx, mul_div_cancel_left₀ _ hpos.ne']
    · have hh0_eq : h₀ x = 0 := le_antisymm (not_lt.mp hpos) (le_max_right _ _)
      rw [ite_eq_right hpos, mul_zero, hx, hh0_eq, zero_mul]
  let Gpos : R3 → ℝ := fun x => max (G₀ x) 0
  let Gneg : R3 → ℝ := fun x => max (-G₀ x) 0
  have hGpos_m : Measurable Gpos := hG0_meas.max measurable_const
  have hGneg_m : Measurable Gneg := hG0_meas.neg.max measurable_const
  have hG0_int : Integrable (fun x => h x * G₀ x) ν := hGInt.congr hnu_ae.symm
  have hGpos_int : Integrable (fun x => h x * Gpos x) ν := by
    refine hG0_int.norm.mono'
      (hhInt.aestronglyMeasurable.mul hGpos_m.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hhNN x) (le_max_right _ _)), norm_mul,
      Real.norm_of_nonneg (hhNN x), Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (max_le (le_abs_self _) (abs_nonneg _)) (hhNN x)
  have hGneg_int : Integrable (fun x => h x * Gneg x) ν := by
    refine hG0_int.norm.mono'
      (hhInt.aestronglyMeasurable.mul hGneg_m.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hhNN x) (le_max_right _ _)), norm_mul,
      Real.norm_of_nonneg (hhNN x), Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (max_le (neg_le_abs _) (abs_nonneg _)) (hhNN x)
  obtain ⟨hp_int, hp_eq⟩ :=
    nonneg_test_of_rawMarginal hhNN hhInt hMarg hGpos_m (fun _ => le_max_right _ _) hGpos_int
  obtain ⟨hn_int, hn_eq⟩ :=
    nonneg_test_of_rawMarginal hhNN hhInt hMarg hGneg_m (fun _ => le_max_right _ _) hGneg_int
  have hG0_split (x : R3) : G₀ x = Gpos x - Gneg x := by
    dsimp [Gpos, Gneg]
    rcases le_total (G₀ x) 0 with hle | hge
    · rw [max_eq_right hle, max_eq_left (neg_nonneg.mpr hle)]; ring
    · rw [max_eq_left hge, max_eq_right (neg_nonpos.mpr hge)]; ring
  have hsum_split : (fun X : Config N => ∑ i : Fin N, G₀ (X i)) =
      fun X => (∑ i : Fin N, Gpos (X i)) - ∑ i : Fin N, Gneg (X i) := by
    funext X
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => hG0_split (X i)
  have hG0P_int : Integrable (fun X : Config N => ∑ i : Fin N, G₀ (X i)) P :=
    hsum_split ▸ hp_int.sub hn_int
  refine ⟨hG0P_int.congr hP_ae.symm, ?_⟩
  rw [integral_congr_ae hP_ae, hsum_split, integral_sub hp_int hn_int, hp_eq, hn_eq,
    ← integral_sub hGpos_int hGneg_int, ← integral_congr_ae hnu_ae]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [hG0_split x]; ring

private theorem rawState_of_rawMarginal {N : ℕ} {P : Measure (Config N)} {h : R3 → ℝ}
    (hProb : IsProbabilityMeasure P) (hhNN : ∀ x, 0 ≤ h x) (hhInt : Integrable h ν)
    (hh43 : Integrable (fun x => h x ^ (4 / 3 : ℝ)) ν)
    (hPairNe : ∀ i j : Fin N, i ≠ j → ∀ᵐ X ∂P, X i ≠ X j)
    (hPairInt : Integrable pairSum P) (hMarg : RawMarginal P h) :
    RawState P h := by
  have hc3 : 0 < c ^ 3 := pow_pos c_pos 3
  refine ⟨hProb, fun x => mul_nonneg hc3.le (hhNN x),
    ((W.chart_integrable raw).1 hhInt).const_mul (c ^ 3), ?_, hPairNe, hPairInt, ?_⟩
  · have heq : (fun x => raw.dxDensity h x ^ (4 / 3 : ℝ)) =
        fun x => (c ^ 3) ^ (4 / 3 : ℝ) * h x ^ (4 / 3 : ℝ) := by
      funext x; unfold Units.dxDensity
      exact Real.mul_rpow hc3.le (hhNN x)
    rw [heq]
    exact ((W.chart_integrable raw).1 hh43).const_mul _
  · intro f hf
    have hhf_vol : Integrable (fun x => h x * f x) volume := by
      have h1 := hf.const_mul (c ^ 3)⁻¹
      refine h1.congr (ae_of_all _ fun x => ?_)
      change (c ^ 3)⁻¹ * (c ^ 3 * h x * f x) = h x * f x
      field_simp [c_pos.ne']
    have hhf_nu : Integrable (fun x => h x * f x) ν := (W.chart_integrable raw).2 hhf_vol
    rw [(signed_test_of_rawMarginal hhNN hhInt hMarg f hhf_nu).2, W.chart_integral raw]
    change c ^ 3 * ∫ x, h x * f x = ∫ x, c ^ 3 * h x * f x
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => by ring)

private theorem raw_pot_undilate (g : R3 → ℝ) (y : R3) :
    raw.pot (undilateDensity g) y = c * coulombPot g (c • y) := by
  rw [W.pot_integral raw, coulombPot, ← W.integral_stretch, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp [undilateDensity]
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg c_pos.le, mul_inv_rev]
  field_simp [c_pos.ne']

private theorem raw_energy_undilate (g : R3 → ℝ) :
    raw.energy (undilateDensity g) = c * DirectCoulomb g := by
  rw [W.energy_integral raw]
  have hDC : DirectCoulomb g = (1 / 2 : ℝ) * ∫ x, g x * coulombPot g x := by
    unfold DirectCoulomb coulombPot
    congr 1
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => by ring)
  rw [hDC, ← W.integral_stretch]
  simp_rw [raw_pot_undilate]
  have heq : (fun x => undilateDensity g x * (c * coulombPot g (c • x))) =
      fun x => c * (g (c • x) * coulombPot g (c • x)) := by
    funext x; dsimp [undilateDensity]; ring
  rw [heq, integral_const_mul]
  ring

/-- Target hand-off `l0a`: Lemma 0a (`T2L0aStatement`). -/
theorem l0a : T2L0aStatement := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: RawState properties, (0.1), and Borel representative.
    intro N P h hS
    have : IsProbabilityMeasure P := hS.prob
    have hc3 : 0 < c ^ 3 := pow_pos c_pos 3
    have hhNN : ∀ x, 0 ≤ h x := fun x => nonneg_of_mul_nonneg_right (hS.rho_nonneg x) hc3
    have hhInt : Integrable h ν := by
      have h1 : Integrable h volume := by
        refine (hS.rho_integrable.const_mul (c ^ 3)⁻¹).congr (ae_of_all _ fun x => ?_)
        change (c ^ 3)⁻¹ * (c ^ 3 * h x) = h x
        field_simp [c_pos.ne']
      exact (W.chart_integrable raw).2 h1
    have hh43 : Integrable (fun x => h x ^ (4 / 3 : ℝ)) ν := by
      have hc43 : 0 < (c ^ 3) ^ (4 / 3 : ℝ) := Real.rpow_pos_of_pos hc3 _
      have h1 : Integrable (fun x => h x ^ (4 / 3 : ℝ)) volume := by
        refine (hS.rho_l43_integrable.const_mul ((c ^ 3) ^ (4 / 3 : ℝ))⁻¹).congr
          (ae_of_all _ fun x => ?_)
        change ((c ^ 3) ^ (4 / 3 : ℝ))⁻¹ * (c ^ 3 * h x) ^ (4 / 3 : ℝ) = h x ^ (4 / 3 : ℝ)
        rw [Real.mul_rpow hc3.le (hhNN x)]
        field_simp [hc43.ne']
      exact (W.chart_integrable raw).2 h1
    have hMarg : RawMarginal P h := rawMarginal_of_rawState hS
    have hMass : Integrates ν h (N : ℝ) := by
      refine ⟨hhInt, ?_⟩
      have h1 := (signed_test_of_rawMarginal hhNN hhInt hMarg (fun _ => (1 : ℝ))
        (by simpa only [mul_one] using hhInt)).2
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        integral_const, probReal_univ, one_smul] at h1
      exact h1.symm
    have hInd : IndirectCoulomb P (raw.dxDensity h) = pairEnergy P - raw.energy h := rfl
    -- Borel representative h₀.
    let h₀ : R3 → ℝ := fun x => max (hhInt.aestronglyMeasurable.mk h x) 0
    have hh0_meas : Measurable h₀ :=
      hhInt.aestronglyMeasurable.stronglyMeasurable_mk.measurable.max measurable_const
    have hh0_nn : ∀ x, 0 ≤ h₀ x := fun _ => le_max_right _ _
    have hh_ae : h =ᵐ[ν] h₀ := hhInt.aestronglyMeasurable.ae_eq_mk.mono fun x hx => by
      dsimp [h₀]; rw [← hx, max_eq_left (hhNN x)]
    have hdx_ae : raw.dxDensity h =ᵐ[volume] raw.dxDensity h₀ :=
      ((W.chart_ae raw).1 hh_ae).mono fun x hx => by
        change c ^ 3 * h x = c ^ 3 * h₀ x; rw [hx]
    have hh0_int : Integrable h₀ ν := hhInt.congr hh_ae
    have hh0_43 : Integrable (fun x => h₀ x ^ (4 / 3 : ℝ)) ν :=
      hh43.congr (hh_ae.mono fun x hx => by simp [hx])
    have hMarg0 : RawMarginal P h₀ := by
      unfold RawMarginal
      rw [hMarg]
      exact withDensity_congr_ae (hh_ae.mono fun x hx => by simp [hx])
    have hS0 : RawState P h₀ :=
      rawState_of_rawMarginal hS.prob hh0_nn hh0_int hh0_43 hS.pair_ne_ae hS.coulomb_integrable hMarg0
    have hEn0 : raw.energy h₀ = raw.energy h := DirectCoulomb_congr_ae_loc hdx_ae.symm
    have hPow0 : raw.power h₀ = raw.power h :=
      integral_congr_ae (hh_ae.symm.mono fun x hx => by simp [hx])
    have hInd0 : IndirectCoulomb P (raw.dxDensity h₀) = IndirectCoulomb P (raw.dxDensity h) := by
      change pairEnergy P - raw.energy h₀ = pairEnergy P - raw.energy h
      rw [hEn0]
    exact ⟨hhInt, hh43, hhNN, hMarg, hMass, hInd,
      extended_test_of_rawMarginal hhNN hhInt hMarg,
      signed_test_of_rawMarginal hhNN hhInt hMarg,
      ⟨h₀, hh0_meas, hh0_nn, hh_ae, hS0, hEn0, hPow0, hInd0⟩⟩
  · -- Part 2: Converse from RawMarginal.
    intro N P h hProb hhNN hhInt hh43 hPairNe hPairInt hMarg
    exact rawState_of_rawMarginal hProb hhNN hhInt hh43 hPairNe hPairInt hMarg
  · -- Part 3: Physical-to-raw dilation transfer (0.2).
    intro N P g hS
    dsimp only
    have : IsProbabilityMeasure P := hS.prob
    let h := undilateDensity g
    let Q := undilateLaw P
    let φ : Config N → Config N := fun X i => c⁻¹ • X i
    have hφ_meas : Measurable φ :=
      Measurable.of_eval fun i => by dsimp [φ]; fun_prop
    have hQ_prob : IsProbabilityMeasure Q :=
      ⟨by
        change Measure.map φ P univ = 1
        rw [Measure.map_apply hφ_meas MeasurableSet.univ, preimage_univ, measure_univ]⟩
    have hhNN : ∀ x, 0 ≤ h x := fun x => hS.rho_nonneg (c • x)
    have hhInt : Integrable h ν :=
      (W.integrable_stretch (f := g)).2 hS.rho_integrable
    have hh43 : Integrable (fun x => h x ^ (4 / 3 : ℝ)) ν :=
      (W.integrable_stretch (f := fun x => g x ^ (4 / 3 : ℝ))).2 hS.rho_l43_integrable
    have hPairNe : ∀ i j : Fin N, i ≠ j → ∀ᵐ X ∂Q, X i ≠ X j := by
      intro i j hij
      have hset : MeasurableSet {Y : Config N | Y i ≠ Y j} :=
        (isClosed_eq (continuous_apply i) (continuous_apply j)).measurableSet.compl
      rw [ae_iff]
      dsimp only [Q, undilateLaw]
      change Measure.map φ P {Y : Config N | Y i ≠ Y j}ᶜ = 0
      rw [Measure.map_apply hφ_meas hset.compl]
      have hpre : φ ⁻¹' {Y : Config N | Y i ≠ Y j}ᶜ = {X : Config N | X i ≠ X j}ᶜ := by
        ext X
        simp only [mem_preimage, mem_compl_iff, mem_ofPred_eq, not_not, φ]
        exact ⟨fun heq => smul_right_injective R3 (inv_ne_zero c_pos.ne') heq,
          fun heq => congrArg (c⁻¹ • ·) heq⟩
      rw [hpre]
      exact ae_iff.mp (hS.pair_ne_ae i j hij)
    have hpair_scale (X : Config N) : pairSum (φ X) = c * pairSum X := by
      unfold pairSum coulombKernel
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp [φ]
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr c_pos.le), mul_inv_rev,
        inv_inv, mul_comm]
    have hpair_meas : Measurable (pairSum (N := N)) := by
      unfold pairSum coulombKernel
      exact Finset.measurable_sum _ fun i _ =>
        Finset.measurable_sum _ fun j _ =>
          ((measurable_pi_apply i).sub (measurable_pi_apply j)).norm.inv
    have hPairInt : Integrable pairSum Q := by
      dsimp only [Q, undilateLaw]
      change Integrable pairSum (Measure.map φ P)
      rw [integrable_map_measure hpair_meas.aestronglyMeasurable hφ_meas.aemeasurable]
      have heq : pairSum ∘ φ = fun X => c * pairSum X := funext hpair_scale
      rw [heq]
      exact hS.coulomb_integrable.const_mul c
    have hPairEq : pairEnergy Q = c * ∫ X : Config N, pairSum X ∂P := by
      unfold pairEnergy Q undilateLaw
      rw [integral_map hφ_meas.aemeasurable hpair_meas.aestronglyMeasurable]
      simp_rw [hpair_scale]
      exact integral_const_mul c _
    have hMarg : RawMarginal Q h := by
      unfold RawMarginal
      have hMargP := marginal_measure_of_nbody hS
      ext A hA
      rw [measure_finset_sum_apply_aux, withDensity_apply _ hA]
      have hLHS : (∑ i : Fin N, Measure.map (fun X : Config N => X i) Q A) =
          (∑ i : Fin N, Measure.map (fun X : Config N => X i) P) (W.stretch.symm ⁻¹' A) := by
        rw [measure_finset_sum_apply_aux]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Measure.map_apply (measurable_pi_apply i) hA]
        dsimp only [Q, undilateLaw]
        change Measure.map φ P ((fun X : Config N => X i) ⁻¹' A) = _
        rw [Measure.map_apply hφ_meas (measurable_pi_apply i hA),
          Measure.map_apply (measurable_pi_apply i) (W.stretch.symm.measurable hA)]
        rfl
      rw [hLHS, hMargP, withDensity_apply _ (W.stretch.symm.measurable hA)]
      have hcomp := W.stretch_preserving.setLIntegral_comp_preimage_emb
        W.stretch.measurableEmbedding (fun x => ENNReal.ofReal (g x)) (W.stretch.symm ⁻¹' A)
      have hpre2 : W.stretch ⁻¹' (W.stretch.symm ⁻¹' A) = A := by
        ext y
        simp only [mem_preimage, MeasurableEquiv.symm_apply_apply]
      rw [hpre2] at hcomp
      exact hcomp.symm
    have hRawQ : RawState Q h :=
      rawState_of_rawMarginal hQ_prob hhNN hhInt hh43 hPairNe hPairInt hMarg
    have hPowEq : raw.power h = ∫ x : R3, g x ^ (4 / 3 : ℝ) :=
      W.integral_stretch (fun x => g x ^ (4 / 3 : ℝ))
    have hEnEq : raw.energy h = c * DirectCoulomb g := raw_energy_undilate g
    have hIndEq : IndirectCoulomb Q (raw.dxDensity h) = c * IndirectCoulomb P g := by
      change pairEnergy Q - raw.energy h = c * ((∫ X : Config N, pairSum X ∂P) - DirectCoulomb g)
      rw [hPairEq, hEnEq]; ring
    exact ⟨hRawQ, hPowEq, hEnEq, hPairEq, hIndEq⟩
  · -- Part 4: N = 0 empty configuration.
    intro P g hS
    have hzero : (∫ x : R3, g x) = 0 := by
      have h1 := hS.marginal_sum (fun _ => (1 : ℝ)) (by simpa only [mul_one] using hS.rho_integrable)
      simp only [Finset.univ_eq_empty, Finset.sum_empty, integral_zero, mul_one] at h1
      exact h1.symm
    have hg0 : g =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg hS.rho_nonneg hS.rho_integrable).mp hzero
    have hDC : DirectCoulomb g = 0 := by
      rw [DirectCoulomb_congr_ae_loc hg0]
      simp [DirectCoulomb]
    have hPow : (∫ x : R3, g x ^ (4 / 3 : ℝ)) = 0 := by
      refine integral_eq_zero_of_ae (hg0.mono fun x hx => ?_)
      change g x = 0 at hx
      dsimp only [Pi.zero_apply]
      rw [hx]; norm_num
    have hInd : IndirectCoulomb P g = 0 := by
      unfold IndirectCoulomb
      simp [hDC]
    exact ⟨hg0, hDC, hPow, hInd⟩

end

end LiebOxford.Blueprint.T2.A
