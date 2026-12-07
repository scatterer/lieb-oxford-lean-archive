import LO_T2_Statement
import LO_C0_Z_Tail
import LO_C0_W_Coulomb

/-!
# Shared Helpers and Pool Bounds for Theorem 2 Cluster B

Supplies the `SigmaFinite` instance for `Units.raw.space`, the R2 pool bounds from `C0.Z.l13`,
nonnegative marginal-sum integrability for `RawState`, the raw Coulomb difference expansion,
and joint measurability of `winnerCell`.
-/

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology Gradient BigOperators
open LiebOxford.BlueprintVerify.ObstacleLift
open LiebOxford.Blueprint.OneSided
open LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)

namespace LiebOxford.Blueprint.T2.B

noncomputable section

local notation "ν" => Units.raw.space
local notation "du" => (volume.restrict (Ioo (0 : ℝ) 1))

instance instSigmaFiniteRawSpace : SigmaFinite Units.raw.space :=
  ⟨⟨{ set := fun n : ℕ => Metric.ball (0 : R3) n
      set_mem := fun _ => mem_univ _
      finite := fun n => by
        rw [Units.space, smul_apply, smul_eq_mul]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top
      spanning := Metric.iUnion_ball_nat (0 : R3) }⟩⟩

/-- Paper Lemma 1 part 2 pool bounds (`T2L1PoolAddendum`, recommendation R2), derived directly
from the verified `C0.Z.l13`. -/
theorem pool_bounds {h : R3 → ℝ} {cap decay : ℝ} (ht : TrialDensity h cap decay) :
    (∀ y, raw.pool h y ∈ Icc 0 cap) ∧
    Integrates ν (raw.pool h) (∫ u, bulkLaw u * max (raw.mass h - u) 0 ∂du) ∧
    (∫ u, bulkLaw u * max (raw.mass h - u) 0 ∂du) ≤ raw.mass h := by
  obtain ⟨_, _, hbCap, _, _, _, hbAbsInt, hbNorm, _⟩ := C0.Z.l13 ht.positive
  have hAbsEq : (fun y => |raw.pool h y|) = raw.pool h :=
    funext fun y => abs_of_nonneg (hbCap y).1
  have hbInt : Integrates ν (raw.pool h) (∫ u, bulkLaw u * max (raw.mass h - u) 0 ∂du) := by
    simpa only [hAbsEq] using hbAbsInt
  have hMassLe : (∫ u, bulkLaw u * max (raw.mass h - u) 0 ∂du) ≤ raw.mass h := by
    rw [← hbAbsInt.2]
    exact hbNorm
  exact ⟨hbCap, hbInt, hMassLe⟩

/-- Measurability, `AdmissibleBg`, and `ν`-integrability of `raw.pool h` from `C0.Z.l13`. -/
theorem pool_regularity {h : R3 → ℝ} {cap decay : ℝ} (ht : TrialDensity h cap decay) :
    Measurable (raw.pool h) ∧ AdmissibleBg (raw.dxDensity (raw.pool h)) ∧
      (∀ y, raw.pool h y ∈ Icc 0 cap) ∧ Integrable (raw.pool h) ν := by
  obtain ⟨hbMeas, hbAdm, hbCap, _, _, _, hbAbsInt, _⟩ := C0.Z.l13 ht.positive
  have hAbsEq : (fun y => |raw.pool h y|) = raw.pool h :=
    funext fun y => abs_of_nonneg (hbCap y).1
  exact ⟨hbMeas, hbAdm, hbCap, hAbsEq ▸ hbAbsInt.1⟩

/-- Raw `ν`-integral conversion for a `RawState` density product. -/
theorem raw_dx_mul_integral {h f : R3 → ℝ} :
    (∫ x : R3, raw.dxDensity h x * f x) = ∫ x : R3, h x * f x ∂ν := by
  rw [C0.Z.raw_integral, smul_eq_mul, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp [Units.dxDensity]
  ring

/-- Raw `ν`-integrability equivalence for `raw.dxDensity h * f`. -/
theorem raw_dx_mul_integrable_iff {h f : R3 → ℝ} :
    Integrable (fun x : R3 => raw.dxDensity h x * f x) volume ↔
      Integrable (fun x : R3 => h x * f x) ν := by
  rw [C0.Z.integrable_raw_iff]
  have hc3 : (0 : ℝ) < c ^ 3 := pow_pos c_pos 3
  constructor
  · intro hi
    refine (hi.const_mul (c ^ 3)⁻¹).congr (ae_of_all _ fun x => ?_)
    dsimp [Units.dxDensity]
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hc3.ne', one_mul]
  · intro hi
    refine (hi.const_mul (c ^ 3)).congr (ae_of_all _ fun x => ?_)
    dsimp [Units.dxDensity]
    ring

/-- For a nonnegative Borel test `f` with `h * f ∈ L¹(ν)`, the configuration sum `∑ i, f (X i)`
is `P`-integrable and integrates to `∫ h * f dν`. -/
theorem rawState_integrates_sum_nonneg {N : ℕ} {P : Measure (Config N)} {h : R3 → ℝ}
    (hState : RawState P h) {f : R3 → ℝ} (hfMeas : Measurable f) (hfNN : ∀ x, 0 ≤ f x)
    (hfInt : Integrable (fun x => h x * f x) ν) :
    Integrates P (fun X : Config N => ∑ i : Fin N, f (X i)) (∫ x, h x * f x ∂ν) := by
  have : IsProbabilityMeasure P := hState.prob
  have hdxInt : Integrable (fun x => raw.dxDensity h x * f x) volume :=
    raw_dx_mul_integrable_iff.mpr hfInt
  have hEq : (∫ X : Config N, (∑ i : Fin N, f (X i)) ∂P) = ∫ x, h x * f x ∂ν := by
    rw [hState.marginal_sum f hdxInt, raw_dx_mul_integral]
  refine ⟨?_, hEq⟩
  have hSumMeas : Measurable (fun X : Config N => ∑ i : Fin N, f (X i)) :=
    Finset.measurable_sum _ fun i _ => hfMeas.comp (measurable_pi_apply i)
  refine ⟨hSumMeas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun X => Finset.sum_nonneg fun i _ => hfNN _)]
  let g : ℕ → R3 → ℝ := fun n x => min (f x) (n : ℝ)
  have hgMeas (n : ℕ) : Measurable (g n) := hfMeas.min measurable_const
  have hgNN (n : ℕ) (x : R3) : 0 ≤ g n x := le_min (hfNN x) (Nat.cast_nonneg n)
  have hgLeF (n : ℕ) (x : R3) : g n x ≤ f x := min_le_left _ _
  have hgLeN (n : ℕ) (x : R3) : g n x ≤ (n : ℝ) := min_le_right _ _
  have hMono : Monotone (fun n (X : Config N) => ENNReal.ofReal (∑ i : Fin N, g n (X i))) := by
    intro m n hmn X
    apply ENNReal.ofReal_le_ofReal
    exact Finset.sum_le_sum fun i _ => min_le_min_left _ (Nat.cast_le.mpr hmn)
  have hSup (X : Config N) :
      ENNReal.ofReal (∑ i : Fin N, f (X i)) =
        ⨆ n : ℕ, ENNReal.ofReal (∑ i : Fin N, g n (X i)) := by
    apply le_antisymm
    · obtain ⟨n, hn⟩ := exists_nat_gt (∑ i : Fin N, f (X i))
      refine le_iSup_of_le n (le_of_eq ?_)
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      have hfi : f (X i) ≤ (n : ℝ) := by
        have hle : f (X i) ≤ ∑ j : Fin N, f (X j) :=
          Finset.single_le_sum (fun j _ => hfNN (X j)) (Finset.mem_univ i)
        linarith
      exact (min_eq_left hfi).symm
    · refine iSup_le fun n => ENNReal.ofReal_le_ofReal ?_
      exact Finset.sum_le_sum fun i _ => hgLeF n (X i)
  simp_rw [hSup]
  have hgm : ∀ n : ℕ, Measurable (fun X : Config N => ENNReal.ofReal (∑ i : Fin N, g n (X i))) :=
    fun n => (Finset.measurable_sum _ fun i _ => (hgMeas n).comp (measurable_pi_apply i)).ennreal_ofReal
  rw [lintegral_iSup hgm hMono]
  refine lt_of_le_of_lt (iSup_le fun n => ?_) (ENNReal.ofReal_lt_top (r := ∫ x, raw.dxDensity h x * f x))
  have hSumIntN : Integrable (fun X : Config N => ∑ i : Fin N, g n (X i)) P := by
    refine (integrable_const ((N : ℝ) * (n : ℝ))).mono'
      (Finset.measurable_sum _ fun i _ => (hgMeas n).comp (measurable_pi_apply i)).aestronglyMeasurable
      (ae_of_all _ fun X => ?_)
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => hgNN n (X i))]
    calc
      (∑ i : Fin N, g n (X i)) ≤ ∑ _i : Fin N, (n : ℝ) :=
        Finset.sum_le_sum fun i _ => hgLeN n (X i)
      _ = (N : ℝ) * (n : ℝ) := by simp
  have hdxIntN : Integrable (fun x => raw.dxDensity h x * g n x) volume := by
    refine hdxInt.mono'
      (hState.rho_integrable.aestronglyMeasurable.mul (hgMeas n).aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hState.rho_nonneg x) (hgNN n x))]
    exact mul_le_mul_of_nonneg_left (hgLeF n x) (hState.rho_nonneg x)
  rw [← ofReal_integral_eq_lintegral_ofReal hSumIntN
      (ae_of_all _ fun X => Finset.sum_nonneg fun i _ => hgNN n (X i)),
    hState.marginal_sum (g n) hdxIntN]
  exact ENNReal.ofReal_le_ofReal (integral_mono hdxIntN hdxInt fun x =>
    mul_le_mul_of_nonneg_left (hgLeF n x) (hState.rho_nonneg x))

private theorem directCoulomb_sub_loc {f g : R3 → ℝ} (hf : CoulombIntegrable f) (hg : CoulombIntegrable g) :
    DirectCoulomb (fun y => f y - g y) =
      DirectCoulomb f + DirectCoulomb g - 2 * DirectCoulombBilinear f g := by
  have hsr : ∀ {a b c : R3 → ℝ}, CoulombIntegrable a → CoulombIntegrable b → CoulombIntegrable c →
      DirectCoulombBilinear a (fun y => b y - c y) =
        DirectCoulombBilinear a b - DirectCoulombBilinear a c := fun {a b c} ha hb hc => by
    change DirectCoulombBilinear a (b - c) = _
    rw [DirectCoulombBilinear_symm ha (hb.sub hc)]
    change DirectCoulombBilinear (fun y => b y - c y) a = _
    rw [DirectCoulombBilinear_sub_left_loc hb hc ha,
      DirectCoulombBilinear_symm hb ha, DirectCoulombBilinear_symm hc ha]
  have hsub : (fun y => f y - g y) = f - g := rfl
  rw [hsub, DirectCoulomb_eq_bilinear (hf.sub hg)]
  change DirectCoulombBilinear (fun x => f x - g x) (f - g) = _
  rw [DirectCoulombBilinear_sub_left_loc hf hg (hf.sub hg)]
  change DirectCoulombBilinear f (fun y => f y - g y) -
    DirectCoulombBilinear g (fun y => f y - g y) = _
  rw [hsr hf hf hg, hsr hg hf hg,
    ← DirectCoulomb_eq_bilinear hf, ← DirectCoulomb_eq_bilinear hg,
    DirectCoulombBilinear_symm hg hf]
  ring

/-- Exact raw Coulomb expansion for a difference of two finite-energy densities. -/
theorem raw_energy_sub_expand {h b : R3 → ℝ}
    (hh : CoulombIntegrable (raw.dxDensity h)) (hb : CoulombIntegrable (raw.dxDensity b)) :
    raw.energy (h - b) = raw.energy h + raw.energy b - ∫ x, h x * raw.pot b x ∂ν := by
  unfold Units.energy
  have hdx : raw.dxDensity (h - b) = fun y => raw.dxDensity h y - raw.dxDensity b y := by
    ext y; simp [Units.dxDensity, mul_sub]
  rw [hdx, directCoulomb_sub_loc hh hb,
    two_mul_DirectCoulombBilinear_eq_integral_mul_coulombPot hh hb]
  change DirectCoulomb (raw.dxDensity h) + DirectCoulomb (raw.dxDensity b) -
      (∫ x, raw.dxDensity h x * raw.pot b x) = _
  rw [raw_dx_mul_integral]

/-- Product integrability and `b₀ * Q` integral of `h x * b₀ y * siteResidual h x y`. -/
theorem siteResidual_prod_integrates {h : R3 → ℝ} {cap decay : ℝ} (ht : TrialDensity h cap decay)
    (hresMeas : Measurable (fun p : R3 × R3 => siteResidual h p.1 p.2)) :
    let b₀ := raw.pool h
    Integrates (Measure.prod ν ν) (fun p : R3 × R3 => h p.1 * b₀ p.2 * siteResidual h p.1 p.2)
      (∫ y, b₀ y * raw.Q h y ∂ν) := by
  dsimp only
  let b₀ := raw.pool h
  have hh := ht.positive
  have hhInt : Integrable h ν := ht.mass_integrable
  obtain ⟨hbMeas, hbAdm, hbCap, hbInt⟩ := pool_regularity ht
  have hbMassLe : raw.mass b₀ ≤ raw.mass h := by
    have hp := pool_bounds ht
    unfold Units.mass
    rw [hp.2.1.2]
    exact hp.2.2
  have hbPotLe (x : R3) : raw.pot b₀ x ≤ (3 / 2) * cap + raw.mass h :=
    (C0.Z.raw_pot_bound hbAdm (fun y => (hbCap y).2) x).trans (by linarith)
  let dom : R3 × R3 → ℝ := fun p => h p.1 * b₀ p.2 * ‖p.1 - p.2‖⁻¹
  have hdomMeas : Measurable dom :=
    ((hh.smooth.continuous.measurable.comp measurable_fst).mul (hbMeas.comp measurable_snd)).mul
      (measurable_fst.sub measurable_snd).norm.inv
  have hdomNN (p : R3 × R3) : 0 ≤ dom p :=
    mul_nonneg (mul_nonneg (hh.pos _).le (hbCap _).1) (inv_nonneg.mpr (norm_nonneg _))
  have hdomSlice (x : R3) : Integrates ν (fun y => dom (x, y)) (h x * raw.pot b₀ x) := by
    have he : (fun y => dom (x, y)) = fun y => h x * (b₀ y * ‖x - y‖⁻¹) := by
      funext y; dsimp [dom]; ring
    rw [he]
    refine ⟨(C0.Z.raw_pot_integrable hbAdm x).const_mul (h x), ?_⟩
    rw [integral_const_mul, C0.Z.raw_pot_eq]
  have hdomInt : Integrable dom (Measure.prod ν ν) := by
    refine (integrable_prod_iff hdomMeas.aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun x => (hdomSlice x).1, ?_⟩
    refine (hhInt.const_mul ((3 / 2) * cap + raw.mass h)).mono'
      (hdomMeas.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    have he : (∫ y, ‖dom (x, y)‖ ∂ν) = h x * raw.pot b₀ x := by
      simp_rw [Real.norm_of_nonneg (hdomNN _)]
      exact (hdomSlice x).2
    have hpotNN : 0 ≤ raw.pot b₀ x := by
      rw [C0.Z.raw_pot_eq]
      exact integral_nonneg fun y => mul_nonneg (hbCap y).1 (inv_nonneg.mpr (norm_nonneg _))
    rw [he, Real.norm_of_nonneg (mul_nonneg (hh.pos x).le hpotNN),
      mul_comm ((3 / 2) * cap + raw.mass h)]
    exact mul_le_mul_of_nonneg_left (hbPotLe x) (hh.pos x).le
  have hResEq (x y : R3) :
      siteResidual h x y = ‖x - y‖⁻¹ - sitePot (raw.dxDensity h) bulkLaw x y := by
    unfold siteResidual siteTrial coulombKernel
    by_cases hxy : y = x
    · subst hxy
      simp [sitePot]
    · simp [hxy]
  have hProdMeas : Measurable (fun p : R3 × R3 => h p.1 * b₀ p.2 * siteResidual h p.1 p.2) :=
    ((hh.smooth.continuous.measurable.comp measurable_fst).mul (hbMeas.comp measurable_snd)).mul
      hresMeas
  have hProdInt : Integrable (fun p : R3 × R3 => h p.1 * b₀ p.2 * siteResidual h p.1 p.2)
      (Measure.prod ν ν) := by
    refine hdomInt.mono' hProdMeas.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    have hsi := C0.Z.site_interval hh C0.X.l3 (fun _ hu => OneSided.C.primF_bulk_bounds hu) p.1 p.2
    rw [hResEq, Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hh.pos _).le (hbCap _).1)
      (sub_nonneg.mpr hsi.2))]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ hsi.1) (mul_nonneg (hh.pos _).le (hbCap _).1)
  refine ⟨hProdInt, ?_⟩
  rw [integral_prod_symm _ hProdInt]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have he : (fun x => h x * b₀ y * siteResidual h x y) =
      fun x => b₀ y * (h x * (‖x - y‖⁻¹ - sitePot (raw.dxDensity h) bulkLaw x y)) := by
    funext x
    rw [hResEq]
    ring
  dsimp only
  rw [he, integral_const_mul]
  rfl

/-- Joint Borel measurability of the winner cell relation `{(X, y) | y ∈ winnerCell h X i}`. -/
theorem measurableSet_winnerCell_prod {N : ℕ} {h : R3 → ℝ}
    (hresMeas : Measurable (fun p : R3 × R3 => siteResidual h p.1 p.2)) (i : Fin N) :
    MeasurableSet {q : Config N × R3 | q.2 ∈ winnerCell h q.1 i} := by
  have hphi (j : Fin N) : Measurable (fun q : Config N × R3 => siteResidual h (q.1 j) q.2) :=
    show Measurable ((fun p : R3 × R3 => siteResidual h p.1 p.2) ∘
        fun q : Config N × R3 => (q.1 j, q.2)) from
      hresMeas.comp (((measurable_pi_apply j).comp measurable_fst).prodMk measurable_snd)
  have heq : MeasurableSet {q : Config N × R3 | q.2 = q.1 i} :=
    measurableSet_eq_fun measurable_snd ((measurable_pi_apply i).comp measurable_fst)
  have hne : MeasurableSet {q : Config N × R3 | ∀ j : Fin N, q.2 ≠ q.1 j} := by
    have : {q : Config N × R3 | ∀ j : Fin N, q.2 ≠ q.1 j} =
        ⋂ j : Fin N, {q : Config N × R3 | q.2 = q.1 j}ᶜ := by
      ext q; simp
    rw [this]
    exact MeasurableSet.iInter fun j =>
      (measurableSet_eq_fun measurable_snd ((measurable_pi_apply j).comp measurable_fst)).compl
  have hle : MeasurableSet {q : Config N × R3 |
      ∀ j : Fin N, siteResidual h (q.1 j) q.2 ≤ siteResidual h (q.1 i) q.2} := by
    have : {q : Config N × R3 | ∀ j : Fin N, siteResidual h (q.1 j) q.2 ≤ siteResidual h (q.1 i) q.2} =
        ⋂ j : Fin N, {q : Config N × R3 | siteResidual h (q.1 j) q.2 ≤ siteResidual h (q.1 i) q.2} := by
      ext q; simp
    rw [this]
    exact MeasurableSet.iInter fun j => measurableSet_le (hphi j) (hphi i)
  have hlt : MeasurableSet {q : Config N × R3 |
      ∀ j : Fin N, j < i → siteResidual h (q.1 j) q.2 < siteResidual h (q.1 i) q.2} := by
    have : {q : Config N × R3 | ∀ j : Fin N, j < i →
          siteResidual h (q.1 j) q.2 < siteResidual h (q.1 i) q.2} =
        ⋂ j : Fin N, ⋂ (_ : j < i),
          {q : Config N × R3 | siteResidual h (q.1 j) q.2 < siteResidual h (q.1 i) q.2} := by
      ext q; simp
    rw [this]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_lt (hphi j) (hphi i)
  have hset : {q : Config N × R3 | q.2 ∈ winnerCell h q.1 i} =
      {q : Config N × R3 | q.2 = q.1 i} ∪
        ({q : Config N × R3 | ∀ j : Fin N, q.2 ≠ q.1 j} ∩
          ({q : Config N × R3 | ∀ j : Fin N, siteResidual h (q.1 j) q.2 ≤ siteResidual h (q.1 i) q.2} ∩
            {q : Config N × R3 | ∀ j : Fin N, j < i →
              siteResidual h (q.1 j) q.2 < siteResidual h (q.1 i) q.2})) := by
    ext q
    simp only [winnerCell, mem_ofPred_eq, mem_union, mem_inter_iff]
  rw [hset]
  exact heq.union (hne.inter (hle.inter hlt))

/-- Joint Borel measurability of `coulombGradient`. -/
theorem measurable_coulombGradient :
    Measurable (fun p : R3 × R3 => coulombGradient p.1 p.2) := by
  unfold coulombGradient
  refine Measurable.ite (measurableSet_eq_fun measurable_snd measurable_fst) measurable_const ?_
  have hsub : Measurable (fun p : R3 × R3 => p.2 - p.1) := measurable_snd.sub measurable_fst
  exact ((hsub.norm.pow_const 3).inv.neg).smul hsub

/-- Borel measurability of the injective configuration set `{X : Config N | Function.Injective X}`. -/
theorem measurableSet_injective_config (N : ℕ) :
    MeasurableSet {X : Config N | Function.Injective X} := by
  have heq : {X : Config N | Function.Injective X} =
      ⋂ i : Fin N, ⋂ j : Fin N, ⋂ (_ : i ≠ j), {X : Config N | X i = X j}ᶜ := by
    ext X
    simp only [mem_ofPred_eq, mem_iInter, mem_compl_iff]
    constructor
    · intro h i j hij he
      exact hij (h he)
    · intro h i j he
      by_contra hij
      exact h i j hij he
  rw [heq]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ =>
      (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)).compl

end

end LiebOxford.Blueprint.T2.B
