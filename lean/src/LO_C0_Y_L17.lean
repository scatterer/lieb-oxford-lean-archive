import LO_C0_Statement

/-!
# L17: 1-Anchor Hardy–Poincaré Hilbert-Space Variance Bound

Proves `L17Statement` by anchoring `variance z` at the unique point `u₀ ∈ (0, 1)` where
`τ u₀ = coordMean τ` (Chen–Wang / Muckenhoupt–Hardy method), avoiding the double-integral
variance representation and triple-integral Tonelli swap.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal
open LiebOxford.Blueprint.OneSided

namespace LiebOxford.Blueprint.C0.Y
noncomputable section

local notation "du" => (volume.restrict (Ioo (0 : ℝ) 1))

private lemma chargeMeasure_isProbability : IsProbabilityMeasure chargeMeasure := by
  constructor
  unfold chargeMeasure
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal S.bulkLaw_integrable (ae_of_all _ S.bulkLaw_nonneg),
    S.bulkLaw_integral, ENNReal.ofReal_one]

private lemma ae_mem_Ioo_chargeMeasure : ∀ᵐ u : ℝ ∂chargeMeasure, u ∈ Ioo (0 : ℝ) 1 := by
  rw [ae_iff]
  change chargeMeasure (Ioo (0 : ℝ) 1)ᶜ = 0
  unfold chargeMeasure
  rw [withDensity_apply _ measurableSet_Ioo.compl]
  refine setLIntegral_eq_zero measurableSet_Ioo.compl fun u hu => ?_
  have h0 : bulkLaw u = 0 := by unfold bulkLaw; rw [ite_eq_right]; exact fun h => hu h
  simp [h0]

private lemma bulkLaw_pos {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : 0 < bulkLaw u := by
  unfold bulkLaw
  rw [ite_eq_left (⟨hu.1, hu.2⟩ : 0 < u ∧ u < 1)]
  have h1 : (1 : ℝ) < u ^ (-(2 / 3 : ℝ)) := by
    rw [Real.rpow_neg hu.1.le]
    exact one_lt_inv_iff₀.mpr
      ⟨Real.rpow_pos_of_pos hu.1 _, Real.rpow_lt_one hu.1.le hu.2 (by norm_num)⟩
  linarith

private lemma bulkLaw_anti {u v : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1)
    (huv : u ≤ v) : bulkLaw v ≤ bulkLaw u := by
  unfold bulkLaw
  rw [ite_eq_left (⟨hu.1, hu.2⟩ : 0 < u ∧ u < 1), ite_eq_left (⟨hv.1, hv.2⟩ : 0 < v ∧ v < 1)]
  have h : v ^ (-(2 / 3 : ℝ)) ≤ u ^ (-(2 / 3 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hu.1 huv (by norm_num)
  linarith

private lemma integrable_of_continuousOn_Icc {F : Type*} [NormedAddCommGroup F]
    {f : ℝ → F} (hf : ContinuousOn f (Icc (0 : ℝ) 1)) :
    Integrable f chargeMeasure := by
  have : IsProbabilityMeasure chargeMeasure := chargeMeasure_isProbability
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hmeas : AEStronglyMeasurable f chargeMeasure := by
    have h := hf.aestronglyMeasurable measurableSet_Icc (μ := chargeMeasure)
    rwa [Measure.restrict_eq_self_of_ae_mem
      (ae_mem_Ioo_chargeMeasure.mono fun _ hu => Ioo_subset_Icc_self hu)] at h
  refine (integrable_const M).mono' hmeas ?_
  filter_upwards [ae_mem_Ioo_chargeMeasure] with u hu using hM u (Ioo_subset_Icc_self hu)

private lemma setIntegral_chargeMeasure_eq {s : Set ℝ} (hs : MeasurableSet s) (f : ℝ → ℝ) :
    (∫ u in s, f u ∂chargeMeasure) = ∫ u in s, f u * bulkLaw u := by
  unfold chargeMeasure
  change (∫ u in s, f u ∂volume.withDensity fun u => ((Real.toNNReal (bulkLaw u) : NNReal) : ℝ≥0∞)) = _
  rw [setIntegral_withDensity_eq_setIntegral_smul₀ S.bulkLaw_measurable.real_toNNReal.aemeasurable f hs]
  refine setIntegral_congr_fun hs fun u _ => ?_
  rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (S.bulkLaw_nonneg u), mul_comm]

private lemma integrableOn_mul_bulkLaw {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) {s : Set ℝ} (hs : MeasurableSet s)
    (hsub : s ⊆ Ioo (0 : ℝ) 1) :
    IntegrableOn (fun u => f u * bulkLaw u) s volume := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine (S.bulkLaw_integrable.integrableOn.const_mul M).mono'
    (((hf.mono (hsub.trans Ioo_subset_Icc_self)).aestronglyMeasurable hs).mul
      S.bulkLaw_measurable.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem hs] with u hu
  rw [norm_mul, Real.norm_of_nonneg (S.bulkLaw_nonneg u)]
  exact mul_le_mul_of_nonneg_right (hM u (Ioo_subset_Icc_self (hsub hu))) (S.bulkLaw_nonneg u)

private lemma integral_Ioo_pos_of_sub {g : ℝ → ℝ} {a b a₁ b₁ c₀ : ℝ}
    (hi : IntegrableOn g (Ioo a b) volume) (hnn : ∀ u ∈ Ioo a b, 0 ≤ g u)
    (ha₁ : a ≤ a₁) (hab₁ : a₁ < b₁) (hb₁ : b₁ ≤ b) (hc₀ : 0 < c₀)
    (hlow : ∀ u ∈ Ioo a₁ b₁, c₀ ≤ g u) :
    0 < ∫ u in Ioo a b, g u := by
  have hsub : Ioo a₁ b₁ ⊆ Ioo a b := Ioo_subset_Ioo ha₁ hb₁
  have h1 : (0 : ℝ) < ∫ _ in Ioo a₁ b₁, c₀ := by
    rw [setIntegral_const, Real.volume_real_Ioo_of_le hab₁.le, smul_eq_mul]
    exact mul_pos (sub_pos.mpr hab₁) hc₀
  have h2 : (∫ _ in Ioo a₁ b₁, c₀) ≤ ∫ u in Ioo a₁ b₁, g u :=
    setIntegral_mono_on (continuousOn_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      (hi.mono_set hsub) measurableSet_Ioo hlow
  have h3 : (∫ u in Ioo a₁ b₁, g u) ≤ ∫ u in Ioo a b, g u :=
    setIntegral_mono_set hi ((ae_restrict_mem measurableSet_Ioo).mono fun u hu => hnn u hu)
      (Eventually.of_forall hsub)
  linarith

private lemma variance_le_anchor {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {z : ℝ → E} (hz : Integrable z chargeMeasure)
    (hz2 : Integrable (fun u => ‖z u‖ ^ 2) chargeMeasure) (c : E) :
    variance z ≤ ∫ u, ‖z u - c‖ ^ 2 ∂chargeMeasure := by
  have : IsProbabilityMeasure chargeMeasure := chargeMeasure_isProbability
  set m := ∫ u, z u ∂chargeMeasure
  have hi_in : Integrable (fun u => inner ℝ (z u - m) (m - c)) chargeMeasure :=
    (hz.sub (integrable_const m)).inner_const (m - c)
  have hi_var : Integrable (fun u => ‖z u - m‖ ^ 2) chargeMeasure := by
    refine ((hz2.sub ((hz.inner_const m).const_mul 2)).add (integrable_const (‖m‖ ^ 2))).congr
      (ae_of_all _ fun u => ?_)
    dsimp only [Pi.add_apply, Pi.sub_apply]
    rw [norm_sub_sq_real]
  have hzero : (∫ u, inner ℝ (z u - m) (m - c) ∂chargeMeasure) = 0 := by
    have hsub : Integrable (fun u => z u - m) chargeMeasure := hz.sub (integrable_const m)
    have hcomm : (∫ u, inner ℝ (z u - m) (m - c) ∂chargeMeasure) =
        ∫ u, inner ℝ (m - c) (z u - m) ∂chargeMeasure :=
      integral_congr_ae (ae_of_all _ fun u => real_inner_comm _ _)
    rw [hcomm, integral_inner hsub, integral_sub hz (integrable_const m), integral_const]
    simp [m]
  have hexp : (fun u => ‖z u - c‖ ^ 2) =
      fun u => (‖z u - m‖ ^ 2 + 2 * inner ℝ (z u - m) (m - c)) + ‖m - c‖ ^ 2 := by
    funext u
    have : z u - c = (z u - m) + (m - c) := by abel
    rw [this, norm_add_sq_real]
  have hvar_eq : (∫ u, ‖z u - m‖ ^ 2 ∂chargeMeasure) = variance z := by
    have hexp2 : (fun u => ‖z u - m‖ ^ 2) = fun u => (‖z u‖ ^ 2 - 2 * inner ℝ m (z u)) + ‖m‖ ^ 2 := by
      funext u; rw [norm_sub_sq_real, real_inner_comm]
    have h12' : Integrable (fun u => ‖z u‖ ^ 2 - 2 * inner ℝ m (z u)) chargeMeasure :=
      hz2.sub ((hz.const_inner m).const_mul 2)
    rw [hexp2, integral_add h12' (integrable_const _), integral_sub hz2 ((hz.const_inner m).const_mul 2),
      integral_const_mul, integral_inner hz, integral_const,
      Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    change (∫ u, ‖z u‖ ^ 2 ∂chargeMeasure) - 2 * inner ℝ m m + ‖m‖ ^ 2 = variance z
    rw [real_inner_self_eq_norm_sq]; unfold variance; ring
  have h12 : Integrable (fun u => ‖z u - m‖ ^ 2 + 2 * inner ℝ (z u - m) (m - c)) chargeMeasure :=
    hi_var.add (hi_in.const_mul 2)
  rw [hexp, integral_add h12 (integrable_const _),
    integral_add hi_var (hi_in.const_mul 2), integral_const_mul, hzero, mul_zero, add_zero,
    integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul, hvar_eq]
  linarith [sq_nonneg ‖m - c‖]

private lemma exists_mean_anchor {τ : ℝ → ℝ} (hτ : ContDiffOn ℝ 1 τ (Icc (0 : ℝ) 1))
    (hτd : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < deriv τ t) :
    ∃ u₀ ∈ Ioo (0 : ℝ) 1, τ u₀ = coordMean τ := by
  have : IsProbabilityMeasure chargeMeasure := chargeMeasure_isProbability
  have hstrict : StrictMonoOn τ (Icc 0 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 1) hτ.continuousOn (by rw [interior_Icc]; exact hτd)
  have hτi : Integrable τ chargeMeasure := integrable_of_continuousOn_Icc hτ.continuousOn
  have hlo : τ 0 < coordMean τ := by
    unfold coordMean
    have hsub : 0 < ∫ u, (τ u - τ 0) ∂chargeMeasure := by
      rw [← Measure.restrict_eq_self_of_ae_mem ae_mem_Ioo_chargeMeasure,
        setIntegral_chargeMeasure_eq measurableSet_Ioo]
      refine integral_Ioo_pos_of_sub (a₁ := 1 / 4) (b₁ := 3 / 4)
        (c₀ := (τ (1 / 4) - τ 0) * bulkLaw (3 / 4))
        (integrableOn_mul_bulkLaw (hτ.continuousOn.sub continuousOn_const)
          measurableSet_Ioo Subset.rfl)
        (fun u hu => mul_nonneg
          (sub_nonneg.mpr (hstrict.le_iff_le ⟨le_rfl, by norm_num⟩ (Ioo_subset_Icc_self hu) |>.mpr hu.1.le))
          (S.bulkLaw_nonneg u))
        (by norm_num) (by norm_num) (by norm_num)
        (mul_pos (sub_pos.mpr (hstrict ⟨le_rfl, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)))
          (bulkLaw_pos ⟨by norm_num, by norm_num⟩))
        (fun u hu => mul_le_mul
          (sub_le_sub_right (hstrict.le_iff_le ⟨by norm_num, by norm_num⟩
            ⟨by linarith [hu.1], by linarith [hu.2]⟩ |>.mpr hu.1.le) _)
          (bulkLaw_anti ⟨by linarith [hu.1], by linarith [hu.2]⟩ ⟨by norm_num, by norm_num⟩ hu.2.le)
          (bulkLaw_pos ⟨by norm_num, by norm_num⟩).le
          (sub_nonneg.mpr (hstrict.le_iff_le ⟨le_rfl, by norm_num⟩
            ⟨by linarith [hu.1], by linarith [hu.2]⟩ |>.mpr (by linarith [hu.1]))))
    linarith [integral_sub hτi (integrable_const (τ 0)),
      show (∫ _ : ℝ, τ 0 ∂chargeMeasure) = τ 0 by simp]
  have hhi : coordMean τ < τ 1 := by
    unfold coordMean
    have hsub : 0 < ∫ u, (τ 1 - τ u) ∂chargeMeasure := by
      rw [← Measure.restrict_eq_self_of_ae_mem ae_mem_Ioo_chargeMeasure,
        setIntegral_chargeMeasure_eq measurableSet_Ioo]
      refine integral_Ioo_pos_of_sub (a₁ := 1 / 4) (b₁ := 3 / 4)
        (c₀ := (τ 1 - τ (3 / 4)) * bulkLaw (3 / 4))
        (integrableOn_mul_bulkLaw (continuousOn_const.sub hτ.continuousOn)
          measurableSet_Ioo Subset.rfl)
        (fun u hu => mul_nonneg
          (sub_nonneg.mpr (hstrict.le_iff_le (Ioo_subset_Icc_self hu) ⟨by norm_num, le_rfl⟩ |>.mpr hu.2.le))
          (S.bulkLaw_nonneg u))
        (by norm_num) (by norm_num) (by norm_num)
        (mul_pos (sub_pos.mpr (hstrict ⟨by norm_num, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)))
          (bulkLaw_pos ⟨by norm_num, by norm_num⟩))
        (fun u hu => mul_le_mul
          (sub_le_sub_left (hstrict.le_iff_le ⟨by linarith [hu.1], by linarith [hu.2]⟩
            ⟨by norm_num, by norm_num⟩ |>.mpr hu.2.le) _)
          (bulkLaw_anti ⟨by linarith [hu.1], by linarith [hu.2]⟩ ⟨by norm_num, by norm_num⟩ hu.2.le)
          (bulkLaw_pos ⟨by norm_num, by norm_num⟩).le
          (sub_nonneg.mpr (hstrict.le_iff_le ⟨by linarith [hu.1], by linarith [hu.2]⟩
            ⟨by norm_num, le_rfl⟩ |>.mpr (by linarith [hu.2]))))
    linarith [integral_sub (integrable_const (τ 1)) hτi,
      show (∫ _ : ℝ, τ 1 ∂chargeMeasure) = τ 1 by simp]
  obtain ⟨u₀, hu₀, hτu₀⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1)
    hτ.continuousOn ⟨hlo.le, hhi.le⟩
  refine ⟨u₀, ⟨lt_of_le_of_ne hu₀.1 ?_, lt_of_le_of_ne hu₀.2 ?_⟩, hτu₀⟩
  · intro h0; linarith [h0 ▸ hτu₀]
  · intro h1; linarith [h1 ▸ hτu₀]

private lemma setIntegral_Ioo_split {f : ℝ → ℝ} {a b c : ℝ} (hac : a < c) (hcb : c < b)
    (hi : IntegrableOn f (Ioo a b) volume) :
    (∫ s in Ioo a b, f s) = (∫ s in Ioo a c, f s) + ∫ s in Ioo c b, f s := by
  have hunion : Ioo a c ∪ Ioo c b =ᵐ[volume] Ioo a b := by
    have hsub : Ioo a c ∪ Ioo c b ⊆ Ioo a b :=
      union_subset (Ioo_subset_Ioo_right hcb.le) (Ioo_subset_Ioo_left hac.le)
    have hdiff : Ioo a b \ (Ioo a c ∪ Ioo c b) ⊆ {c} := by
      intro x ⟨hx, hnot⟩
      rw [mem_singleton_iff]
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hnot (Or.inl ⟨hx.1, hlt⟩)
      · exact hnot (Or.inr ⟨hgt, hx.2⟩)
    exact ((ae_eq_set (μ := volume)).mpr
      ⟨measure_mono_null hdiff (measure_singleton c),
        measure_mono_null (sdiff_eq_empty.mpr hsub).subset (by simp)⟩).symm
  rw [← setIntegral_congr_set hunion, setIntegral_union
    (disjoint_left.mpr fun _ (h1 : _ ∈ Ioo a c) (h2 : _ ∈ Ioo c b) => not_lt_of_gt h1.2 h2.1)
    measurableSet_Ioo
    (hi.mono_set (Ioo_subset_Ioo_right hcb.le)) (hi.mono_set (Ioo_subset_Ioo_left hac.le))]

private lemma kernNum_eq_right {τ : ℝ → ℝ} (hτ : ContDiffOn ℝ 1 τ (Icc (0 : ℝ) 1))
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (∫ s in Ioo (0 : ℝ) t, (coordMean τ - τ s) * bulkLaw s) =
      ∫ s in Ioo t 1, (τ s - coordMean τ) * bulkLaw s := by
  have : IsProbabilityMeasure chargeMeasure := chargeMeasure_isProbability
  have hi : IntegrableOn (fun s => (coordMean τ - τ s) * bulkLaw s) (Ioo 0 1) volume :=
    integrableOn_mul_bulkLaw (continuousOn_const.sub hτ.continuousOn) measurableSet_Ioo Subset.rfl
  have hzero : (∫ s in Ioo (0 : ℝ) 1, (coordMean τ - τ s) * bulkLaw s) = 0 := by
    rw [← setIntegral_chargeMeasure_eq measurableSet_Ioo,
      Measure.restrict_eq_self_of_ae_mem ae_mem_Ioo_chargeMeasure,
      integral_sub (integrable_const _) (integrable_of_continuousOn_Icc hτ.continuousOn),
      integral_const]
    simp [coordMean]
  have hsplit := setIntegral_Ioo_split ht.1 ht.2 hi
  rw [hzero] at hsplit
  have hneg : (∫ s in Ioo t 1, (τ s - coordMean τ) * bulkLaw s) =
      -(∫ s in Ioo t 1, (coordMean τ - τ s) * bulkLaw s) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ => by ring
  linarith

private lemma deriv_contOn_Ioo {τ : ℝ → ℝ} (hτ : ContDiffOn ℝ 1 τ (Icc (0 : ℝ) 1)) :
    ContinuousOn (deriv τ) (Ioo (0 : ℝ) 1) :=
  (hτ.mono Ioo_subset_Icc_self).continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl

private lemma hasDerivAt_on_Ioo {τ : ℝ → ℝ} (hτ : ContDiffOn ℝ 1 τ (Icc (0 : ℝ) 1))
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : HasDerivAt τ (deriv τ t) t :=
  ((hτ.differentiableOn one_ne_zero t (Ioo_subset_Icc_self ht)).differentiableAt
    (Icc_mem_nhds ht.1 ht.2)).hasDerivAt

private lemma cs_interval {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {z g : ℝ → E} (hp : IntervalPrimitive z g)
    {τ : ℝ → ℝ} (hτ : ContDiffOn ℝ 1 τ (Icc (0 : ℝ) 1))
    (hτd : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < deriv τ t)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hi_q : IntegrableOn (fun t => ‖g t‖ ^ 2 / deriv τ t) (Ioo a b) volume) :
    ‖z b - z a‖ ^ 2 ≤ (τ b - τ a) * ∫ t in Ioo a b, ‖g t‖ ^ 2 / deriv τ t := by
  have hsub : Icc a b ⊆ Ioo 0 1 := fun t ht => ⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩
  have hd_cont : ContinuousOn (deriv τ) (Icc a b) := (deriv_contOn_Ioo hτ).mono hsub
  have hd_int : IntegrableOn (deriv τ) (Ioo a b) volume :=
    hd_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hA_eq : (∫ t in Ioo a b, deriv τ t) = τ b - τ a := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hasDerivAt_on_Ioo hτ (hsub (Set.uIcc_of_le hab.le ▸ ht)))
      (hd_cont.intervalIntegrable_of_Icc hab.le)
  have hstrict : StrictMonoOn τ (Icc 0 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 1) hτ.continuousOn (by rw [interior_Icc]; exact hτd)
  have hA_pos : 0 < τ b - τ a :=
    sub_pos.mpr (hstrict ⟨ha.le, (hab.trans hb).le⟩ ⟨(ha.trans hab).le, hb.le⟩ hab)
  have hg_int : IntegrableOn (fun t => ‖g t‖) (Ioo a b) volume :=
    IntegrableOn.mono_set hp.2.1.norm (Ioo_subset_Ioo ha.le hb.le)
  set A := τ b - τ a
  set C := ∫ t in Ioo a b, ‖g t‖
  set B := ∫ t in Ioo a b, ‖g t‖ ^ 2 / deriv τ t
  set x := C / A
  have hquad_nn : 0 ≤ ∫ t in Ioo a b,
      (x ^ 2 * deriv τ t - 2 * x * ‖g t‖ + ‖g t‖ ^ 2 / deriv τ t) := by
    refine setIntegral_nonneg measurableSet_Ioo fun t ht => ?_
    have hd : 0 < deriv τ t := hτd t ⟨ha.trans ht.1, ht.2.trans hb⟩
    have hid : x ^ 2 * deriv τ t - 2 * x * ‖g t‖ + ‖g t‖ ^ 2 / deriv τ t =
        (x * deriv τ t - ‖g t‖) ^ 2 / deriv τ t := by
      field_simp [hd.ne']; ring
    rw [hid]; positivity
  have hquad_eval : (∫ t in Ioo a b,
      (x ^ 2 * deriv τ t - 2 * x * ‖g t‖ + ‖g t‖ ^ 2 / deriv τ t)) = x ^ 2 * A - 2 * x * C + B := by
    have h12 : IntegrableOn (fun t => x ^ 2 * deriv τ t - 2 * x * ‖g t‖) (Ioo a b) volume :=
      (hd_int.const_mul (x ^ 2)).sub (hg_int.const_mul (2 * x))
    rw [integral_add h12 hi_q, integral_sub (hd_int.const_mul (x ^ 2)) (hg_int.const_mul (2 * x)),
      integral_const_mul, integral_const_mul, hA_eq]
  have hCB : C ^ 2 ≤ A * B := by
    have h1 : 0 ≤ x ^ 2 * A - 2 * x * C + B := hquad_eval ▸ hquad_nn
    have h2 : A * (x ^ 2 * A - 2 * x * C + B) = A * B - C ^ 2 := by
      dsimp only [x]; field_simp [hA_pos.ne']; ring
    nlinarith [mul_nonneg hA_pos.le h1]
  have hnorm : ‖z b - z a‖ ≤ C := by
    rw [← (hp.2.2 a b ha.le hab.le hb.le).2]
    exact norm_integral_le_integral_norm _
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans hCB

/-- Unconditional proof of `L17Statement` via the 1-anchor Hardy–Poincaré argument. -/
theorem l17 : L17Statement := by
  intro E _ _ _ z g hp τ hτ hτd
  have : IsProbabilityMeasure chargeMeasure := chargeMeasure_isProbability
  have hz : Integrable z chargeMeasure := integrable_of_continuousOn_Icc hp.1
  have hz2 : Integrable (fun u => ‖z u‖ ^ 2) chargeMeasure :=
    integrable_of_continuousOn_Icc ((hp.1.norm).pow 2)
  refine ⟨hz, hz2, fun he => ?_⟩
  obtain ⟨u₀, hu₀, hτu₀⟩ := exists_mean_anchor hτ hτd
  have hstrict : StrictMonoOn τ (Icc 0 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 1) hτ.continuousOn (by rw [interior_Icc]; exact hτd)
  let I : ℝ → ℝ := fun t => ∫ s in Ioo (0 : ℝ) t, (coordMean τ - τ s) * bulkLaw s
  have hI_left_pos : ∀ a ∈ Ioo (0 : ℝ) u₀, 0 < I a := fun a ha => by
    refine integral_Ioo_pos_of_sub (a₁ := a / 4) (b₁ := 3 * a / 4)
      (c₀ := (coordMean τ - τ (3 * a / 4)) * bulkLaw (3 * a / 4))
      (integrableOn_mul_bulkLaw (continuousOn_const.sub hτ.continuousOn) measurableSet_Ioo
        (Ioo_subset_Ioo le_rfl (ha.2.trans hu₀.2).le))
      (fun s hs => mul_nonneg
        (sub_nonneg.mpr (hτu₀ ▸ hstrict.le_iff_le ⟨hs.1.le, (hs.2.trans (ha.2.trans hu₀.2)).le⟩
          (Ioo_subset_Icc_self hu₀) |>.mpr (hs.2.trans ha.2).le))
        (S.bulkLaw_nonneg s))
      (by linarith [ha.1]) (by linarith [ha.1]) (by linarith [ha.1])
      (mul_pos (sub_pos.mpr (hτu₀ ▸ hstrict ⟨by linarith [ha.1], by linarith [ha.2, hu₀.2]⟩
        (Ioo_subset_Icc_self hu₀) (by linarith [ha.1, ha.2])))
        (bulkLaw_pos ⟨by linarith [ha.1], by linarith [ha.2, hu₀.2]⟩))
      (fun s hs => mul_le_mul
        (sub_le_sub_left (hstrict.le_iff_le ⟨by linarith [ha.1, hs.1], by linarith [hs.2, ha.2, hu₀.2]⟩
          ⟨by linarith [ha.1], by linarith [ha.2, hu₀.2]⟩ |>.mpr hs.2.le) _)
        (bulkLaw_anti ⟨by linarith [ha.1, hs.1], by linarith [hs.2, ha.2, hu₀.2]⟩
          ⟨by linarith [ha.1], by linarith [ha.2, hu₀.2]⟩ hs.2.le)
        (bulkLaw_pos ⟨by linarith [ha.1], by linarith [ha.2, hu₀.2]⟩).le
        (sub_nonneg.mpr (by
          rw [← hτu₀]
          exact (hstrict.le_iff_le ⟨by linarith [ha.1, hs.1], by linarith [hs.2, ha.2, hu₀.2]⟩
            (Ioo_subset_Icc_self hu₀)).mpr (by linarith [ha.1, ha.2, hs.2]))))
  have hI_left_mono : ∀ {a t : ℝ}, 0 < a → a ≤ t → t ≤ u₀ → I a ≤ I t := by
    intro a t ha hat htu
    exact setIntegral_mono_set
      (integrableOn_mul_bulkLaw (continuousOn_const.sub hτ.continuousOn) measurableSet_Ioo
        (Ioo_subset_Ioo le_rfl (htu.trans hu₀.2.le)))
      ((ae_restrict_mem measurableSet_Ioo).mono fun s hs => mul_nonneg
        (sub_nonneg.mpr (by
          rw [← hτu₀]
          exact (hstrict.le_iff_le ⟨hs.1.le, (hs.2.trans_le (htu.trans hu₀.2.le)).le⟩
            (Ioo_subset_Icc_self hu₀)).mpr (hs.2.le.trans htu)))
        (S.bulkLaw_nonneg s))
      (Eventually.of_forall (Ioo_subset_Ioo_right hat))
  have hI_right_pos : ∀ b ∈ Ioo u₀ (1 : ℝ), 0 < I b := fun b hb => by
    change 0 < ∫ s in Ioo 0 b, (coordMean τ - τ s) * bulkLaw s
    rw [kernNum_eq_right hτ ⟨hu₀.1.trans hb.1, hb.2⟩]
    refine integral_Ioo_pos_of_sub (a₁ := (3 * b + 1) / 4) (b₁ := (b + 3) / 4)
      (c₀ := (τ ((3 * b + 1) / 4) - coordMean τ) * bulkLaw ((b + 3) / 4))
      (integrableOn_mul_bulkLaw (hτ.continuousOn.sub continuousOn_const) measurableSet_Ioo
        (Ioo_subset_Ioo (hu₀.1.trans hb.1).le le_rfl))
      (fun s hs => mul_nonneg
        (sub_nonneg.mpr (by
          rw [← hτu₀]
          exact (hstrict.le_iff_le (Ioo_subset_Icc_self hu₀)
            ⟨(hu₀.1.trans (hb.1.trans hs.1)).le, hs.2.le⟩).mpr (hb.1.trans hs.1).le))
        (S.bulkLaw_nonneg s))
      (by linarith [hb.2]) (by linarith [hb.2]) (by linarith [hb.2])
      (mul_pos (sub_pos.mpr (by
        rw [← hτu₀]
        exact hstrict (Ioo_subset_Icc_self hu₀)
          ⟨by linarith [hu₀.1, hb.1, hb.2], by linarith [hb.2]⟩ (by linarith [hb.1, hb.2])))
        (bulkLaw_pos ⟨by linarith [hu₀.1, hb.1, hb.2], by linarith [hb.2]⟩))
      (fun s hs => mul_le_mul
        (sub_le_sub_right (hstrict.le_iff_le ⟨by linarith [hu₀.1, hb.1, hb.2], by linarith [hb.2]⟩
          ⟨by linarith [hu₀.1, hb.1, hs.1], by linarith [hs.2, hb.2]⟩ |>.mpr hs.1.le) _)
        (bulkLaw_anti ⟨by linarith [hu₀.1, hb.1, hs.1], by linarith [hs.2, hb.2]⟩
          ⟨by linarith [hu₀.1, hb.1, hb.2], by linarith [hb.2]⟩ hs.2.le)
        (bulkLaw_pos ⟨by linarith [hu₀.1, hb.1, hb.2], by linarith [hb.2]⟩).le
        (sub_nonneg.mpr (by
          rw [← hτu₀]
          exact (hstrict.le_iff_le (Ioo_subset_Icc_self hu₀)
            ⟨by linarith [hu₀.1, hb.1, hb.2, hs.1], by linarith [hs.2, hb.2]⟩).mpr
              (by linarith [hb.1, hb.2, hs.1]))))
  have hI_right_anti : ∀ {t b : ℝ}, u₀ ≤ t → t ≤ b → b < 1 → I b ≤ I t := by
    intro t b hut htb hb1
    change (∫ s in Ioo 0 b, _) ≤ ∫ s in Ioo 0 t, _
    rw [kernNum_eq_right hτ ⟨hu₀.1.trans_le (hut.trans htb), hb1⟩,
      kernNum_eq_right hτ ⟨hu₀.1.trans_le hut, htb.trans_lt hb1⟩]
    exact setIntegral_mono_set
      (integrableOn_mul_bulkLaw (hτ.continuousOn.sub continuousOn_const) measurableSet_Ioo
        (Ioo_subset_Ioo (hu₀.1.trans_le hut).le le_rfl))
      ((ae_restrict_mem measurableSet_Ioo).mono fun s hs => mul_nonneg
        (sub_nonneg.mpr (by
          rw [← hτu₀]
          exact (hstrict.le_iff_le (Ioo_subset_Icc_self hu₀)
            ⟨(hu₀.1.trans_le hut).le.trans hs.1.le, hs.2.le⟩).mpr (hut.trans_lt hs.1).le))
        (S.bulkLaw_nonneg s))
      (Eventually.of_forall (Ioo_subset_Ioo_left htb))
  have hq_meas : AEMeasurable (fun t => ENNReal.ofReal (‖g t‖ ^ 2 / deriv τ t)) du := by
    have hg2 : AEMeasurable (fun t => ‖g t‖ ^ 2) du :=
      (hp.2.1.aestronglyMeasurable.norm.aemeasurable).pow_const 2
    have hd : AEMeasurable (deriv τ) du :=
      (deriv_contOn_Ioo hτ).aestronglyMeasurable measurableSet_Ioo |>.aemeasurable
    exact (hg2.div hd).ennreal_ofReal
  have hK_nn : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ K τ t := fun t ht => by
    unfold K; rw [ite_eq_left ht]
    refine div_nonneg ?_ (hτd t ht).le
    rcases le_or_gt t u₀ with hle | hgt
    · rcases eq_or_lt_of_le hle with hEq | hlt
      · rw [hEq]
        exact (hI_left_pos (u₀ / 2) ⟨by linarith [hu₀.1], by linarith [hu₀.1]⟩).le.trans
          (hI_left_mono (by linarith [hu₀.1]) (by linarith [hu₀.1]) le_rfl)
      · exact (hI_left_pos t ⟨ht.1, hlt⟩).le
    · exact (hI_right_pos t ⟨hgt, ht.2⟩).le
  have hq_int_on : ∀ {a b c₀ : ℝ}, 0 < a → a < b → b < 1 → 0 < c₀ →
      (∀ t ∈ Ioo a b, c₀ ≤ I t) → IntegrableOn (fun t => ‖g t‖ ^ 2 / deriv τ t) (Ioo a b) volume := by
    intro a b c₀ ha hab hb hc₀ hlow
    have hsub : Ioo a b ⊆ Ioo 0 1 := Ioo_subset_Ioo ha.le hb.le
    have hmeas : AEStronglyMeasurable (fun t => ‖g t‖ ^ 2 / deriv τ t) (volume.restrict (Ioo a b)) :=
      (((IntegrableOn.mono_set hp.2.1 hsub).aestronglyMeasurable.norm.pow 2).aemeasurable.div
        (((deriv_contOn_Ioo hτ).mono hsub |>.aestronglyMeasurable measurableSet_Ioo).aemeasurable)).aestronglyMeasurable
    refine ((IntegrableOn.mono_set he hsub).div_const c₀).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht01 : t ∈ Ioo (0 : ℝ) 1 := hsub ht
    have hd : 0 < deriv τ t := hτd t ht01
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hd.le)]
    have hKeq : K τ t = I t / deriv τ t := by unfold K; rw [ite_eq_left ht01]
    rw [hKeq]
    have h1 : c₀ * (‖g t‖ ^ 2 / deriv τ t) ≤ I t / deriv τ t * ‖g t‖ ^ 2 := by
      have : c₀ * (‖g t‖ ^ 2 / deriv τ t) = (c₀ / deriv τ t) * ‖g t‖ ^ 2 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hlow t ht) hd.le) (sq_nonneg _)
    exact (le_div_iff₀ hc₀).mpr (by linarith)
  let q : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (‖g t‖ ^ 2 / deriv τ t)
  have hleft : (∫⁻ u in Ioo (0 : ℝ) u₀, ENNReal.ofReal (‖z u - z u₀‖ ^ 2 * bulkLaw u)) ≤
      ∫⁻ t in Ioo (0 : ℝ) u₀, ENNReal.ofReal (K τ t * ‖g t‖ ^ 2) := by
    have hstep1 : (∫⁻ u in Ioo (0 : ℝ) u₀, ENNReal.ofReal (‖z u - z u₀‖ ^ 2 * bulkLaw u)) ≤
        ∫⁻ u in Ioo (0 : ℝ) u₀, ∫⁻ t in Ioo (0 : ℝ) u₀,
          if u < t then ENNReal.ofReal ((coordMean τ - τ u) * bulkLaw u) * q t else 0 := by
      refine setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ fun u hu => ?_)
      have hqi := hq_int_on hu.1 hu.2 hu₀.2 (hI_left_pos u hu)
        (fun t ht => hI_left_mono hu.1 ht.1.le ht.2.le)
      have hcs := cs_interval hp hτ hτd hu.1 hu.2 hu₀.2 hqi
      rw [norm_sub_rev (z u) (z u₀)]
      have hmul : ‖z u₀ - z u‖ ^ 2 * bulkLaw u ≤
          ((coordMean τ - τ u) * bulkLaw u) * ∫ t in Ioo u u₀, ‖g t‖ ^ 2 / deriv τ t := by
        rw [← hτu₀]
        have := mul_le_mul_of_nonneg_right hcs (S.bulkLaw_nonneg u)
        linarith
      calc ENNReal.ofReal (‖z u₀ - z u‖ ^ 2 * bulkLaw u)
          ≤ ENNReal.ofReal (((coordMean τ - τ u) * bulkLaw u) *
              ∫ t in Ioo u u₀, ‖g t‖ ^ 2 / deriv τ t) := ENNReal.ofReal_le_ofReal hmul
        _ = ENNReal.ofReal ((coordMean τ - τ u) * bulkLaw u) *
              ENNReal.ofReal (∫ t in Ioo u u₀, ‖g t‖ ^ 2 / deriv τ t) :=
            ENNReal.ofReal_mul (mul_nonneg
              (sub_nonneg.mpr (hτu₀ ▸ hstrict.le_iff_le ⟨hu.1.le, (hu.2.trans hu₀.2).le⟩
                (Ioo_subset_Icc_self hu₀) |>.mpr hu.2.le)) (S.bulkLaw_nonneg u))
        _ = ENNReal.ofReal ((coordMean τ - τ u) * bulkLaw u) * ∫⁻ t in Ioo u u₀, q t := by
            rw [ofReal_integral_eq_lintegral_ofReal hqi
              ((ae_restrict_mem measurableSet_Ioo).mono fun t ht =>
                div_nonneg (sq_nonneg _) (hτd t ⟨hu.1.trans ht.1, ht.2.trans hu₀.2⟩).le)]
        _ = ∫⁻ t in Ioo u u₀, ENNReal.ofReal ((coordMean τ - τ u) * bulkLaw u) * q t :=
            (lintegral_const_mul'' _ (hq_meas.mono_measure
              (Measure.restrict_mono (Ioo_subset_Ioo hu.1.le hu₀.2.le) le_rfl))).symm
        _ = ∫⁻ t in Ioo (0 : ℝ) u₀,
              if u < t then ENNReal.ofReal ((coordMean τ - τ u) * bulkLaw u) * q t else 0 := by
            rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
            refine lintegral_congr fun t => ?_
            by_cases h1 : t ∈ Ioo u u₀ <;> by_cases h2 : t ∈ Ioo (0 : ℝ) u₀
            · simp [h1, h2, h1.1]
            · exact absurd ⟨hu.1.trans h1.1, h1.2⟩ h2
            · have hnot : ¬ u < t := fun hlt => h1 ⟨hlt, h2.2⟩
              simp [h1, h2, hnot]
            · simp [h1, h2]
    have hmeas_prod : AEMeasurable
        (Function.uncurry fun u t : ℝ =>
          if u < t then ENNReal.ofReal ((coordMean τ - τ u) * bulkLaw u) * q t else 0)
        ((volume.restrict (Ioo (0 : ℝ) u₀)).prod (volume.restrict (Ioo (0 : ℝ) u₀))) := by
      have h1 : AEMeasurable (fun p : ℝ × ℝ => ENNReal.ofReal ((coordMean τ - τ p.1) * bulkLaw p.1))
          ((volume.restrict (Ioo (0 : ℝ) u₀)).prod (volume.restrict (Ioo (0 : ℝ) u₀))) := by
        have hm : AEMeasurable (fun u => ENNReal.ofReal ((coordMean τ - τ u) * bulkLaw u))
            (volume.restrict (Ioo (0 : ℝ) u₀)) :=
          (((continuousOn_const.sub hτ.continuousOn).mono
            (Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl hu₀.2.le))
            |>.aestronglyMeasurable measurableSet_Ioo).mul
            S.bulkLaw_measurable.aestronglyMeasurable).aemeasurable.ennreal_ofReal
        exact hm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
      have h2 : AEMeasurable (fun p : ℝ × ℝ => q p.2)
          ((volume.restrict (Ioo (0 : ℝ) u₀)).prod (volume.restrict (Ioo (0 : ℝ) u₀))) :=
        (hq_meas.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_right hu₀.2.le) le_rfl)).comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd
      exact (h1.mul h2).indicator (isOpen_lt continuous_fst continuous_snd).measurableSet
        |>.congr (ae_of_all _ fun ⟨u, t⟩ => by
          by_cases h : u < t <;> simp [Function.uncurry, Set.indicator, h])
    refine hstep1.trans ?_
    rw [lintegral_lintegral_swap hmeas_prod]
    refine setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ fun t ht => ?_)
    have hinner : (∫⁻ u in Ioo (0 : ℝ) u₀,
        if u < t then ENNReal.ofReal ((coordMean τ - τ u) * bulkLaw u) * q t else 0) =
        (∫⁻ u in Ioo (0 : ℝ) t, ENNReal.ofReal ((coordMean τ - τ u) * bulkLaw u)) * q t := by
      have hmL : AEMeasurable (fun u => ENNReal.ofReal ((coordMean τ - τ u) * bulkLaw u))
          (volume.restrict (Ioo (0 : ℝ) t)) :=
        (((continuousOn_const.sub hτ.continuousOn).mono
          (Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl (ht.2.trans hu₀.2).le))
          |>.aestronglyMeasurable measurableSet_Ioo).mul
          S.bulkLaw_measurable.aestronglyMeasurable).aemeasurable.ennreal_ofReal
      rw [← lintegral_mul_const'' (q t) hmL,
        ← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun u => ?_
      by_cases h1 : u ∈ Ioo (0 : ℝ) u₀ <;> by_cases h2 : u ∈ Ioo (0 : ℝ) t
      · simp [h1, h2, h2.2]
      · have hnot : ¬ u < t := fun hlt => h2 ⟨h1.1, hlt⟩
        simp [h1, h2, hnot]
      · exact absurd ⟨h2.1, h2.2.trans ht.2⟩ h1
      · simp [h1, h2]
    have hiL : IntegrableOn (fun s => (coordMean τ - τ s) * bulkLaw s) (Ioo (0 : ℝ) t) volume :=
      integrableOn_mul_bulkLaw (f := fun s => coordMean τ - τ s) (continuousOn_const.sub hτ.continuousOn)
        measurableSet_Ioo (Ioo_subset_Ioo le_rfl (ht.2.trans hu₀.2).le)
    rw [hinner, ← ofReal_integral_eq_lintegral_ofReal hiL
      ((ae_restrict_mem measurableSet_Ioo).mono fun s hs => mul_nonneg
        (sub_nonneg.mpr (by
          rw [← hτu₀]
          exact (hstrict.le_iff_le ⟨hs.1.le, (hs.2.trans (ht.2.trans hu₀.2)).le⟩
            (Ioo_subset_Icc_self hu₀)).mpr (hs.2.trans ht.2).le)) (S.bulkLaw_nonneg s))]
    dsimp only [q]
    rw [← ENNReal.ofReal_mul (hI_left_pos t ht).le]
    have hKeq : I t * (‖g t‖ ^ 2 / deriv τ t) = K τ t * ‖g t‖ ^ 2 := by
      unfold K; rw [ite_eq_left ⟨ht.1, ht.2.trans hu₀.2⟩]; dsimp only [I]; ring
    rw [hKeq]
  have hright : (∫⁻ u in Ioo u₀ (1 : ℝ), ENNReal.ofReal (‖z u - z u₀‖ ^ 2 * bulkLaw u)) ≤
      ∫⁻ t in Ioo u₀ (1 : ℝ), ENNReal.ofReal (K τ t * ‖g t‖ ^ 2) := by
    have hstep1 : (∫⁻ u in Ioo u₀ (1 : ℝ), ENNReal.ofReal (‖z u - z u₀‖ ^ 2 * bulkLaw u)) ≤
        ∫⁻ u in Ioo u₀ (1 : ℝ), ∫⁻ t in Ioo u₀ (1 : ℝ),
          if t < u then ENNReal.ofReal ((τ u - coordMean τ) * bulkLaw u) * q t else 0 := by
      refine setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ fun u hu => ?_)
      have hqi := hq_int_on hu₀.1 hu.1 hu.2 (hI_right_pos u hu)
        (fun t ht => hI_right_anti ht.1.le ht.2.le hu.2)
      have hcs := cs_interval hp hτ hτd hu₀.1 hu.1 hu.2 hqi
      have hmul : ‖z u - z u₀‖ ^ 2 * bulkLaw u ≤
          ((τ u - coordMean τ) * bulkLaw u) * ∫ t in Ioo u₀ u, ‖g t‖ ^ 2 / deriv τ t := by
        rw [← hτu₀]
        have := mul_le_mul_of_nonneg_right hcs (S.bulkLaw_nonneg u)
        linarith
      calc ENNReal.ofReal (‖z u - z u₀‖ ^ 2 * bulkLaw u)
          ≤ ENNReal.ofReal (((τ u - coordMean τ) * bulkLaw u) *
              ∫ t in Ioo u₀ u, ‖g t‖ ^ 2 / deriv τ t) := ENNReal.ofReal_le_ofReal hmul
        _ = ENNReal.ofReal ((τ u - coordMean τ) * bulkLaw u) *
              ENNReal.ofReal (∫ t in Ioo u₀ u, ‖g t‖ ^ 2 / deriv τ t) :=
            ENNReal.ofReal_mul (mul_nonneg
              (sub_nonneg.mpr (hτu₀ ▸ hstrict.le_iff_le (Ioo_subset_Icc_self hu₀)
                ⟨(hu₀.1.trans hu.1).le, hu.2.le⟩ |>.mpr hu.1.le)) (S.bulkLaw_nonneg u))
        _ = ENNReal.ofReal ((τ u - coordMean τ) * bulkLaw u) * ∫⁻ t in Ioo u₀ u, q t := by
            rw [ofReal_integral_eq_lintegral_ofReal hqi
              ((ae_restrict_mem measurableSet_Ioo).mono fun t ht =>
                div_nonneg (sq_nonneg _) (hτd t ⟨hu₀.1.trans ht.1, ht.2.trans hu.2⟩).le)]
        _ = ∫⁻ t in Ioo u₀ u, ENNReal.ofReal ((τ u - coordMean τ) * bulkLaw u) * q t :=
            (lintegral_const_mul'' _ (hq_meas.mono_measure
              (Measure.restrict_mono (Ioo_subset_Ioo hu₀.1.le hu.2.le) le_rfl))).symm
        _ = ∫⁻ t in Ioo u₀ (1 : ℝ),
              if t < u then ENNReal.ofReal ((τ u - coordMean τ) * bulkLaw u) * q t else 0 := by
            rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
            refine lintegral_congr fun t => ?_
            by_cases h1 : t ∈ Ioo u₀ u <;> by_cases h2 : t ∈ Ioo u₀ (1 : ℝ)
            · simp [h1, h2, h1.2]
            · exact absurd ⟨h1.1, h1.2.trans hu.2⟩ h2
            · have hnot : ¬ t < u := fun hlt => h1 ⟨h2.1, hlt⟩
              simp [h1, h2, hnot]
            · simp [h1, h2]
    have hmeas_prod : AEMeasurable
        (Function.uncurry fun u t : ℝ =>
          if t < u then ENNReal.ofReal ((τ u - coordMean τ) * bulkLaw u) * q t else 0)
        ((volume.restrict (Ioo u₀ (1 : ℝ))).prod (volume.restrict (Ioo u₀ (1 : ℝ)))) := by
      have h1 : AEMeasurable (fun p : ℝ × ℝ => ENNReal.ofReal ((τ p.1 - coordMean τ) * bulkLaw p.1))
          ((volume.restrict (Ioo u₀ (1 : ℝ))).prod (volume.restrict (Ioo u₀ (1 : ℝ)))) := by
        have hm : AEMeasurable (fun u => ENNReal.ofReal ((τ u - coordMean τ) * bulkLaw u))
            (volume.restrict (Ioo u₀ (1 : ℝ))) :=
          (((hτ.continuousOn.sub continuousOn_const).mono
            (Ioo_subset_Icc_self.trans (Icc_subset_Icc hu₀.1.le le_rfl))
            |>.aestronglyMeasurable measurableSet_Ioo).mul
            S.bulkLaw_measurable.aestronglyMeasurable).aemeasurable.ennreal_ofReal
        exact hm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
      have h2 : AEMeasurable (fun p : ℝ × ℝ => q p.2)
          ((volume.restrict (Ioo u₀ (1 : ℝ))).prod (volume.restrict (Ioo u₀ (1 : ℝ)))) :=
        (hq_meas.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_left hu₀.1.le) le_rfl)).comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd
      exact (h1.mul h2).indicator (isOpen_lt continuous_snd continuous_fst).measurableSet
        |>.congr (ae_of_all _ fun ⟨u, t⟩ => by
          by_cases h : t < u <;> simp [Function.uncurry, Set.indicator, h])
    refine hstep1.trans ?_
    rw [lintegral_lintegral_swap hmeas_prod]
    refine setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ fun t ht => ?_)
    have hinner : (∫⁻ u in Ioo u₀ (1 : ℝ),
        if t < u then ENNReal.ofReal ((τ u - coordMean τ) * bulkLaw u) * q t else 0) =
        (∫⁻ u in Ioo t (1 : ℝ), ENNReal.ofReal ((τ u - coordMean τ) * bulkLaw u)) * q t := by
      have hmR : AEMeasurable (fun u => ENNReal.ofReal ((τ u - coordMean τ) * bulkLaw u))
          (volume.restrict (Ioo t (1 : ℝ))) :=
        (((hτ.continuousOn.sub continuousOn_const).mono
          (Ioo_subset_Icc_self.trans (Icc_subset_Icc (hu₀.1.trans ht.1).le le_rfl))
          |>.aestronglyMeasurable measurableSet_Ioo).mul
          S.bulkLaw_measurable.aestronglyMeasurable).aemeasurable.ennreal_ofReal
      rw [← lintegral_mul_const'' (q t) hmR,
        ← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun u => ?_
      by_cases h1 : u ∈ Ioo u₀ (1 : ℝ) <;> by_cases h2 : u ∈ Ioo t (1 : ℝ)
      · simp [h1, h2, h2.1]
      · have hnot : ¬ t < u := fun hlt => h2 ⟨hlt, h1.2⟩
        simp [h1, h2, hnot]
      · exact absurd ⟨ht.1.trans h2.1, h2.2⟩ h1
      · simp [h1, h2]
    have hiR : IntegrableOn (fun s => (τ s - coordMean τ) * bulkLaw s) (Ioo t (1 : ℝ)) volume :=
      integrableOn_mul_bulkLaw (f := fun s => τ s - coordMean τ) (hτ.continuousOn.sub continuousOn_const)
        measurableSet_Ioo (Ioo_subset_Ioo (hu₀.1.trans ht.1).le le_rfl)
    rw [hinner, ← ofReal_integral_eq_lintegral_ofReal hiR
      ((ae_restrict_mem measurableSet_Ioo).mono fun s hs => mul_nonneg
        (sub_nonneg.mpr (by
          rw [← hτu₀]
          exact (hstrict.le_iff_le (Ioo_subset_Icc_self hu₀)
            ⟨(hu₀.1.trans (ht.1.trans hs.1)).le, hs.2.le⟩).mpr (ht.1.trans hs.1).le)) (S.bulkLaw_nonneg s)),
      ← kernNum_eq_right hτ ⟨hu₀.1.trans ht.1, ht.2⟩]
    dsimp only [q]
    rw [← ENNReal.ofReal_mul (hI_right_pos t ht).le]
    have hKeq : I t * (‖g t‖ ^ 2 / deriv τ t) = K τ t * ‖g t‖ ^ 2 := by
      unfold K; rw [ite_eq_left ⟨hu₀.1.trans ht.1, ht.2⟩]; dsimp only [I]; ring
    rw [hKeq]
  have hunion : Ioo (0 : ℝ) u₀ ∪ Ioo u₀ 1 =ᵐ[volume] Ioo 0 1 := by
    have hsub : Ioo (0 : ℝ) u₀ ∪ Ioo u₀ 1 ⊆ Ioo 0 1 :=
      union_subset (Ioo_subset_Ioo_right hu₀.2.le) (Ioo_subset_Ioo_left hu₀.1.le)
    have hdiff : Ioo (0 : ℝ) 1 \ (Ioo 0 u₀ ∪ Ioo u₀ 1) ⊆ {u₀} := by
      intro x ⟨hx, hnot⟩
      rw [mem_singleton_iff]
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hnot (Or.inl ⟨hx.1, hlt⟩)
      · exact hnot (Or.inr ⟨hgt, hx.2⟩)
    exact ((ae_eq_set (μ := volume)).mpr
      ⟨measure_mono_null hdiff (measure_singleton u₀),
        measure_mono_null (sdiff_eq_empty.mpr hsub).subset (by simp)⟩).symm
  have hdisj : Disjoint (Ioo (0 : ℝ) u₀) (Ioo u₀ 1) :=
    disjoint_left.mpr fun _ h1 h2 => not_lt_of_gt h1.2 h2.1
  have htot : (∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal (‖z u - z u₀‖ ^ 2 * bulkLaw u)) ≤
      ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (K τ t * ‖g t‖ ^ 2) := by
    rw [← setLIntegral_congr hunion, lintegral_union measurableSet_Ioo hdisj,
      ← setLIntegral_congr hunion, lintegral_union measurableSet_Ioo hdisj]
    exact add_le_add hleft hright
  have hanchor_int : IntegrableOn (fun u => ‖z u - z u₀‖ ^ 2 * bulkLaw u) (Ioo 0 1) volume :=
    integrableOn_mul_bulkLaw (((hp.1.sub continuousOn_const).norm).pow 2) measurableSet_Ioo Subset.rfl
  have hanchor_eq : (∫ u, ‖z u - z u₀‖ ^ 2 ∂chargeMeasure) =
      ∫ u in Ioo (0 : ℝ) 1, ‖z u - z u₀‖ ^ 2 * bulkLaw u := by
    rw [← Measure.restrict_eq_self_of_ae_mem ae_mem_Ioo_chargeMeasure,
      setIntegral_chargeMeasure_eq measurableSet_Ioo]
  have hofReal : ENNReal.ofReal (∫ u, ‖z u - z u₀‖ ^ 2 ∂chargeMeasure) ≤
      ENNReal.ofReal (∫ t, K τ t * ‖g t‖ ^ 2 ∂du) := by
    rw [hanchor_eq, ofReal_integral_eq_lintegral_ofReal hanchor_int
      ((ae_restrict_mem measurableSet_Ioo).mono fun u _ => mul_nonneg (sq_nonneg _) (S.bulkLaw_nonneg u)),
      ofReal_integral_eq_lintegral_ofReal he
      ((ae_restrict_mem measurableSet_Ioo).mono fun t ht => mul_nonneg (hK_nn t ht) (sq_nonneg _))]
    exact htot
  have he_nn : 0 ≤ ∫ t, K τ t * ‖g t‖ ^ 2 ∂du :=
    integral_nonneg_of_ae ((ae_restrict_mem measurableSet_Ioo).mono fun t ht =>
      mul_nonneg (hK_nn t ht) (sq_nonneg _))
  exact (variance_le_anchor hz hz2 (z u₀)).trans ((ENNReal.ofReal_le_ofReal_iff he_nn).mp hofReal)

end
end LiebOxford.Blueprint.C0.Y
