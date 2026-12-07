import LO_C0_Y_L7
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Flat-Slab Wave Identities: `L9` (`B₁ = B₂`) and `L10` (`H ≤ B`, `Integrable hKernel`)

Replaces the 4D graph-domain divergence machinery (`L8`, `L9`, `L10`, ~3,700 lines) with
two flat-slab divergence identities on `ℝ³ × [ε, T]`, 1D `h4s` mass-coordinate substitution,
1D integration by parts, and Fatou's lemma (`lintegral_liminf_le`).
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal Gradient BigOperators
open LiebOxford.Blueprint.OneSided

namespace LiebOxford.Blueprint.C0.Y
noncomputable section

open _root_.LiebOxford.Blueprint.C0.Units (raw)
local notation "dν" => Units.raw.space

/-! ### Whole-space divergence theorem for integrable `C¹` fields -/

private lemma norm_spaceDiv_le (W : R3 → R3) (y : R3) :
    |OneSided.A.spaceDiv W y| ≤ 3 * ‖fderiv ℝ W y‖ := by
  unfold OneSided.A.spaceDiv
  have hsum : |∑ i : Fin 3, inner ℝ (fderiv ℝ W y (EuclideanSpace.single i (1 : ℝ)))
      (EuclideanSpace.single i (1 : ℝ))| ≤
      ∑ i : Fin 3, |inner ℝ (fderiv ℝ W y (EuclideanSpace.single i (1 : ℝ)))
        (EuclideanSpace.single i (1 : ℝ))| := Finset.abs_sum_le_sum_abs _ _
  refine hsum.trans ?_
  calc ∑ i : Fin 3, |inner ℝ (fderiv ℝ W y (EuclideanSpace.single i (1 : ℝ)))
          (EuclideanSpace.single i (1 : ℝ))|
      ≤ ∑ _i : Fin 3, ‖fderiv ℝ W y‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        have he : ‖(EuclideanSpace.single i (1 : ℝ) : R3)‖ = 1 := by simp
        calc |inner ℝ (fderiv ℝ W y (EuclideanSpace.single i (1 : ℝ)))
                (EuclideanSpace.single i (1 : ℝ))|
            ≤ ‖fderiv ℝ W y (EuclideanSpace.single i (1 : ℝ))‖ *
                ‖(EuclideanSpace.single i (1 : ℝ) : R3)‖ := abs_real_inner_le_norm _ _
          _ ≤ (‖fderiv ℝ W y‖ * ‖(EuclideanSpace.single i (1 : ℝ) : R3)‖) *
                ‖(EuclideanSpace.single i (1 : ℝ) : R3)‖ :=
              mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
          _ = ‖fderiv ℝ W y‖ := by rw [he]; ring
    _ = 3 * ‖fderiv ℝ W y‖ := by simp

private lemma integral_spaceDiv_eq_zero_of_integrable {W : R3 → R3} (hW : ContDiff ℝ 1 W)
    (hWi : Integrable W volume)
    (hWd : Integrable (fun y => ‖fderiv ℝ W y‖) volume) :
    (∫ y : R3, OneSided.A.spaceDiv W y ∂dν) = 0 := by
  rw [integral_raw_eq_real]
  suffices hvol : (∫ y : R3, OneSided.A.spaceDiv W y) = 0 by rw [hvol, mul_zero]
  let e (i : Fin 3) : R3 := EuclideanSpace.single i 1
  have he_norm (i : Fin 3) : ‖e i‖ = 1 := by simp [e]
  let g (i : Fin 3) (y : R3) : ℝ := inner ℝ (W y) (e i)
  have hg_eq (i : Fin 3) : g i = ⇑(innerSL ℝ (e i)) ∘ W :=
    funext fun z => by simp [g, real_inner_comm]
  have hg_cd (i : Fin 3) : ContDiff ℝ 1 (g i) := by
    rw [hg_eq i]; exact (innerSL ℝ (e i)).contDiff.comp hW
  have hg_fderiv (i : Fin 3) (y : R3) :
      fderiv ℝ (g i) y (e i) = inner ℝ (fderiv ℝ W y (e i)) (e i) := by
    rw [hg_eq i, ((innerSL ℝ (e i)).hasFDerivAt.comp y
      (hW.differentiable one_ne_zero y).hasFDerivAt).fderiv]
    simp [real_inner_comm]
  have hg_int (i : Fin 3) : Integrable (g i) volume := by
    refine hWi.norm.mono' (hg_cd i).continuous.aestronglyMeasurable (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs]
    calc |inner ℝ (W y) (e i)| ≤ ‖W y‖ * ‖e i‖ := abs_real_inner_le_norm _ _
      _ = ‖W y‖ := by rw [he_norm i, mul_one]
  have hdg_int (i : Fin 3) : Integrable (fun y => fderiv ℝ (g i) y (e i)) volume := by
    have hc : Continuous (fun y => fderiv ℝ (g i) y (e i)) :=
      ((hg_cd i).continuous_fderiv one_ne_zero).clm_apply continuous_const
    refine hWd.mono' hc.aestronglyMeasurable (ae_of_all _ fun y => ?_)
    rw [hg_fderiv, Real.norm_eq_abs]
    calc |inner ℝ (fderiv ℝ W y (e i)) (e i)| ≤ ‖fderiv ℝ W y (e i)‖ * ‖e i‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ (‖fderiv ℝ W y‖ * ‖e i‖) * ‖e i‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = ‖fderiv ℝ W y‖ := by rw [he_norm i]; ring
  have hpart (i : Fin 3) : (∫ y : R3, fderiv ℝ (g i) y (e i)) = 0 := by
    have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (μ := (volume : Measure R3)) (f := fun _ : R3 => (1 : ℝ)) (g := g i) (v := e i)
      (by simp) (by simpa using hdg_int i) (by simpa using hg_int i)
      (fun z _ => differentiableAt_const (1 : ℝ))
      (fun z _ => (hg_cd i).differentiable one_ne_zero z)
    simpa using hibp
  unfold OneSided.A.spaceDiv
  change (∫ y : R3, ∑ i : Fin 3, inner ℝ (fderiv ℝ W y (e i)) (e i)) = 0
  simp_rw [← hg_fderiv]
  rw [integral_finsetSum _ fun i _ => hdg_int i]
  simp [hpart]

/-! ### Minimal cubic `C¹` ramp on `[0, 1]` -/

private def ramp (s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else if 1 ≤ s then 1 else 3 * s ^ 2 - 2 * s ^ 3

private def rampDeriv (s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else if 1 ≤ s then 0 else 6 * s * (1 - s)

private lemma ramp_eq_zero {s : ℝ} (hs : s ≤ 0) : ramp s = 0 := by
  unfold ramp; rw [ite_eq_left hs]

private lemma ramp_eq_one {s : ℝ} (hs : 1 ≤ s) : ramp s = 1 := by
  unfold ramp; rw [ite_eq_right (by linarith), ite_eq_left hs]

private lemma ramp_eq_poly {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    ramp s = 3 * s ^ 2 - 2 * s ^ 3 := by
  unfold ramp
  rcases eq_or_lt_of_le h0 with rfl | h0'
  · simp
  · rcases eq_or_lt_of_le h1 with rfl | h1'
    · rw [ite_eq_right (by linarith), ite_eq_left le_rfl]; norm_num
    · rw [ite_eq_right (not_le.mpr h0'), ite_eq_right (not_le.mpr h1')]

private lemma rampDeriv_nonneg (s : ℝ) : 0 ≤ rampDeriv s := by
  unfold rampDeriv
  split_ifs with h0 h1
  · exact le_rfl
  · exact le_rfl
  · push Not at h0 h1; nlinarith

private lemma rampDeriv_le (s : ℝ) : rampDeriv s ≤ 2 := by
  unfold rampDeriv
  split_ifs with h0 h1
  · norm_num
  · norm_num
  · push Not at h0 h1; nlinarith [sq_nonneg (s - 1 / 2)]

private lemma rampDeriv_pos {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : 0 < rampDeriv s := by
  unfold rampDeriv
  rw [ite_eq_right (not_le.mpr hs.1), ite_eq_right (not_le.mpr hs.2)]
  nlinarith [hs.1, hs.2]

private lemma rampDeriv_eq_zero {s : ℝ} (hs : s ∉ Ioo (0 : ℝ) 1) : rampDeriv s = 0 := by
  unfold rampDeriv
  by_cases h0 : s ≤ 0
  · rw [ite_eq_left h0]
  · rw [ite_eq_right h0, ite_eq_left (le_of_not_gt fun h1 => hs ⟨lt_of_not_ge h0, h1⟩)]

private lemma hasDerivAt_ramp (s : ℝ) : HasDerivAt ramp (rampDeriv s) s := by
  have hpoly : ∀ x : ℝ, HasDerivAt (fun t : ℝ => 3 * t ^ 2 - 2 * t ^ 3) (6 * x * (1 - x)) x := by
    intro x
    exact (((hasDerivAt_pow 2 x).const_mul (3 : ℝ)).sub
      ((hasDerivAt_pow 3 x).const_mul (2 : ℝ))).congr_deriv (by ring)
  rcases lt_trichotomy s 0 with hlt0 | rfl | hgt0
  · rw [rampDeriv, ite_eq_left hlt0.le]
    exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds hlt0) fun x hx => ramp_eq_zero hx.le)
  · have hL : HasDerivWithinAt ramp 0 (Iic 0) 0 :=
      (hasDerivAt_const (0 : ℝ) 0).hasDerivWithinAt.congr
        (fun x hx => ramp_eq_zero hx) (ramp_eq_zero le_rfl)
    have hR : HasDerivWithinAt ramp 0 (Ici 0) 0 := by
      have hd := (hpoly 0).hasDerivWithinAt (s := Ici 0)
      rw [show 6 * (0 : ℝ) * (1 - 0) = 0 by norm_num] at hd
      refine hd.congr_of_eventuallyEq ?_ (by simp [ramp_eq_zero le_rfl])
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one), self_mem_nhdsWithin] with x hx1 hx0
      exact ramp_eq_poly hx0 hx1.le
    rw [rampDeriv, ite_eq_left le_rfl, ← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (0 : ℝ))]
    exact hL.union hR
  · rcases lt_trichotomy s 1 with hlt1 | rfl | hgt1
    · rw [rampDeriv, ite_eq_right (not_le.mpr hgt0), ite_eq_right (not_le.mpr hlt1)]
      exact (hpoly s).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioo_mem_nhds hgt0 hlt1) fun x hx => ramp_eq_poly hx.1.le hx.2.le)
    · have hL : HasDerivWithinAt ramp 0 (Iic 1) 1 := by
        have hd := (hpoly 1).hasDerivWithinAt (s := Iic 1)
        rw [show 6 * (1 : ℝ) * (1 - 1) = 0 by norm_num] at hd
        refine hd.congr_of_eventuallyEq ?_ (by rw [ramp_eq_one le_rfl]; norm_num)
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one), self_mem_nhdsWithin] with x hx0 hx1
        exact ramp_eq_poly hx0.le hx1
      have hR : HasDerivWithinAt ramp 0 (Ici 1) 1 :=
        (hasDerivAt_const (1 : ℝ) 1).hasDerivWithinAt.congr
          (fun x hx => ramp_eq_one hx) (ramp_eq_one le_rfl)
      rw [rampDeriv, ite_eq_right (by norm_num), ite_eq_left le_rfl,
        ← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (1 : ℝ))]
      exact hL.union hR
    · rw [rampDeriv, ite_eq_right (by linarith), ite_eq_left hgt1.le]
      exact (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioi_mem_nhds hgt1) fun x hx => ramp_eq_one hx.le)

private lemma continuous_rampDeriv : Continuous rampDeriv := by
  have hc1 : Continuous (fun s : ℝ => if 1 ≤ s then (0 : ℝ) else 6 * s * (1 - s)) :=
    Continuous.if_le continuous_const (by fun_prop) continuous_const continuous_id
      (fun s hs => by rw [← hs]; norm_num)
  exact Continuous.if_le continuous_const hc1 continuous_id continuous_const
    (fun s hs => by rw [hs]; simp)

private lemma contDiff_ramp : ContDiff ℝ 1 ramp :=
  contDiff_one_iff_deriv.mpr ⟨fun s => (hasDerivAt_ramp s).differentiableAt,
    (funext fun s => (hasDerivAt_ramp s).deriv) ▸ continuous_rampDeriv⟩

private lemma ramp_mem_Icc (s : ℝ) : ramp s ∈ Icc (0 : ℝ) 1 := by
  have hmono : Monotone ramp := monotone_of_deriv_nonneg
    (fun x => (hasDerivAt_ramp x).differentiableAt)
    (fun x => (hasDerivAt_ramp x).deriv ▸ rampDeriv_nonneg x)
  exact ⟨by by_cases h : s ≤ 0
            · rw [ramp_eq_zero h]
            · exact (ramp_eq_zero le_rfl).symm.trans_le (hmono (le_of_not_ge h)),
         by by_cases h : 1 ≤ s
            · rw [ramp_eq_one h]
            · exact (hmono (le_of_not_ge h)).trans_eq (ramp_eq_one le_rfl)⟩

/-! ### Flat-slab divergence theorem on `ℝ³ × [ε, T]` -/

private lemma flatSlab_identity {ε T : ℝ} (hεT : ε ≤ T)
    {W : R3 × ℝ → R3} {E E' src : R3 × ℝ → ℝ}
    (hW_cd : ∀ t ∈ Icc ε T, ContDiff ℝ 1 (fun y => W (y, t)))
    (hW_bd : ∃ K, ∀ y, ∀ t ∈ Icc ε T,
      ‖W (y, t)‖ ≤ K / (1 + ‖y‖) ^ 8 ∧ ‖fderiv ℝ (fun z => W (z, t)) y‖ ≤ K / (1 + ‖y‖) ^ 8)
    (hE_cont : ContinuousOn E (univ ×ˢ Icc ε T))
    (hE_bd : ∃ K, ∀ y, ∀ t ∈ Icc ε T, |E (y, t)| ≤ K / (1 + ‖y‖) ^ 8)
    (hE_deriv : ∀ y, ∀ t ∈ Icc ε T, HasDerivAt (fun s => E (y, s)) (E' (y, t)) t)
    (hE'_cont : ContinuousOn E' (univ ×ˢ Icc ε T))
    (hE'_bd : ∃ K, ∀ y, ∀ t ∈ Icc ε T, |E' (y, t)| ≤ K / (1 + ‖y‖) ^ 8)
    (hsrc_cont : ContinuousOn src (univ ×ˢ Icc ε T))
    (hsrc_bd : ∃ K, ∀ y, ∀ t ∈ Icc ε T, |src (y, t)| ≤ K / (1 + ‖y‖) ^ 8)
    (hpde : ∀ y, ∀ t ∈ Icc ε T,
      E' (y, t) - OneSided.A.spaceDiv (fun z => W (z, t)) y = src (y, t)) :
    (∫ p, src p ∂(Measure.prod dν (volume.restrict (Ioc ε T)))) =
      (∫ y, E (y, T) ∂dν) - ∫ y, E (y, ε) ∂dν := by
  let μ := Measure.prod dν (volume.restrict (Ioc ε T))
  obtain ⟨KW, hKW⟩ := hW_bd
  obtain ⟨KE, hKE⟩ := hE_bd
  obtain ⟨KE', hKE'⟩ := hE'_bd
  obtain ⟨Ks, hKs⟩ := hsrc_bd
  have hsub_ae : ∀ᵐ p : R3 × ℝ ∂μ, p ∈ univ ×ˢ Ioc ε T :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc) |>.mono fun p hp =>
      ⟨mem_univ _, hp⟩
  have hdom_slab : ∀ K : ℝ, Integrable (fun p : R3 × ℝ => K / (1 + ‖p.1‖) ^ 8) μ := fun K => by
    have h1 := integrable_const_div_one_add_norm_pow K (n := 8) (by norm_num)
    have h2 : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Ioc ε T)) :=
      continuousOn_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    simpa [μ] using h1.mul_prod h2
  have hmeas_slab : ∀ {f : R3 × ℝ → ℝ}, ContinuousOn f (univ ×ˢ Icc ε T) →
      AEStronglyMeasurable f μ := fun hf => by
    have h := (hf.mono (prod_mono Subset.rfl Ioc_subset_Icc_self)).aestronglyMeasurable
      (MeasurableSet.univ.prod measurableSet_Ioc) (μ := μ)
    rwa [Measure.restrict_eq_self_of_ae_mem hsub_ae] at h
  have hsrc_int : Integrable src μ :=
    (hdom_slab Ks).mono' (hmeas_slab hsrc_cont)
      (hsub_ae.mono fun p hp => by rw [Real.norm_eq_abs]; exact hKs p.1 p.2 (Ioc_subset_Icc_self hp.2))
  have hE'_int : Integrable E' μ :=
    (hdom_slab KE').mono' (hmeas_slab hE'_cont)
      (hsub_ae.mono fun p hp => by rw [Real.norm_eq_abs]; exact hKE' p.1 p.2 (Ioc_subset_Icc_self hp.2))
  have hE_slice_int : ∀ t ∈ Icc ε T, Integrable (fun y => E (y, t)) dν := fun t ht =>
    (integrable_const_div_one_add_norm_pow KE (n := 8) (by norm_num)).mono'
      (continuousOn_univ.mp (hE_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun y _ => ⟨mem_univ _, ht⟩))).aestronglyMeasurable
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hKE y t ht)
  have hslice_eq : ∀ t ∈ Ioc ε T, (∫ y, src (y, t) ∂dν) = ∫ y, E' (y, t) ∂dν := by
    intro t ht
    have htIcc : t ∈ Icc ε T := Ioc_subset_Icc_self ht
    have hWt_int : Integrable (fun y => W (y, t)) volume :=
      (integrable_raw_iff.mp (integrable_const_div_one_add_norm_pow KW (n := 8) (by norm_num))).mono'
        (hW_cd t htIcc).continuous.aestronglyMeasurable
        (ae_of_all _ fun y => (hKW y t htIcc).1)
    have hWt_fderiv_int : Integrable (fun y => ‖fderiv ℝ (fun z => W (z, t)) y‖) volume :=
      (integrable_raw_iff.mp (integrable_const_div_one_add_norm_pow KW (n := 8) (by norm_num))).mono'
        ((hW_cd t htIcc).continuous_fderiv one_ne_zero).norm.aestronglyMeasurable
        (ae_of_all _ fun y => by rw [norm_norm]; exact (hKW y t htIcc).2)
    have hdiv0 : (∫ y, OneSided.A.spaceDiv (fun z => W (z, t)) y ∂dν) = 0 :=
      integral_spaceDiv_eq_zero_of_integrable (hW_cd t htIcc) hWt_int hWt_fderiv_int
    have hdiv_int : Integrable (fun y => OneSided.A.spaceDiv (fun z => W (z, t)) y) dν := by
      have hcont : Continuous (fun y => OneSided.A.spaceDiv (fun z => W (z, t)) y) := by
        unfold OneSided.A.spaceDiv
        have hcd := (hW_cd t htIcc).continuous_fderiv one_ne_zero
        fun_prop
      refine (integrable_const_div_one_add_norm_pow (3 * KW) (n := 8) (by norm_num)).mono'
        hcont.aestronglyMeasurable (ae_of_all _ fun y => ?_)
      rw [Real.norm_eq_abs]
      calc |OneSided.A.spaceDiv (fun z => W (z, t)) y|
          ≤ 3 * ‖fderiv ℝ (fun z => W (z, t)) y‖ := norm_spaceDiv_le _ _
        _ ≤ 3 * (KW / (1 + ‖y‖) ^ 8) := mul_le_mul_of_nonneg_left (hKW y t htIcc).2 (by norm_num)
        _ = 3 * KW / (1 + ‖y‖) ^ 8 := by ring
    have hE't_int : Integrable (fun y => E' (y, t)) dν :=
      (integrable_const_div_one_add_norm_pow KE' (n := 8) (by norm_num)).mono'
        (continuousOn_univ.mp (hE'_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun y _ => ⟨mem_univ _, htIcc⟩))).aestronglyMeasurable
        (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hKE' y t htIcc)
    calc (∫ y, src (y, t) ∂dν)
        = ∫ y, (E' (y, t) - OneSided.A.spaceDiv (fun z => W (z, t)) y) ∂dν :=
          integral_congr_ae (ae_of_all _ fun y => (hpde y t htIcc).symm)
      _ = (∫ y, E' (y, t) ∂dν) - ∫ y, OneSided.A.spaceDiv (fun z => W (z, t)) y ∂dν :=
          integral_sub hE't_int hdiv_int
      _ = ∫ y, E' (y, t) ∂dν := by rw [hdiv0, sub_zero]
  calc (∫ p, src p ∂μ)
      = ∫ t in Ioc ε T, ∫ y, src (y, t) ∂dν := MeasureTheory.integral_prod_symm _ hsrc_int
    _ = ∫ t in Ioc ε T, ∫ y, E' (y, t) ∂dν := setIntegral_congr_fun measurableSet_Ioc hslice_eq
    _ = ∫ p, E' p ∂μ := (MeasureTheory.integral_prod_symm _ hE'_int).symm
    _ = ∫ y, (∫ t in Ioc ε T, E' (y, t)) ∂dν := MeasureTheory.integral_prod _ hE'_int
    _ = ∫ y, (E (y, T) - E (y, ε)) ∂dν := by
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        dsimp only
        rw [← intervalIntegral.integral_of_le hεT]
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t ht => hE_deriv y t (Set.uIcc_of_le hεT ▸ ht))
          ((hE'_cont.comp (continuous_const.prodMk continuous_id).continuousOn
            (s := Icc ε T) (fun t ht => ⟨mem_univ _, ht⟩)).intervalIntegrable_of_Icc hεT)
    _ = (∫ y, E (y, T) ∂dν) - ∫ y, E (y, ε) ∂dν :=
        integral_sub (hE_slice_int T ⟨hεT, le_rfl⟩) (hE_slice_int ε ⟨le_rfl, hεT⟩)

private lemma inv_one_add_norm_pow_le_one (y : R3) : (1 : ℝ) / (1 + ‖y‖) ^ 8 ≤ 1 :=
  div_le_one_of_le₀ (one_le_pow₀ (by linarith [norm_nonneg y])) (by positivity)

/-! ### Uniform `L3` bounds and algebraic defect identities -/

private lemma L3_slab_bounds (h3 : L3Statement) {h : R3 → ℝ} {C A : ℝ}
    (hh : PositiveDensity h C A) {ε T : ℝ} (hε : 0 < ε) (hεT : ε ≤ T) :
    let Λ := A * (1 + T) ^ 8
    (∀ y, ∀ t ∈ Icc ε T,
      |raw.P h y t| ≤ 3 * T ^ 2 * Λ / (1 + ‖y‖) ^ 8 ∧
      ‖raw.V h y t‖ ≤ 3 * T ^ 2 * Λ / (1 + ‖y‖) ^ 8 ∧
      ‖fderiv ℝ (fun z => raw.P h z t) y‖ ≤ 3 * T ^ 2 * Λ / (1 + ‖y‖) ^ 8 ∧
      ‖fderiv ℝ (fun z => raw.V h z t) y‖ ≤ 3 * T ^ 2 * Λ / (1 + ‖y‖) ^ 8 ∧
      |6 * t * sphereMean h y t + 3 * t ^ 2 * deriv (sphereMean h y) t| ≤
        (6 * T + 3 * T ^ 2) * Λ / (1 + ‖y‖) ^ 8 ∧
      ‖∇ (fun z => raw.P h z t) y‖ ≤ 3 * T ^ 2 * Λ / (1 + ‖y‖) ^ 8) := by
  intro Λ y t ht
  have ht0 : 0 < t := hε.trans_le ht.1
  have hT0 : 0 < T := hε.trans_le hεT
  have hΛ : 0 ≤ Λ := mul_nonneg hh.decay_pos.le (by positivity)
  have hdec := (h3 hh).2.2.2.2.2.2.2 y t T ht0 ht.2
  have hPeq : ∀ z, raw.P h z t = 3 * t ^ 2 * sphereMean h z t := fun z =>
    ((h3 hh).2.2.2.2.2.1 z t ht0).2.2.1
  have hVeq : ∀ z, raw.V h z t = (3 * t ^ 2) • sphereMoment h z t := fun z =>
    ((h3 hh).2.2.2.2.2.1 z t ht0).2.2.2.1
  have ht2 : t ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ ht0.le ht.2 2
  have hP0 : |raw.P h y t| ≤ 3 * T ^ 2 * Λ / (1 + ‖y‖) ^ 8 := by
    have hPnn : 0 ≤ raw.P h y t := by
      rw [hPeq]; exact mul_nonneg (by positivity) (integral_nonneg fun ω => (hh.pos _).le)
    rw [abs_of_nonneg hPnn]
    calc raw.P h y t ≤ 3 * t ^ 2 * (Λ / (1 + ‖y‖) ^ 8) := hdec.2.1
      _ ≤ 3 * T ^ 2 * (Λ / (1 + ‖y‖) ^ 8) :=
          mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hΛ (by positivity))
      _ = 3 * T ^ 2 * Λ / (1 + ‖y‖) ^ 8 := by ring
  have hV0 : ‖raw.V h y t‖ ≤ 3 * T ^ 2 * Λ / (1 + ‖y‖) ^ 8 := by
    calc ‖raw.V h y t‖ ≤ 3 * t ^ 2 * (Λ / (1 + ‖y‖) ^ 8) := hdec.2.2.1
      _ ≤ 3 * T ^ 2 * (Λ / (1 + ‖y‖) ^ 8) :=
          mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hΛ (by positivity))
      _ = 3 * T ^ 2 * Λ / (1 + ‖y‖) ^ 8 := by ring
  have hfdP : ‖fderiv ℝ (fun z => raw.P h z t) y‖ ≤ 3 * T ^ 2 * Λ / (1 + ‖y‖) ^ 8 := by
    have hfun : (fun z => raw.P h z t) = (3 * t ^ 2) • fun z => sphereMean h z t :=
      funext fun z => by rw [hPeq, Pi.smul_apply, smul_eq_mul]
    have hdiff : DifferentiableAt ℝ (fun z => sphereMean h z t) y :=
      ((h3 hh).1.comp (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num) y
    rw [hfun, fderiv_const_smul hdiff, norm_smul, Real.norm_of_nonneg (by positivity)]
    have h10 := (hdec.2.2.2 1 0 (by norm_num)).1
    unfold mixedNorm at h10
    simp only [iteratedDeriv_zero, norm_iteratedFDeriv_one] at h10
    calc 3 * t ^ 2 * ‖fderiv ℝ (fun z => sphereMean h z t) y‖
        ≤ 3 * t ^ 2 * (Λ / (1 + ‖y‖) ^ 8) := mul_le_mul_of_nonneg_left h10 (by positivity)
      _ ≤ 3 * T ^ 2 * (Λ / (1 + ‖y‖) ^ 8) :=
          mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hΛ (by positivity))
      _ = 3 * T ^ 2 * Λ / (1 + ‖y‖) ^ 8 := by ring
  have hfdV : ‖fderiv ℝ (fun z => raw.V h z t) y‖ ≤ 3 * T ^ 2 * Λ / (1 + ‖y‖) ^ 8 := by
    have hfun : (fun z => raw.V h z t) = (3 * t ^ 2) • fun z => sphereMoment h z t :=
      funext hVeq
    have hdiff : DifferentiableAt ℝ (fun z => sphereMoment h z t) y :=
      ((h3 hh).2.1.comp (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num) y
    rw [hfun, fderiv_const_smul hdiff, norm_smul, Real.norm_of_nonneg (by positivity)]
    have h10 := (hdec.2.2.2 1 0 (by norm_num)).2
    unfold mixedNorm at h10
    simp only [iteratedDeriv_zero, norm_iteratedFDeriv_one] at h10
    calc 3 * t ^ 2 * ‖fderiv ℝ (fun z => sphereMoment h z t) y‖
        ≤ 3 * t ^ 2 * (Λ / (1 + ‖y‖) ^ 8) := mul_le_mul_of_nonneg_left h10 (by positivity)
      _ ≤ 3 * T ^ 2 * (Λ / (1 + ‖y‖) ^ 8) :=
          mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hΛ (by positivity))
      _ = 3 * T ^ 2 * Λ / (1 + ‖y‖) ^ 8 := by ring
  have hdP : |6 * t * sphereMean h y t + 3 * t ^ 2 * deriv (sphereMean h y) t| ≤
      (6 * T + 3 * T ^ 2) * Λ / (1 + ‖y‖) ^ 8 := by
    have h00 := (hdec.2.2.2 0 0 (by norm_num)).1
    have h01 := (hdec.2.2.2 0 1 (by norm_num)).1
    unfold mixedNorm at h00 h01
    simp only [iteratedDeriv_zero, iteratedDeriv_one, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h00 h01
    calc |6 * t * sphereMean h y t + 3 * t ^ 2 * deriv (sphereMean h y) t|
        ≤ 6 * t * |sphereMean h y t| + 3 * t ^ 2 * |deriv (sphereMean h y) t| := by
          refine (abs_add_le _ _).trans_eq ?_
          simp only [abs_mul, abs_of_pos ht0, abs_of_pos (show (0 : ℝ) < 6 by norm_num),
            abs_of_pos (show (0 : ℝ) < 3 by norm_num), abs_of_nonneg (sq_nonneg t)]
      _ ≤ 6 * T * (Λ / (1 + ‖y‖) ^ 8) + 3 * T ^ 2 * (Λ / (1 + ‖y‖) ^ 8) := by
          have h1 := mul_le_mul (by linarith [ht.2] : 6 * t ≤ 6 * T) h00 (abs_nonneg _) (by positivity)
          have h2 := mul_le_mul (by linarith [ht2] : 3 * t ^ 2 ≤ 3 * T ^ 2) h01 (abs_nonneg _) (by positivity)
          linarith
      _ = (6 * T + 3 * T ^ 2) * Λ / (1 + ‖y‖) ^ 8 := by ring
  have hgradP : ‖∇ (fun z => raw.P h z t) y‖ ≤ 3 * T ^ 2 * Λ / (1 + ‖y‖) ^ 8 := by
    rwa [gradient, LinearIsometryEquiv.norm_map]
  exact ⟨hP0, hV0, hfdP, hfdV, hdP, hgradP⟩

private lemma hasDerivAt_P_explicit (h3 : L3Statement) {h : R3 → ℝ} {C A : ℝ}
    (hh : PositiveDensity h C A) {y : R3} {t : ℝ} (ht : 0 < t) :
    HasDerivAt (raw.P h y) (6 * t * sphereMean h y t + 3 * t ^ 2 * deriv (sphereMean h y) t) t := by
  have hev : raw.P h y =ᶠ[𝓝 t] fun s => 3 * s ^ 2 * sphereMean h y s :=
    Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs => ((h3 hh).2.2.2.2.2.1 y s hs).2.2.1
  have hd_sm : HasDerivAt (sphereMean h y) (deriv (sphereMean h y) t) t :=
    (((h3 hh).1.comp (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num) t).hasDerivAt
  exact ((((hasDerivAt_pow 2 t).const_mul (3 : ℝ)).mul hd_sm).congr_deriv (by ring)).congr_of_eventuallyEq hev

private lemma continuous_deriv_sphereMean (h3 : L3Statement) {h : R3 → ℝ} {C A : ℝ}
    (hh : PositiveDensity h C A) :
    Continuous (fun p : R3 × ℝ => deriv (sphereMean h p.1) p.2) := by
  have h1 : (fun p : R3 × ℝ => deriv (sphereMean h p.1) p.2) =
      fun p => fderiv ℝ (fun q : R3 × ℝ => sphereMean h q.1 q.2) p (0, 1) := by
    funext ⟨y, t⟩
    have hd := ((h3 hh).1.differentiable (by norm_num) (y, t)).hasFDerivAt
    have hc : HasDerivAt (fun s : ℝ => (y, s)) ((0 : R3), (1 : ℝ)) t :=
      (hasDerivAt_const t y).prodMk (hasDerivAt_id t)
    exact (hd.comp_hasDerivAt t hc).deriv
  rw [h1]
  exact ((h3 hh).1.continuous_fderiv (by norm_num)).clm_apply continuous_const

private lemma continuousOn_grad_P (h3 : L3Statement) {h : R3 → ℝ} {C A : ℝ}
    (hh : PositiveDensity h C A) {ε T : ℝ} (hε : 0 < ε) :
    ContinuousOn (fun p : R3 × ℝ => ∇ (fun z => raw.P h z p.2) p.1) (univ ×ˢ Icc ε T) := by
  have hbase : Continuous (fun p : R3 × ℝ =>
      (3 * p.2 ^ 2) • (InnerProductSpace.toDual ℝ R3).symm
        ((fderiv ℝ (fun q : R3 × ℝ => sphereMean h q.1 q.2) p).comp
          (ContinuousLinearMap.inl ℝ R3 ℝ))) := by
    have hf : Continuous (fun p : R3 × ℝ =>
        (fderiv ℝ (fun q : R3 × ℝ => sphereMean h q.1 q.2) p).comp
          (ContinuousLinearMap.inl ℝ R3 ℝ)) :=
      (ContinuousLinearMap.compL ℝ R3 (R3 × ℝ) ℝ).flip (ContinuousLinearMap.inl ℝ R3 ℝ)
        |>.continuous.comp ((h3 hh).1.continuous_fderiv (by norm_num))
    exact (continuous_const.mul (continuous_snd.pow 2)).smul
      ((InnerProductSpace.toDual ℝ R3).symm.continuous.comp hf)
  refine hbase.continuousOn.congr fun p hp => ?_
  have ht0 : 0 < p.2 := hε.trans_le hp.2.1
  have hPeq : (fun z => raw.P h z p.2) = (3 * p.2 ^ 2) • fun z => sphereMean h z p.2 :=
    funext fun z => by rw [((h3 hh).2.2.2.2.2.1 z p.2 ht0).2.2.1, Pi.smul_apply, smul_eq_mul]
  have hd_sm : HasFDerivAt (fun z => sphereMean h z p.2)
      ((fderiv ℝ (fun q : R3 × ℝ => sphereMean h q.1 q.2) p).comp
        (ContinuousLinearMap.inl ℝ R3 ℝ)) p.1 := by
    have h1 := ((h3 hh).1.differentiable (by norm_num) p).hasFDerivAt
    have h2 : HasFDerivAt (fun z : R3 => (z, p.2)) (ContinuousLinearMap.inl ℝ R3 ℝ) p.1 :=
      (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)
    exact h1.comp p.1 h2
  rw [gradient, hPeq, (hd_sm.const_smul (3 * p.2 ^ 2)).fderiv, map_smul]

private lemma contDiff_P_slice (h3 : L3Statement) {h : R3 → ℝ} {C A : ℝ}
    (hh : PositiveDensity h C A) {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ 1 (fun y => raw.P h y t) := by
  have heq : (fun y => raw.P h y t) = fun y => 3 * t ^ 2 * sphereMean h y t :=
    funext fun y => ((h3 hh).2.2.2.2.2.1 y t ht).2.2.1
  rw [heq]
  exact contDiff_const.mul (((h3 hh).1.comp (contDiff_id.prodMk contDiff_const)).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 4))

private lemma contDiff_V_slice (h3 : L3Statement) {h : R3 → ℝ} {C A : ℝ}
    (hh : PositiveDensity h C A) {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ 1 (fun y => raw.V h y t) := by
  have heq : (fun y => raw.V h y t) = fun y => (3 * t ^ 2) • sphereMoment h y t :=
    funext fun y => ((h3 hh).2.2.2.2.2.1 y t ht).2.2.2.1
  rw [heq]
  exact (contDiff_const (c := (3 * t ^ 2 : ℝ))).smul (((h3 hh).2.1.comp (contDiff_id.prodMk contDiff_const)).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 4))

private lemma multiplier_slab_W_bd (h3 : L3Statement) {h : R3 → ℝ} {C A : ℝ}
    (hh : PositiveDensity h C A) {ε T : ℝ} (hε : 0 < ε) (hεT : ε ≤ T)
    {F F' : ℝ → ℝ} (hF_deriv : ∀ s, HasDerivAt F (F' s) s) (hF_mem : ∀ s, F s ∈ Icc (0 : ℝ) 1)
    {K' : ℝ} (hK' : 0 ≤ K') (hF'_nn : ∀ s, 0 ≤ F' s) (hF'_le : ∀ s, F' s ≤ K') :
    let W : R3 × ℝ → R3 := fun p => (F (raw.M h p.1 p.2) / p.2 ^ 3) • raw.V h p.1 p.2
    ∃ K, ∀ y, ∀ t ∈ Icc ε T,
      ‖W (y, t)‖ ≤ K / (1 + ‖y‖) ^ 8 ∧ ‖fderiv ℝ (fun z => W (z, t)) y‖ ≤ K / (1 + ‖y‖) ^ 8 := by
  intro W
  have hL3 := L3_slab_bounds h3 hh hε hεT
  have hT0 : 0 < T := hε.trans_le hεT
  set Λ := A * (1 + T) ^ 8
  have hΛ : 0 ≤ Λ := mul_nonneg hh.decay_pos.le (by positivity)
  set B0 := 3 * T ^ 2 * Λ
  have hB0 : 0 ≤ B0 := by positivity
  have h1div3 : ∀ t ∈ Icc ε T, (t ^ 3)⁻¹ ≤ (ε ^ 3)⁻¹ := fun t ht =>
    inv_anti₀ (pow_pos hε 3) (pow_le_pow_left₀ hε.le ht.1 3)
  refine ⟨(K' * B0 ^ 2 + B0) / ε ^ 3, fun y t ht => ?_⟩
  have ht0 : 0 < t := hε.trans_le ht.1
  have hb := hL3 y t ht
  have hFM := hF_mem (raw.M h y t)
  have hV_le : ‖raw.V h y t‖ ≤ B0 :=
    (hb.2.1.trans_eq (by ring : B0 / (1 + ‖y‖) ^ 8 = B0 * (1 / (1 + ‖y‖) ^ 8))).trans
      ((mul_le_mul_of_nonneg_left (inv_one_add_norm_pow_le_one y) hB0).trans_eq (mul_one _))
  refine ⟨?_, ?_⟩
  · dsimp [W]
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hFM.1 (pow_nonneg ht0.le 3)), div_eq_mul_inv]
    calc F (raw.M h y t) * (t ^ 3)⁻¹ * ‖raw.V h y t‖
        ≤ 1 * (ε ^ 3)⁻¹ * (B0 / (1 + ‖y‖) ^ 8) :=
          mul_le_mul (mul_le_mul hFM.2 (h1div3 t ht) (by positivity) zero_le_one)
            hb.2.1 (norm_nonneg _) (by positivity)
      _ ≤ ((K' * B0 ^ 2 + B0) / ε ^ 3) / (1 + ‖y‖) ^ 8 := by
          have : (1 : ℝ) * (ε ^ 3)⁻¹ * (B0 / (1 + ‖y‖) ^ 8) = (B0 / ε ^ 3) / (1 + ‖y‖) ^ 8 := by ring
          rw [this]
          exact div_le_div_of_nonneg_right
            (div_le_div_of_nonneg_right (by linarith [show 0 ≤ K' * B0 ^ 2 by positivity])
              (by positivity)) (by positivity)
  · have hMt_grad : HasFDerivAt (fun z => raw.M h z t) (innerSL ℝ (raw.V h y t)) y :=
      ((h3 hh).2.2.2.2.2.1 y t ht0).2.1
    have hsc : HasFDerivAt (fun z => F (raw.M h z t) / t ^ 3)
        ((F' (raw.M h y t) / t ^ 3) • innerSL ℝ (raw.V h y t)) y := by
      have hcomp : HasFDerivAt (fun z => F (raw.M h z t))
          (F' (raw.M h y t) • innerSL ℝ (raw.V h y t)) y := by
        refine ((hF_deriv (raw.M h y t)).hasFDerivAt.comp y hMt_grad).congr_fderiv ?_
        ext v; simp; ring
      refine ((hcomp.const_smul (t ^ 3)⁻¹).congr_of_eventuallyEq
        (Eventually.of_forall fun z => by simp [div_eq_inv_mul])).congr_fderiv ?_
      ext v; simp [div_eq_inv_mul]; ring
    have hVt_diff : DifferentiableAt ℝ (fun z => raw.V h z t) y :=
      (contDiff_V_slice h3 hh ht0).differentiable one_ne_zero y
    have hW_fd : HasFDerivAt (fun z => W (z, t))
        ((F (raw.M h y t) / t ^ 3) • fderiv ℝ (fun z => raw.V h z t) y +
          ((F' (raw.M h y t) / t ^ 3) • innerSL ℝ (raw.V h y t)).smulRight (raw.V h y t)) y :=
      hsc.smul hVt_diff.hasFDerivAt
    rw [hW_fd.fderiv, add_comm]
    have hinner_norm : ‖innerSL ℝ (raw.V h y t)‖ ≤ ‖raw.V h y t‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => by
        rw [innerSL_apply_apply]; exact abs_real_inner_le_norm _ _
    calc ‖((F' (raw.M h y t) / t ^ 3) • innerSL ℝ (raw.V h y t)).smulRight (raw.V h y t) +
            (F (raw.M h y t) / t ^ 3) • fderiv ℝ (fun z => raw.V h z t) y‖
        ≤ ‖((F' (raw.M h y t) / t ^ 3) • innerSL ℝ (raw.V h y t)).smulRight (raw.V h y t)‖ +
            ‖(F (raw.M h y t) / t ^ 3) • fderiv ℝ (fun z => raw.V h z t) y‖ := norm_add_le _ _
      _ ≤ (F' (raw.M h y t) * (t ^ 3)⁻¹ * ‖raw.V h y t‖) * ‖raw.V h y t‖ +
            (F (raw.M h y t) * (t ^ 3)⁻¹) * ‖fderiv ℝ (fun z => raw.V h z t) y‖ := by
          rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, norm_smul,
            Real.norm_of_nonneg (div_nonneg (hF'_nn _) (pow_nonneg ht0.le 3)),
            Real.norm_of_nonneg (div_nonneg hFM.1 (pow_nonneg ht0.le 3)),
            div_eq_mul_inv, div_eq_mul_inv]
          exact add_le_add
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinner_norm
              (mul_nonneg (hF'_nn _) (by positivity))) (norm_nonneg _)) le_rfl
      _ ≤ (K' * (ε ^ 3)⁻¹ * B0) * (B0 / (1 + ‖y‖) ^ 8) +
            (1 * (ε ^ 3)⁻¹) * (B0 / (1 + ‖y‖) ^ 8) := by
          refine add_le_add ?_ ?_
          · exact mul_le_mul
              (mul_le_mul (mul_le_mul (hF'_le _) (h1div3 t ht) (by positivity) hK') hV_le
                (norm_nonneg _) (by positivity))
              hb.2.1 (norm_nonneg _) (by positivity)
          · exact mul_le_mul (mul_le_mul hFM.2 (h1div3 t ht) (by positivity) zero_le_one)
              hb.2.2.2.1 (norm_nonneg _) (by positivity)
      _ = ((K' * B0 ^ 2 + B0) / ε ^ 3) / (1 + ‖y‖) ^ 8 := by ring

private lemma slab_cont_fields (h3 : L3Statement) {h : R3 → ℝ} {C A : ℝ}
    (hh : PositiveDensity h C A) {ε T : ℝ} (hε : 0 < ε) :
    ContinuousOn (fun p : R3 × ℝ => raw.M h p.1 p.2) (univ ×ˢ Icc ε T) ∧
    ContinuousOn (fun p : R3 × ℝ => raw.P h p.1 p.2) (univ ×ˢ Icc ε T) ∧
    ContinuousOn (fun p : R3 × ℝ => raw.V h p.1 p.2) (univ ×ˢ Icc ε T) :=
  ⟨((h3 hh).2.2.1.mono fun p (hp : p ∈ univ ×ˢ Icc ε T) => hε.trans_le hp.2.1).continuousOn,
   (((continuous_const.mul (continuous_snd.pow 2)).mul (h3 hh).1.continuous).continuousOn).congr
     fun p (hp : p ∈ univ ×ˢ Icc ε T) => ((h3 hh).2.2.2.2.2.1 p.1 p.2 (hε.trans_le hp.2.1)).2.2.1,
   (((continuous_const.mul (continuous_snd.pow 2)).smul (h3 hh).2.1.continuous).continuousOn).congr
     fun p (hp : p ∈ univ ×ˢ Icc ε T) => ((h3 hh).2.2.2.2.2.1 p.1 p.2 (hε.trans_le hp.2.1)).2.2.2.1⟩

private lemma multiplier_slab_reg (h3 : L3Statement) {h : R3 → ℝ} {C A : ℝ}
    (hh : PositiveDensity h C A) {ε T : ℝ} (hε : 0 < ε) (hεT : ε ≤ T)
    {F F' : ℝ → ℝ} (hF_cd : ContDiff ℝ 1 F) (hF'_cont : Continuous F')
    (hF_mem : ∀ s, F s ∈ Icc (0 : ℝ) 1)
    {K' : ℝ} (hK' : 0 ≤ K') (hF'_nn : ∀ s, 0 ≤ F' s) (hF'_le : ∀ s, F' s ≤ K') :
    let E : R3 × ℝ → ℝ := fun p => F (raw.M h p.1 p.2) * raw.P h p.1 p.2 / p.2 ^ 3
    let E' : R3 × ℝ → ℝ := fun p =>
      F' (raw.M h p.1 p.2) * raw.P h p.1 p.2 ^ 2 / p.2 ^ 3 +
        F (raw.M h p.1 p.2) * (6 * p.2 * sphereMean h p.1 p.2 +
          3 * p.2 ^ 2 * deriv (sphereMean h p.1) p.2) / p.2 ^ 3 -
        3 * F (raw.M h p.1 p.2) * raw.P h p.1 p.2 / p.2 ^ 4
    let src : R3 × ℝ → ℝ := fun p =>
      F' (raw.M h p.1 p.2) * (raw.P h p.1 p.2 ^ 2 - ‖raw.V h p.1 p.2‖ ^ 2) / p.2 ^ 3 -
        F (raw.M h p.1 p.2) * raw.P h p.1 p.2 / p.2 ^ 4
    ContinuousOn E (univ ×ˢ Icc ε T) ∧
    (∃ K, ∀ y, ∀ t ∈ Icc ε T, |E (y, t)| ≤ K / (1 + ‖y‖) ^ 8) ∧
    ContinuousOn E' (univ ×ˢ Icc ε T) ∧
    (∃ K, ∀ y, ∀ t ∈ Icc ε T, |E' (y, t)| ≤ K / (1 + ‖y‖) ^ 8) ∧
    ContinuousOn src (univ ×ˢ Icc ε T) ∧
    (∃ K, ∀ y, ∀ t ∈ Icc ε T, |src (y, t)| ≤ K / (1 + ‖y‖) ^ 8) := by
  intro E E' src
  have hL3 := L3_slab_bounds h3 hh hε hεT
  have hT0 : 0 < T := hε.trans_le hεT
  set Λ := A * (1 + T) ^ 8
  have hΛ : 0 ≤ Λ := mul_nonneg hh.decay_pos.le (by positivity)
  set B0 := 3 * T ^ 2 * Λ
  have hB0 : 0 ≤ B0 := by positivity
  obtain ⟨hM_cont, hP_cont, hV_cont⟩ := slab_cont_fields h3 hh (T := T) hε
  have h1div3 : ∀ t ∈ Icc ε T, (t ^ 3)⁻¹ ≤ (ε ^ 3)⁻¹ := fun t ht =>
    inv_anti₀ (pow_pos hε 3) (pow_le_pow_left₀ hε.le ht.1 3)
  have h1div4 : ∀ t ∈ Icc ε T, (t ^ 4)⁻¹ ≤ (ε ^ 4)⁻¹ := fun t ht =>
    inv_anti₀ (pow_pos hε 4) (pow_le_pow_left₀ hε.le ht.1 4)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((hF_cd.continuous.comp_continuousOn hM_cont).mul hP_cont).div
      (continuous_snd.pow 3).continuousOn fun p hp => pow_ne_zero 3 (hε.trans_le hp.2.1).ne'
  · exact ⟨B0 / ε ^ 3, fun y t ht => by
      have hb := hL3 y t ht; have hFM := hF_mem (raw.M h y t); have ht0 := hε.trans_le ht.1
      dsimp [E]
      rw [abs_div, abs_mul, abs_of_nonneg hFM.1, abs_of_nonneg (pow_nonneg ht0.le 3), div_eq_mul_inv]
      calc F (raw.M h y t) * |raw.P h y t| * (t ^ 3)⁻¹
          ≤ 1 * (B0 / (1 + ‖y‖) ^ 8) * (ε ^ 3)⁻¹ :=
            mul_le_mul (mul_le_mul hFM.2 hb.1 (abs_nonneg _) zero_le_one) (h1div3 t ht)
              (by positivity) (by positivity)
        _ = (B0 / ε ^ 3) / (1 + ‖y‖) ^ 8 := by ring⟩
  · exact (((hF'_cont.comp_continuousOn hM_cont).mul (hP_cont.pow 2)).div
      (continuous_snd.pow 3).continuousOn fun p hp => pow_ne_zero 3 (hε.trans_le hp.2.1).ne').add
      (((hF_cd.continuous.comp_continuousOn hM_cont).mul
        (((continuous_const.mul continuous_snd).mul (h3 hh).1.continuous).add
          ((continuous_const.mul (continuous_snd.pow 2)).mul (continuous_deriv_sphereMean h3 hh))).continuousOn).div
        (continuous_snd.pow 3).continuousOn fun p hp => pow_ne_zero 3 (hε.trans_le hp.2.1).ne') |>.sub
      (((continuousOn_const.mul (hF_cd.continuous.comp_continuousOn hM_cont)).mul hP_cont).div
        (continuous_snd.pow 4).continuousOn fun p hp => pow_ne_zero 4 (hε.trans_le hp.2.1).ne')
  · exact ⟨K' * B0 ^ 2 / ε ^ 3 + (6 * T + 3 * T ^ 2) * Λ / ε ^ 3 + 3 * B0 / ε ^ 4, fun y t ht => by
      have hb := hL3 y t ht; have hFM := hF_mem (raw.M h y t); have ht0 := hε.trans_le ht.1
      have hP_le : |raw.P h y t| ≤ B0 :=
        (hb.1.trans_eq (by ring : B0 / (1 + ‖y‖) ^ 8 = B0 * (1 / (1 + ‖y‖) ^ 8))).trans
          ((mul_le_mul_of_nonneg_left (inv_one_add_norm_pow_le_one y) hB0).trans_eq (mul_one _))
      dsimp only [E']
      have h1 : |F' (raw.M h y t) * raw.P h y t ^ 2 / t ^ 3| ≤
          (K' * B0 ^ 2 / ε ^ 3) / (1 + ‖y‖) ^ 8 := by
        rw [abs_div, abs_mul, abs_of_nonneg (hF'_nn _), abs_pow, sq,
          abs_of_nonneg (pow_nonneg ht0.le 3), div_eq_mul_inv]
        calc F' (raw.M h y t) * (|raw.P h y t| * |raw.P h y t|) * (t ^ 3)⁻¹
            ≤ K' * (B0 * (B0 / (1 + ‖y‖) ^ 8)) * (ε ^ 3)⁻¹ :=
              mul_le_mul (mul_le_mul (hF'_le _) (mul_le_mul hP_le hb.1 (abs_nonneg _) hB0)
                (by positivity) hK') (h1div3 t ht) (by positivity) (by positivity)
          _ = (K' * B0 ^ 2 / ε ^ 3) / (1 + ‖y‖) ^ 8 := by ring
      have h2 : |F (raw.M h y t) * (6 * t * sphereMean h y t + 3 * t ^ 2 * deriv (sphereMean h y) t) / t ^ 3| ≤
          ((6 * T + 3 * T ^ 2) * Λ / ε ^ 3) / (1 + ‖y‖) ^ 8 := by
        rw [abs_div, abs_mul, abs_of_nonneg hFM.1, abs_of_nonneg (pow_nonneg ht0.le 3), div_eq_mul_inv]
        calc F (raw.M h y t) * |6 * t * sphereMean h y t + 3 * t ^ 2 * deriv (sphereMean h y) t| * (t ^ 3)⁻¹
            ≤ 1 * ((6 * T + 3 * T ^ 2) * Λ / (1 + ‖y‖) ^ 8) * (ε ^ 3)⁻¹ :=
              mul_le_mul (mul_le_mul hFM.2 hb.2.2.2.2.1 (abs_nonneg _) zero_le_one)
                (h1div3 t ht) (by positivity) (by positivity)
          _ = ((6 * T + 3 * T ^ 2) * Λ / ε ^ 3) / (1 + ‖y‖) ^ 8 := by ring
      have h3b : |3 * F (raw.M h y t) * raw.P h y t / t ^ 4| ≤ (3 * B0 / ε ^ 4) / (1 + ‖y‖) ^ 8 := by
        rw [abs_div, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
          abs_of_nonneg hFM.1, abs_of_nonneg (pow_nonneg ht0.le 4), div_eq_mul_inv]
        calc 3 * F (raw.M h y t) * |raw.P h y t| * (t ^ 4)⁻¹
            ≤ 3 * 1 * (B0 / (1 + ‖y‖) ^ 8) * (ε ^ 4)⁻¹ :=
              mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hFM.2 (by norm_num))
                hb.1 (abs_nonneg _) (by positivity)) (h1div4 t ht) (by positivity) (by positivity)
          _ = (3 * B0 / ε ^ 4) / (1 + ‖y‖) ^ 8 := by ring
      have htri : |F' (raw.M h y t) * raw.P h y t ^ 2 / t ^ 3 +
          F (raw.M h y t) * (6 * t * sphereMean h y t + 3 * t ^ 2 * deriv (sphereMean h y) t) / t ^ 3 -
          3 * F (raw.M h y t) * raw.P h y t / t ^ 4| ≤
          |F' (raw.M h y t) * raw.P h y t ^ 2 / t ^ 3| +
          |F (raw.M h y t) * (6 * t * sphereMean h y t + 3 * t ^ 2 * deriv (sphereMean h y) t) / t ^ 3| +
          |3 * F (raw.M h y t) * raw.P h y t / t ^ 4| :=
        (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      have hsum : (K' * B0 ^ 2 / ε ^ 3 + (6 * T + 3 * T ^ 2) * Λ / ε ^ 3 + 3 * B0 / ε ^ 4) /
          (1 + ‖y‖) ^ 8 = (K' * B0 ^ 2 / ε ^ 3) / (1 + ‖y‖) ^ 8 +
          ((6 * T + 3 * T ^ 2) * Λ / ε ^ 3) / (1 + ‖y‖) ^ 8 + (3 * B0 / ε ^ 4) / (1 + ‖y‖) ^ 8 := by ring
      linarith⟩
  · exact (((hF'_cont.comp_continuousOn hM_cont).mul ((hP_cont.pow 2).sub (hV_cont.norm.pow 2))).div
      (continuous_snd.pow 3).continuousOn fun p hp => pow_ne_zero 3 (hε.trans_le hp.2.1).ne').sub
      (((hF_cd.continuous.comp_continuousOn hM_cont).mul hP_cont).div
        (continuous_snd.pow 4).continuousOn fun p hp => pow_ne_zero 4 (hε.trans_le hp.2.1).ne')
  · exact ⟨K' * B0 ^ 2 / ε ^ 3 + B0 / ε ^ 4, fun y t ht => by
      have hb := hL3 y t ht; have hFM := hF_mem (raw.M h y t); have ht0 := hε.trans_le ht.1
      have hP_le : |raw.P h y t| ≤ B0 :=
        (hb.1.trans_eq (by ring : B0 / (1 + ‖y‖) ^ 8 = B0 * (1 / (1 + ‖y‖) ^ 8))).trans
          ((mul_le_mul_of_nonneg_left (inv_one_add_norm_pow_le_one y) hB0).trans_eq (mul_one _))
      have hlt : ‖raw.V h y t‖ < raw.P h y t := ((h3 hh).2.2.2.2.2.1 y t ht0).2.2.2.2.1
      have hdiff_nn : 0 ≤ raw.P h y t ^ 2 - ‖raw.V h y t‖ ^ 2 := by
        nlinarith [norm_nonneg (raw.V h y t)]
      dsimp only [src]
      have h1 : |F' (raw.M h y t) * (raw.P h y t ^ 2 - ‖raw.V h y t‖ ^ 2) / t ^ 3| ≤
          (K' * B0 ^ 2 / ε ^ 3) / (1 + ‖y‖) ^ 8 := by
        rw [abs_of_nonneg (div_nonneg (mul_nonneg (hF'_nn _) hdiff_nn) (pow_nonneg ht0.le 3)), div_eq_mul_inv]
        have hle : raw.P h y t ^ 2 - ‖raw.V h y t‖ ^ 2 ≤ |raw.P h y t| * |raw.P h y t| :=
          (sub_le_self _ (sq_nonneg _)).trans_eq (by rw [sq, abs_mul_abs_self])
        calc F' (raw.M h y t) * (raw.P h y t ^ 2 - ‖raw.V h y t‖ ^ 2) * (t ^ 3)⁻¹
            ≤ K' * (B0 * (B0 / (1 + ‖y‖) ^ 8)) * (ε ^ 3)⁻¹ :=
              mul_le_mul (mul_le_mul (hF'_le _) (hle.trans (mul_le_mul hP_le hb.1 (abs_nonneg _) hB0))
                hdiff_nn hK') (h1div3 t ht) (by positivity) (by positivity)
          _ = (K' * B0 ^ 2 / ε ^ 3) / (1 + ‖y‖) ^ 8 := by ring
      have h2 : |F (raw.M h y t) * raw.P h y t / t ^ 4| ≤ (B0 / ε ^ 4) / (1 + ‖y‖) ^ 8 := by
        rw [abs_div, abs_mul, abs_of_nonneg hFM.1, abs_of_nonneg (pow_nonneg ht0.le 4), div_eq_mul_inv]
        calc F (raw.M h y t) * |raw.P h y t| * (t ^ 4)⁻¹
            ≤ 1 * (B0 / (1 + ‖y‖) ^ 8) * (ε ^ 4)⁻¹ :=
              mul_le_mul (mul_le_mul hFM.2 hb.1 (abs_nonneg _) zero_le_one) (h1div4 t ht)
                (by positivity) (by positivity)
          _ = (B0 / ε ^ 4) / (1 + ‖y‖) ^ 8 := by ring
      exact (abs_sub _ _).trans (by
        linarith [show (K' * B0 ^ 2 / ε ^ 3 + B0 / ε ^ 4) / (1 + ‖y‖) ^ 8 =
          (K' * B0 ^ 2 / ε ^ 3) / (1 + ‖y‖) ^ 8 + (B0 / ε ^ 4) / (1 + ‖y‖) ^ 8 by ring])⟩

private lemma multiplier_slab_balance (h3 : L3Statement) {h : R3 → ℝ} {C A : ℝ}
    (hh : PositiveDensity h C A) {ε T : ℝ} (hε : 0 < ε) (hεT : ε ≤ T)
    {F F' : ℝ → ℝ} (hF_cd : ContDiff ℝ 1 F) (hF'_cont : Continuous F')
    (hF_deriv : ∀ s, HasDerivAt F (F' s) s) (hF_mem : ∀ s, F s ∈ Icc (0 : ℝ) 1)
    {K' : ℝ} (hK' : 0 ≤ K') (hF'_nn : ∀ s, 0 ≤ F' s) (hF'_le : ∀ s, F' s ≤ K')
    (hF_bot : ∀ y, F (raw.M h y ε) = 0) :
    (∫ p, (F' (raw.M h p.1 p.2) * (raw.P h p.1 p.2 ^ 2 - ‖raw.V h p.1 p.2‖ ^ 2) / p.2 ^ 3 -
        F (raw.M h p.1 p.2) * raw.P h p.1 p.2 / p.2 ^ 4) ∂(Measure.prod dν (volume.restrict (Ioc ε T)))) =
      ∫ y, F (raw.M h y T) * raw.P h y T / T ^ 3 ∂dν := by
  let W : R3 × ℝ → R3 := fun p => (F (raw.M h p.1 p.2) / p.2 ^ 3) • raw.V h p.1 p.2
  let E : R3 × ℝ → ℝ := fun p => F (raw.M h p.1 p.2) * raw.P h p.1 p.2 / p.2 ^ 3
  let E' : R3 × ℝ → ℝ := fun p =>
    F' (raw.M h p.1 p.2) * raw.P h p.1 p.2 ^ 2 / p.2 ^ 3 +
      F (raw.M h p.1 p.2) * (6 * p.2 * sphereMean h p.1 p.2 +
        3 * p.2 ^ 2 * deriv (sphereMean h p.1) p.2) / p.2 ^ 3 -
      3 * F (raw.M h p.1 p.2) * raw.P h p.1 p.2 / p.2 ^ 4
  have hW_cd : ∀ t ∈ Icc ε T, ContDiff ℝ 1 (fun y => W (y, t)) := by
    intro t ht
    have ht0 : 0 < t := hε.trans_le ht.1
    have hMt : ContDiff ℝ 1 (fun y => raw.M h y t) :=
      ((h3 hh).2.2.1.comp_contDiff (contDiff_id.prodMk contDiff_const) (fun _ => ht0)).of_le (by norm_num)
    exact ((hF_cd.comp hMt).div_const (t ^ 3)).smul (contDiff_V_slice h3 hh ht0)
  have hW_bd := multiplier_slab_W_bd h3 hh hε hεT hF_deriv hF_mem hK' hF'_nn hF'_le
  have hE_deriv : ∀ y, ∀ t ∈ Icc ε T, HasDerivAt (fun s => E (y, s)) (E' (y, t)) t := by
    intro y t ht
    have ht0 : 0 < t := hε.trans_le ht.1
    have hMd : HasDerivAt (raw.M h y) (raw.P h y t) t := ((h3 hh).2.2.2.2.2.1 y t ht0).1
    have hnum := ((hF_deriv _).comp t hMd).mul (hasDerivAt_P_explicit h3 hh (y := y) ht0)
    have hden : HasDerivAt (fun s : ℝ => s ^ 3) (3 * t ^ 2) t := by simpa using hasDerivAt_pow 3 t
    exact (hnum.div hden (pow_ne_zero 3 ht0.ne')).congr_deriv (by
      dsimp [E']; field_simp [ht0.ne'])
  have hpde : ∀ y, ∀ t ∈ Icc ε T,
      E' (y, t) - OneSided.A.spaceDiv (fun z => W (z, t)) y =
        F' (raw.M h y t) * (raw.P h y t ^ 2 - ‖raw.V h y t‖ ^ 2) / t ^ 3 -
          F (raw.M h y t) * raw.P h y t / t ^ 4 := by
    intro y t ht
    have ht0 : 0 < t := hε.trans_le ht.1
    have h3t := (h3 hh).2.2.2.2.2.1 y t ht0
    have hPdiv : 6 * t * sphereMean h y t + 3 * t ^ 2 * deriv (sphereMean h y) t =
        OneSided.A.spaceDiv (fun z => raw.V h z t) y + 2 * raw.P h y t / t :=
      (hasDerivAt_P_explicit h3 hh ht0).unique h3t.2.2.2.2.2.2.2
    have hsc : HasFDerivAt (fun z => F (raw.M h z t) / t ^ 3)
        ((F' (raw.M h y t) / t ^ 3) • innerSL ℝ (raw.V h y t)) y := by
      have hcomp : HasFDerivAt (fun z => F (raw.M h z t))
          (F' (raw.M h y t) • innerSL ℝ (raw.V h y t)) y := by
        refine ((hF_deriv (raw.M h y t)).hasFDerivAt.comp y h3t.2.1).congr_fderiv ?_
        ext v; simp; ring
      refine ((hcomp.const_smul (t ^ 3)⁻¹).congr_of_eventuallyEq
        (Eventually.of_forall fun z => by simp [div_eq_inv_mul])).congr_fderiv ?_
      ext v; simp [div_eq_inv_mul]; ring
    have hVt_diff : DifferentiableAt ℝ (fun z => raw.V h z t) y :=
      (contDiff_V_slice h3 hh ht0).differentiable one_ne_zero y
    have hdivW : OneSided.A.spaceDiv (fun z => W (z, t)) y =
        F' (raw.M h y t) * ‖raw.V h y t‖ ^ 2 / t ^ 3 +
          F (raw.M h y t) / t ^ 3 * OneSided.A.spaceDiv (fun z => raw.V h z t) y := by
      dsimp [W]; rw [OneSided.A.spaceDiv_smul hsc hVt_diff]
      simp; ring
    dsimp [E']; rw [hPdiv, hdivW]; field_simp [ht0.ne']; ring
  obtain ⟨hE_cont, hE_bd, hE'_cont, hE'_bd, hsrc_cont, hsrc_bd⟩ :=
    multiplier_slab_reg h3 hh hε hεT hF_cd hF'_cont hF_mem hK' hF'_nn hF'_le
  have hflat := flatSlab_identity hεT hW_cd hW_bd hE_cont hE_bd hE_deriv hE'_cont hE'_bd hsrc_cont hsrc_bd hpde
  have hbot : (∫ y, E (y, ε) ∂dν) = 0 :=
    integral_eq_zero_of_ae (ae_of_all _ fun y => by dsimp [E]; rw [hF_bot y]; simp)
  simpa [E, hbot] using hflat

private lemma wave_slab_W_bd (h3 : L3Statement) {h : R3 → ℝ} {C A : ℝ}
    (hh : PositiveDensity h C A) {ε T : ℝ} (hε : 0 < ε) (hεT : ε < T)
    {Ψ Φ : ℝ → ℝ} (hΨ_deriv : ∀ s, HasDerivAt Ψ (-Φ s) s) (hΨ_mem : ∀ s, Ψ s ∈ Icc (0 : ℝ) 1)
    {K' : ℝ} (hK' : 0 ≤ K') (hΦ_nn : ∀ s, 0 ≤ Φ s) (hΦ_le : ∀ s, Φ s ≤ K') :
    let W : R3 × ℝ → R3 := fun p => (Ψ (raw.M h p.1 p.2) * raw.P h p.1 p.2 / p.2 ^ 2) • raw.V h p.1 p.2
    ∃ K, ∀ y, ∀ t ∈ Icc ε T,
      ‖W (y, t)‖ ≤ K / (1 + ‖y‖) ^ 8 ∧ ‖fderiv ℝ (fun z => W (z, t)) y‖ ≤ K / (1 + ‖y‖) ^ 8 := by
  intro W
  have hL3 := L3_slab_bounds h3 hh hε hεT.le
  have hT0 : 0 < T := hε.trans hεT
  set Λ := A * (1 + T) ^ 8
  have hΛ : 0 ≤ Λ := mul_nonneg hh.decay_pos.le (by positivity)
  set B0 := 3 * T ^ 2 * Λ
  have hB0 : 0 ≤ B0 := by positivity
  have h1div2 : ∀ t ∈ Icc ε T, (t ^ 2)⁻¹ ≤ (ε ^ 2)⁻¹ := fun t ht =>
    inv_anti₀ (pow_pos hε 2) (pow_le_pow_left₀ hε.le ht.1 2)
  refine ⟨(K' * B0 ^ 3 + 2 * B0 ^ 2) / ε ^ 2, fun y t ht => ?_⟩
  have ht0 : 0 < t := hε.trans_le ht.1
  have hb := hL3 y t ht
  have hΨM := hΨ_mem (raw.M h y t)
  have hP_le : |raw.P h y t| ≤ B0 :=
    (hb.1.trans_eq (by ring : B0 / (1 + ‖y‖) ^ 8 = B0 * (1 / (1 + ‖y‖) ^ 8))).trans
      ((mul_le_mul_of_nonneg_left (inv_one_add_norm_pow_le_one y) hB0).trans_eq (mul_one _))
  have hV_le : ‖raw.V h y t‖ ≤ B0 :=
    (hb.2.1.trans_eq (by ring : B0 / (1 + ‖y‖) ^ 8 = B0 * (1 / (1 + ‖y‖) ^ 8))).trans
      ((mul_le_mul_of_nonneg_left (inv_one_add_norm_pow_le_one y) hB0).trans_eq (mul_one _))
  refine ⟨?_, ?_⟩
  · dsimp [W]
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg hΨM.1,
      abs_of_nonneg (pow_nonneg ht0.le 2), div_eq_mul_inv]
    calc Ψ (raw.M h y t) * |raw.P h y t| * (t ^ 2)⁻¹ * ‖raw.V h y t‖
        ≤ 1 * B0 * (ε ^ 2)⁻¹ * (B0 / (1 + ‖y‖) ^ 8) :=
          mul_le_mul (mul_le_mul (mul_le_mul hΨM.2 hP_le (abs_nonneg _) zero_le_one)
            (h1div2 t ht) (by positivity) (by positivity)) hb.2.1 (norm_nonneg _) (by positivity)
      _ ≤ ((K' * B0 ^ 3 + 2 * B0 ^ 2) / ε ^ 2) / (1 + ‖y‖) ^ 8 := by
          have h1 : 1 * B0 * (ε ^ 2)⁻¹ * (B0 / (1 + ‖y‖) ^ 8) = (B0 ^ 2 / ε ^ 2) / (1 + ‖y‖) ^ 8 := by ring
          rw [h1]
          exact div_le_div_of_nonneg_right
            (div_le_div_of_nonneg_right (by linarith [show 0 ≤ K' * B0 ^ 3 by positivity, sq_nonneg B0])
              (by positivity)) (by positivity)
  · have h3t := (h3 hh).2.2.2.2.2.1 y t ht0
    have hPt_diff : DifferentiableAt ℝ (fun z => raw.P h z t) y :=
      (contDiff_P_slice h3 hh ht0).differentiable one_ne_zero y
    have hVt_diff : DifferentiableAt ℝ (fun z => raw.V h z t) y :=
      (contDiff_V_slice h3 hh ht0).differentiable one_ne_zero y
    have hΨM_d : HasFDerivAt (fun z => Ψ (raw.M h z t))
        ((-Φ (raw.M h y t)) • innerSL ℝ (raw.V h y t)) y := by
      refine ((hΨ_deriv (raw.M h y t)).hasFDerivAt.comp y h3t.2.1).congr_fderiv ?_
      ext v; simp; ring
    have hsc : HasFDerivAt (fun z => Ψ (raw.M h z t) * raw.P h z t / t ^ 2)
        ((t ^ 2)⁻¹ • (Ψ (raw.M h y t) • fderiv ℝ (fun z => raw.P h z t) y +
          raw.P h y t • (-Φ (raw.M h y t)) • innerSL ℝ (raw.V h y t))) y :=
      ((hΨM_d.mul hPt_diff.hasFDerivAt).const_smul (t ^ 2)⁻¹).congr_of_eventuallyEq
        (Eventually.of_forall fun z => by simp [div_eq_inv_mul])
    have hW_fd : HasFDerivAt (fun z => W (z, t))
        ((Ψ (raw.M h y t) * raw.P h y t / t ^ 2) • fderiv ℝ (fun z => raw.V h z t) y +
          ((t ^ 2)⁻¹ • (Ψ (raw.M h y t) • fderiv ℝ (fun z => raw.P h z t) y +
            raw.P h y t • (-Φ (raw.M h y t)) • innerSL ℝ (raw.V h y t))).smulRight (raw.V h y t)) y :=
      hsc.smul hVt_diff.hasFDerivAt
    rw [hW_fd.fderiv, add_comm]
    have hsc_bd : ‖((t ^ 2)⁻¹ • (Ψ (raw.M h y t) • fderiv ℝ (fun z => raw.P h z t) y +
        raw.P h y t • (-Φ (raw.M h y t)) • innerSL ℝ (raw.V h y t)))‖ ≤
        (B0 / ε ^ 2 + K' * B0 ^ 2 / ε ^ 2) := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      calc (t ^ 2)⁻¹ * ‖Ψ (raw.M h y t) • fderiv ℝ (fun z => raw.P h z t) y +
              raw.P h y t • (-Φ (raw.M h y t)) • innerSL ℝ (raw.V h y t)‖
          ≤ (ε ^ 2)⁻¹ * (‖Ψ (raw.M h y t) • fderiv ℝ (fun z => raw.P h z t) y‖ +
              ‖raw.P h y t • (-Φ (raw.M h y t)) • innerSL ℝ (raw.V h y t)‖) :=
            mul_le_mul (h1div2 t ht) (norm_add_le _ _) (norm_nonneg _) (by positivity)
        _ ≤ (ε ^ 2)⁻¹ * (1 * B0 + B0 * (K' * B0)) := by
            have hfdP_le : ‖fderiv ℝ (fun z => raw.P h z t) y‖ ≤ B0 :=
              (hb.2.2.1.trans_eq (by ring : B0 / (1 + ‖y‖) ^ 8 = B0 * (1 / (1 + ‖y‖) ^ 8))).trans
                ((mul_le_mul_of_nonneg_left (inv_one_add_norm_pow_le_one y) hB0).trans_eq (mul_one _))
            gcongr
            · rw [norm_smul, Real.norm_of_nonneg hΨM.1]
              exact mul_le_mul hΨM.2 hfdP_le (norm_nonneg _) zero_le_one
            · have hinner_norm : ‖innerSL ℝ (raw.V h y t)‖ ≤ ‖raw.V h y t‖ :=
                ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => by
                  rw [innerSL_apply_apply]; exact abs_real_inner_le_norm _ _
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg,
                abs_of_nonneg (hΦ_nn _)]
              exact mul_le_mul hP_le (mul_le_mul (hΦ_le _) (hinner_norm.trans hV_le) (norm_nonneg _) hK')
                (mul_nonneg (hΦ_nn _) (norm_nonneg _)) hB0
        _ = B0 / ε ^ 2 + K' * B0 ^ 2 / ε ^ 2 := by ring
    calc ‖(((t ^ 2)⁻¹ • (Ψ (raw.M h y t) • fderiv ℝ (fun z => raw.P h z t) y +
              raw.P h y t • (-Φ (raw.M h y t)) • innerSL ℝ (raw.V h y t))).smulRight (raw.V h y t)) +
            (Ψ (raw.M h y t) * raw.P h y t / t ^ 2) • fderiv ℝ (fun z => raw.V h z t) y‖
        ≤ ‖((t ^ 2)⁻¹ • (Ψ (raw.M h y t) • fderiv ℝ (fun z => raw.P h z t) y +
              raw.P h y t • (-Φ (raw.M h y t)) • innerSL ℝ (raw.V h y t)))‖ * ‖raw.V h y t‖ +
            |Ψ (raw.M h y t) * raw.P h y t / t ^ 2| * ‖fderiv ℝ (fun z => raw.V h z t) y‖ := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [ContinuousLinearMap.norm_smulRight_apply]
          · rw [norm_smul, Real.norm_eq_abs]
      _ ≤ (B0 / ε ^ 2 + K' * B0 ^ 2 / ε ^ 2) * (B0 / (1 + ‖y‖) ^ 8) +
            (B0 / ε ^ 2) * (B0 / (1 + ‖y‖) ^ 8) := by
          gcongr
          · exact hb.2.1
          · rw [abs_div, abs_mul, abs_of_nonneg hΨM.1, abs_of_nonneg (pow_nonneg ht0.le 2), div_eq_mul_inv]
            calc Ψ (raw.M h y t) * |raw.P h y t| * (t ^ 2)⁻¹
                ≤ 1 * B0 * (ε ^ 2)⁻¹ :=
                  mul_le_mul (mul_le_mul hΨM.2 hP_le (abs_nonneg _) zero_le_one) (h1div2 t ht)
                    (by positivity) (by positivity)
              _ = B0 / ε ^ 2 := by ring
          · exact hb.2.2.2.1
      _ = ((K' * B0 ^ 3 + 2 * B0 ^ 2) / ε ^ 2) / (1 + ‖y‖) ^ 8 := by ring

private lemma wave_slab_cont (h3 : L3Statement) {h : R3 → ℝ} {C A : ℝ}
    (hh : PositiveDensity h C A) {ε T : ℝ} (hε : 0 < ε)
    {Ψ Φ : ℝ → ℝ} (hΨ_cd : ContDiff ℝ 1 Ψ) (hΦ_cont : Continuous Φ) :
    let dP : R3 × ℝ → ℝ := fun p =>
      6 * p.2 * sphereMean h p.1 p.2 + 3 * p.2 ^ 2 * deriv (sphereMean h p.1) p.2
    let E : R3 × ℝ → ℝ := fun p =>
      Ψ (raw.M h p.1 p.2) * (raw.P h p.1 p.2 ^ 2 + ‖raw.V h p.1 p.2‖ ^ 2) / (2 * p.2 ^ 2)
    let E' : R3 × ℝ → ℝ := fun p =>
      (-Φ (raw.M h p.1 p.2) * raw.P h p.1 p.2) * (raw.P h p.1 p.2 ^ 2 + ‖raw.V h p.1 p.2‖ ^ 2) / (2 * p.2 ^ 2) +
        Ψ (raw.M h p.1 p.2) * (raw.P h p.1 p.2 * dP p +
          inner ℝ (raw.V h p.1 p.2) (∇ (fun z => raw.P h z p.2) p.1)) / p.2 ^ 2 -
        Ψ (raw.M h p.1 p.2) * (raw.P h p.1 p.2 ^ 2 + ‖raw.V h p.1 p.2‖ ^ 2) / p.2 ^ 3
    let srcL : R3 × ℝ → ℝ := fun p =>
      Φ (raw.M h p.1 p.2) * raw.P h p.1 p.2 * (raw.P h p.1 p.2 ^ 2 - ‖raw.V h p.1 p.2‖ ^ 2) / (2 * p.2 ^ 2)
    let srcR : R3 × ℝ → ℝ := fun p =>
      Ψ (raw.M h p.1 p.2) * (raw.P h p.1 p.2 ^ 2 - ‖raw.V h p.1 p.2‖ ^ 2) / p.2 ^ 3
    ContinuousOn E (univ ×ˢ Icc ε T) ∧
    ContinuousOn E' (univ ×ˢ Icc ε T) ∧
    ContinuousOn (fun p => srcR p - srcL p) (univ ×ˢ Icc ε T) := by
  intro dP E E' srcL srcR
  obtain ⟨hM_cont, hP_cont, hV_cont⟩ := slab_cont_fields h3 hh (T := T) hε
  refine ⟨?_, ?_, ?_⟩
  · exact ((hΨ_cd.continuous.comp_continuousOn hM_cont).mul ((hP_cont.pow 2).add (hV_cont.norm.pow 2))).div
      (continuous_const.mul (continuous_snd.pow 2)).continuousOn fun p hp =>
        mul_ne_zero two_ne_zero (pow_ne_zero 2 (hε.trans_le hp.2.1).ne')
  · exact ((((hΦ_cont.neg.comp_continuousOn hM_cont).mul hP_cont).mul ((hP_cont.pow 2).add (hV_cont.norm.pow 2))).div
        (continuous_const.mul (continuous_snd.pow 2)).continuousOn fun p hp =>
          mul_ne_zero two_ne_zero (pow_ne_zero 2 (hε.trans_le hp.2.1).ne')).add
      (((hΨ_cd.continuous.comp_continuousOn hM_cont).mul
        ((hP_cont.mul (((continuous_const.mul continuous_snd).mul (h3 hh).1.continuous).add
          ((continuous_const.mul (continuous_snd.pow 2)).mul (continuous_deriv_sphereMean h3 hh))).continuousOn).add
          (hV_cont.inner (continuousOn_grad_P h3 hh hε)))).div
        (continuous_snd.pow 2).continuousOn fun p hp => pow_ne_zero 2 (hε.trans_le hp.2.1).ne') |>.sub
      (((hΨ_cd.continuous.comp_continuousOn hM_cont).mul ((hP_cont.pow 2).add (hV_cont.norm.pow 2))).div
        (continuous_snd.pow 3).continuousOn fun p hp => pow_ne_zero 3 (hε.trans_le hp.2.1).ne')
  · exact (((hΨ_cd.continuous.comp_continuousOn hM_cont).mul ((hP_cont.pow 2).sub (hV_cont.norm.pow 2))).div
        (continuous_snd.pow 3).continuousOn fun p hp => pow_ne_zero 3 (hε.trans_le hp.2.1).ne').sub
      ((((hΦ_cont.comp_continuousOn hM_cont).mul hP_cont).mul ((hP_cont.pow 2).sub (hV_cont.norm.pow 2))).div
        (continuous_const.mul (continuous_snd.pow 2)).continuousOn fun p hp =>
          mul_ne_zero two_ne_zero (pow_ne_zero 2 (hε.trans_le hp.2.1).ne'))

private lemma wave_slab_decay (h3 : L3Statement) {h : R3 → ℝ} {C A : ℝ}
    (hh : PositiveDensity h C A) {ε T : ℝ} (hε : 0 < ε) (hεT : ε < T)
    {Ψ Φ : ℝ → ℝ} (hΨ_mem : ∀ s, Ψ s ∈ Icc (0 : ℝ) 1)
    {K' : ℝ} (hK' : 0 ≤ K') (hΦ_nn : ∀ s, 0 ≤ Φ s) (hΦ_le : ∀ s, Φ s ≤ K') :
    let dP : R3 × ℝ → ℝ := fun p =>
      6 * p.2 * sphereMean h p.1 p.2 + 3 * p.2 ^ 2 * deriv (sphereMean h p.1) p.2
    let E : R3 × ℝ → ℝ := fun p =>
      Ψ (raw.M h p.1 p.2) * (raw.P h p.1 p.2 ^ 2 + ‖raw.V h p.1 p.2‖ ^ 2) / (2 * p.2 ^ 2)
    let E' : R3 × ℝ → ℝ := fun p =>
      (-Φ (raw.M h p.1 p.2) * raw.P h p.1 p.2) * (raw.P h p.1 p.2 ^ 2 + ‖raw.V h p.1 p.2‖ ^ 2) / (2 * p.2 ^ 2) +
        Ψ (raw.M h p.1 p.2) * (raw.P h p.1 p.2 * dP p +
          inner ℝ (raw.V h p.1 p.2) (∇ (fun z => raw.P h z p.2) p.1)) / p.2 ^ 2 -
        Ψ (raw.M h p.1 p.2) * (raw.P h p.1 p.2 ^ 2 + ‖raw.V h p.1 p.2‖ ^ 2) / p.2 ^ 3
    let srcL : R3 × ℝ → ℝ := fun p =>
      Φ (raw.M h p.1 p.2) * raw.P h p.1 p.2 * (raw.P h p.1 p.2 ^ 2 - ‖raw.V h p.1 p.2‖ ^ 2) / (2 * p.2 ^ 2)
    let srcR : R3 × ℝ → ℝ := fun p =>
      Ψ (raw.M h p.1 p.2) * (raw.P h p.1 p.2 ^ 2 - ‖raw.V h p.1 p.2‖ ^ 2) / p.2 ^ 3
    (∃ K, ∀ y, ∀ t ∈ Icc ε T, |E (y, t)| ≤ K / (1 + ‖y‖) ^ 8) ∧
    (∃ K, ∀ y, ∀ t ∈ Icc ε T, |E' (y, t)| ≤ K / (1 + ‖y‖) ^ 8) ∧
    (∃ K, ∀ y, ∀ t ∈ Icc ε T, |srcR (y, t) - srcL (y, t)| ≤ K / (1 + ‖y‖) ^ 8) := by
  intro dP E E' srcL srcR
  have hL3 := L3_slab_bounds h3 hh hε hεT.le
  have hT0 : 0 < T := hε.trans hεT
  set Λ := A * (1 + T) ^ 8
  have hΛ : 0 ≤ Λ := mul_nonneg hh.decay_pos.le (by positivity)
  set B0 := 3 * T ^ 2 * Λ
  have hB0 : 0 ≤ B0 := by positivity
  have h1div2 : ∀ t ∈ Icc ε T, (t ^ 2)⁻¹ ≤ (ε ^ 2)⁻¹ := fun t ht =>
    inv_anti₀ (pow_pos hε 2) (pow_le_pow_left₀ hε.le ht.1 2)
  have h1div3 : ∀ t ∈ Icc ε T, (t ^ 3)⁻¹ ≤ (ε ^ 3)⁻¹ := fun t ht =>
    inv_anti₀ (pow_pos hε 3) (pow_le_pow_left₀ hε.le ht.1 3)
  have h1div2_2 : ∀ t ∈ Icc ε T, (2 * t ^ 2)⁻¹ ≤ (2 * ε ^ 2)⁻¹ := fun t ht =>
    inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le ht.1 2) (by norm_num))
  have hsum_bd : ∀ y, ∀ t ∈ Icc ε T, raw.P h y t ^ 2 + ‖raw.V h y t‖ ^ 2 ≤ 2 * B0 ^ 2 / (1 + ‖y‖) ^ 8 := fun y t ht => by
    have hb := hL3 y t ht
    have hP_le : |raw.P h y t| ≤ B0 :=
      (hb.1.trans_eq (by ring : B0 / (1 + ‖y‖) ^ 8 = B0 * (1 / (1 + ‖y‖) ^ 8))).trans
        ((mul_le_mul_of_nonneg_left (inv_one_add_norm_pow_le_one y) hB0).trans_eq (mul_one _))
    have hV_le : ‖raw.V h y t‖ ≤ B0 :=
      (hb.2.1.trans_eq (by ring : B0 / (1 + ‖y‖) ^ 8 = B0 * (1 / (1 + ‖y‖) ^ 8))).trans
        ((mul_le_mul_of_nonneg_left (inv_one_add_norm_pow_le_one y) hB0).trans_eq (mul_one _))
    have h1 : raw.P h y t ^ 2 ≤ B0 ^ 2 / (1 + ‖y‖) ^ 8 := by
      rw [sq, ← abs_mul_abs_self]; exact (mul_le_mul hP_le hb.1 (abs_nonneg _) hB0).trans_eq (by ring)
    have h2 : ‖raw.V h y t‖ ^ 2 ≤ B0 ^ 2 / (1 + ‖y‖) ^ 8 := by
      rw [sq]; exact (mul_le_mul hV_le hb.2.1 (norm_nonneg _) hB0).trans_eq (by ring)
    linarith [show 2 * B0 ^ 2 / (1 + ‖y‖) ^ 8 = B0 ^ 2 / (1 + ‖y‖) ^ 8 + B0 ^ 2 / (1 + ‖y‖) ^ 8 by ring]
  have hdiff_bd : ∀ y, ∀ t ∈ Icc ε T,
      0 ≤ raw.P h y t ^ 2 - ‖raw.V h y t‖ ^ 2 ∧
        raw.P h y t ^ 2 - ‖raw.V h y t‖ ^ 2 ≤ B0 ^ 2 / (1 + ‖y‖) ^ 8 := fun y t ht => by
    have hb := hL3 y t ht
    have hlt : ‖raw.V h y t‖ < raw.P h y t := ((h3 hh).2.2.2.2.2.1 y t (hε.trans_le ht.1)).2.2.2.2.1
    have hP_le : |raw.P h y t| ≤ B0 :=
      (hb.1.trans_eq (by ring : B0 / (1 + ‖y‖) ^ 8 = B0 * (1 / (1 + ‖y‖) ^ 8))).trans
        ((mul_le_mul_of_nonneg_left (inv_one_add_norm_pow_le_one y) hB0).trans_eq (mul_one _))
    refine ⟨by nlinarith [norm_nonneg (raw.V h y t)], ?_⟩
    have h1 : raw.P h y t ^ 2 ≤ B0 ^ 2 / (1 + ‖y‖) ^ 8 := by
      rw [sq, ← abs_mul_abs_self]; exact (mul_le_mul hP_le hb.1 (abs_nonneg _) hB0).trans_eq (by ring)
    exact (sub_le_self _ (sq_nonneg _)).trans h1
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨B0 ^ 2 / ε ^ 2, fun y t ht => by
      have hΨM := hΨ_mem (raw.M h y t)
      dsimp [E]
      rw [abs_of_nonneg (div_nonneg (mul_nonneg hΨM.1 (by positivity)) (by positivity)), div_eq_mul_inv]
      calc Ψ (raw.M h y t) * (raw.P h y t ^ 2 + ‖raw.V h y t‖ ^ 2) * (2 * t ^ 2)⁻¹
          ≤ 1 * (2 * B0 ^ 2 / (1 + ‖y‖) ^ 8) * (2 * ε ^ 2)⁻¹ :=
            mul_le_mul (mul_le_mul hΨM.2 (hsum_bd y t ht) (by positivity) zero_le_one)
              (h1div2_2 t ht) (by positivity) (by positivity)
        _ = (B0 ^ 2 / ε ^ 2) / (1 + ‖y‖) ^ 8 := by field_simp [hε.ne']⟩
  · exact ⟨K' * B0 ^ 3 / ε ^ 2 + (B0 * (6 * T + 3 * T ^ 2) * Λ + B0 ^ 2) / ε ^ 2 + 2 * B0 ^ 2 / ε ^ 3,
      fun y t ht => by
        have hb := hL3 y t ht; have hΨM := hΨ_mem (raw.M h y t); have ht0 := hε.trans_le ht.1
        have hP_le : |raw.P h y t| ≤ B0 :=
          (hb.1.trans_eq (by ring : B0 / (1 + ‖y‖) ^ 8 = B0 * (1 / (1 + ‖y‖) ^ 8))).trans
            ((mul_le_mul_of_nonneg_left (inv_one_add_norm_pow_le_one y) hB0).trans_eq (mul_one _))
        have hV_le : ‖raw.V h y t‖ ≤ B0 :=
          (hb.2.1.trans_eq (by ring : B0 / (1 + ‖y‖) ^ 8 = B0 * (1 / (1 + ‖y‖) ^ 8))).trans
            ((mul_le_mul_of_nonneg_left (inv_one_add_norm_pow_le_one y) hB0).trans_eq (mul_one _))
        dsimp only [E']
        have h1 : |(-Φ (raw.M h y t) * raw.P h y t) * (raw.P h y t ^ 2 + ‖raw.V h y t‖ ^ 2) / (2 * t ^ 2)| ≤
            (K' * B0 ^ 3 / ε ^ 2) / (1 + ‖y‖) ^ 8 := by
          rw [abs_div, abs_mul, abs_mul, abs_neg, abs_of_nonneg (hΦ_nn _),
            abs_of_nonneg (by positivity : 0 ≤ raw.P h y t ^ 2 + ‖raw.V h y t‖ ^ 2),
            abs_of_nonneg (by positivity : 0 ≤ 2 * t ^ 2), div_eq_mul_inv]
          calc Φ (raw.M h y t) * |raw.P h y t| * (raw.P h y t ^ 2 + ‖raw.V h y t‖ ^ 2) * (2 * t ^ 2)⁻¹
              ≤ K' * B0 * (2 * B0 ^ 2 / (1 + ‖y‖) ^ 8) * (2 * ε ^ 2)⁻¹ :=
                mul_le_mul (mul_le_mul (mul_le_mul (hΦ_le _) hP_le (abs_nonneg _) hK')
                  (hsum_bd y t ht) (by positivity) (by positivity))
                  (h1div2_2 t ht) (by positivity) (by positivity)
            _ = (K' * B0 ^ 3 / ε ^ 2) / (1 + ‖y‖) ^ 8 := by field_simp [hε.ne']
        have h2 : |Ψ (raw.M h y t) * (raw.P h y t * dP (y, t) +
            inner ℝ (raw.V h y t) (∇ (fun z => raw.P h z t) y)) / t ^ 2| ≤
            ((B0 * (6 * T + 3 * T ^ 2) * Λ + B0 ^ 2) / ε ^ 2) / (1 + ‖y‖) ^ 8 := by
          rw [abs_div, abs_mul, abs_of_nonneg hΨM.1, abs_of_nonneg (pow_nonneg ht0.le 2), div_eq_mul_inv]
          have hmid : |raw.P h y t * dP (y, t) + inner ℝ (raw.V h y t) (∇ (fun z => raw.P h z t) y)| ≤
              (B0 * (6 * T + 3 * T ^ 2) * Λ + B0 ^ 2) / (1 + ‖y‖) ^ 8 := by
            refine (abs_add_le _ _).trans ?_
            have ha1 : |raw.P h y t * dP (y, t)| ≤ (B0 * (6 * T + 3 * T ^ 2) * Λ) / (1 + ‖y‖) ^ 8 := by
              rw [abs_mul]
              exact (mul_le_mul hP_le hb.2.2.2.2.1 (abs_nonneg _) hB0).trans_eq (by ring)
            have ha2 : |inner ℝ (raw.V h y t) (∇ (fun z => raw.P h z t) y)| ≤ B0 ^ 2 / (1 + ‖y‖) ^ 8 :=
              (abs_real_inner_le_norm _ _).trans
                ((mul_le_mul hV_le hb.2.2.2.2.2 (norm_nonneg _) hB0).trans_eq (by ring))
            linarith [show (B0 * (6 * T + 3 * T ^ 2) * Λ + B0 ^ 2) / (1 + ‖y‖) ^ 8 =
              (B0 * (6 * T + 3 * T ^ 2) * Λ) / (1 + ‖y‖) ^ 8 + B0 ^ 2 / (1 + ‖y‖) ^ 8 by ring]
          calc Ψ (raw.M h y t) * |raw.P h y t * dP (y, t) +
                inner ℝ (raw.V h y t) (∇ (fun z => raw.P h z t) y)| * (t ^ 2)⁻¹
              ≤ 1 * ((B0 * (6 * T + 3 * T ^ 2) * Λ + B0 ^ 2) / (1 + ‖y‖) ^ 8) * (ε ^ 2)⁻¹ :=
                mul_le_mul (mul_le_mul hΨM.2 hmid (abs_nonneg _) zero_le_one) (h1div2 t ht)
                  (by positivity) (by positivity)
            _ = ((B0 * (6 * T + 3 * T ^ 2) * Λ + B0 ^ 2) / ε ^ 2) / (1 + ‖y‖) ^ 8 := by ring
        have h3b : |Ψ (raw.M h y t) * (raw.P h y t ^ 2 + ‖raw.V h y t‖ ^ 2) / t ^ 3| ≤
            (2 * B0 ^ 2 / ε ^ 3) / (1 + ‖y‖) ^ 8 := by
          rw [abs_of_nonneg (div_nonneg (mul_nonneg hΨM.1 (by positivity)) (pow_nonneg ht0.le 3)), div_eq_mul_inv]
          calc Ψ (raw.M h y t) * (raw.P h y t ^ 2 + ‖raw.V h y t‖ ^ 2) * (t ^ 3)⁻¹
              ≤ 1 * (2 * B0 ^ 2 / (1 + ‖y‖) ^ 8) * (ε ^ 3)⁻¹ :=
                mul_le_mul (mul_le_mul hΨM.2 (hsum_bd y t ht) (by positivity) zero_le_one) (h1div3 t ht)
                  (by positivity) (by positivity)
            _ = (2 * B0 ^ 2 / ε ^ 3) / (1 + ‖y‖) ^ 8 := by ring
        have htri : |(-Φ (raw.M h y t) * raw.P h y t) * (raw.P h y t ^ 2 + ‖raw.V h y t‖ ^ 2) / (2 * t ^ 2) +
            Ψ (raw.M h y t) * (raw.P h y t * dP (y, t) +
              inner ℝ (raw.V h y t) (∇ (fun z => raw.P h z t) y)) / t ^ 2 -
            Ψ (raw.M h y t) * (raw.P h y t ^ 2 + ‖raw.V h y t‖ ^ 2) / t ^ 3| ≤
            |(-Φ (raw.M h y t) * raw.P h y t) * (raw.P h y t ^ 2 + ‖raw.V h y t‖ ^ 2) / (2 * t ^ 2)| +
            |Ψ (raw.M h y t) * (raw.P h y t * dP (y, t) +
              inner ℝ (raw.V h y t) (∇ (fun z => raw.P h z t) y)) / t ^ 2| +
            |Ψ (raw.M h y t) * (raw.P h y t ^ 2 + ‖raw.V h y t‖ ^ 2) / t ^ 3| :=
          (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        have hsum : (K' * B0 ^ 3 / ε ^ 2 + (B0 * (6 * T + 3 * T ^ 2) * Λ + B0 ^ 2) / ε ^ 2 +
            2 * B0 ^ 2 / ε ^ 3) / (1 + ‖y‖) ^ 8 = (K' * B0 ^ 3 / ε ^ 2) / (1 + ‖y‖) ^ 8 +
            ((B0 * (6 * T + 3 * T ^ 2) * Λ + B0 ^ 2) / ε ^ 2) / (1 + ‖y‖) ^ 8 +
            (2 * B0 ^ 2 / ε ^ 3) / (1 + ‖y‖) ^ 8 := by ring
        linarith⟩
  · exact ⟨B0 ^ 2 / ε ^ 3 + K' * B0 ^ 3 / (2 * ε ^ 2), fun y t ht => by
      have hb := hL3 y t ht; have hΨM := hΨ_mem (raw.M h y t); have ht0 := hε.trans_le ht.1
      have hlt : ‖raw.V h y t‖ < raw.P h y t := ((h3 hh).2.2.2.2.2.1 y t ht0).2.2.2.2.1
      have hPnn : 0 ≤ raw.P h y t := (norm_nonneg _).trans hlt.le
      have hP_le : raw.P h y t ≤ B0 :=
        ((abs_of_nonneg hPnn ▸ hb.1).trans_eq (by ring : B0 / (1 + ‖y‖) ^ 8 = B0 * (1 / (1 + ‖y‖) ^ 8))).trans
          ((mul_le_mul_of_nonneg_left (inv_one_add_norm_pow_le_one y) hB0).trans_eq (mul_one _))
      have hd := hdiff_bd y t ht
      dsimp only [srcR, srcL]
      have h1 : |Ψ (raw.M h y t) * (raw.P h y t ^ 2 - ‖raw.V h y t‖ ^ 2) / t ^ 3| ≤
          (B0 ^ 2 / ε ^ 3) / (1 + ‖y‖) ^ 8 := by
        rw [abs_of_nonneg (div_nonneg (mul_nonneg hΨM.1 hd.1) (pow_nonneg ht0.le 3)), div_eq_mul_inv]
        calc Ψ (raw.M h y t) * (raw.P h y t ^ 2 - ‖raw.V h y t‖ ^ 2) * (t ^ 3)⁻¹
            ≤ 1 * (B0 ^ 2 / (1 + ‖y‖) ^ 8) * (ε ^ 3)⁻¹ :=
              mul_le_mul (mul_le_mul hΨM.2 hd.2 hd.1 zero_le_one) (h1div3 t ht)
                (by positivity) (by positivity)
          _ = (B0 ^ 2 / ε ^ 3) / (1 + ‖y‖) ^ 8 := by ring
      have h2 : |Φ (raw.M h y t) * raw.P h y t * (raw.P h y t ^ 2 - ‖raw.V h y t‖ ^ 2) / (2 * t ^ 2)| ≤
          (K' * B0 ^ 3 / (2 * ε ^ 2)) / (1 + ‖y‖) ^ 8 := by
        rw [abs_of_nonneg (div_nonneg (mul_nonneg (mul_nonneg (hΦ_nn _) hPnn) hd.1) (by positivity)),
          div_eq_mul_inv]
        calc Φ (raw.M h y t) * raw.P h y t * (raw.P h y t ^ 2 - ‖raw.V h y t‖ ^ 2) * (2 * t ^ 2)⁻¹
            ≤ K' * B0 * (B0 ^ 2 / (1 + ‖y‖) ^ 8) * (2 * ε ^ 2)⁻¹ :=
              mul_le_mul (mul_le_mul (mul_le_mul (hΦ_le _) hP_le hPnn hK')
                hd.2 hd.1 (by positivity)) (h1div2_2 t ht) (by positivity) (by positivity)
          _ = (K' * B0 ^ 3 / (2 * ε ^ 2)) / (1 + ‖y‖) ^ 8 := by ring
      exact (abs_sub _ _).trans (by
        linarith [show (B0 ^ 2 / ε ^ 3 + K' * B0 ^ 3 / (2 * ε ^ 2)) / (1 + ‖y‖) ^ 8 =
          (B0 ^ 2 / ε ^ 3) / (1 + ‖y‖) ^ 8 + (K' * B0 ^ 3 / (2 * ε ^ 2)) / (1 + ‖y‖) ^ 8 by ring])⟩

private lemma wave_slab_eq (h3 : L3Statement) {h : R3 → ℝ} {C A : ℝ}
    (hh : PositiveDensity h C A) {ε T : ℝ} (hε : 0 < ε) (hεT : ε < T)
    {Ψ Φ : ℝ → ℝ} (hΨ_cd : ContDiff ℝ 1 Ψ) (hΦ_cont : Continuous Φ)
    (hΨ_deriv : ∀ s, HasDerivAt Ψ (-Φ s) s) (hΨ_mem : ∀ s, Ψ s ∈ Icc (0 : ℝ) 1)
    {K' : ℝ} (hK' : 0 ≤ K') (hΦ_nn : ∀ s, 0 ≤ Φ s) (hΦ_le : ∀ s, Φ s ≤ K') :
    let μ := Measure.prod dν (volume.restrict (Ioc ε T))
    let srcL : R3 × ℝ → ℝ := fun p =>
      Φ (raw.M h p.1 p.2) * raw.P h p.1 p.2 * (raw.P h p.1 p.2 ^ 2 - ‖raw.V h p.1 p.2‖ ^ 2) / (2 * p.2 ^ 2)
    let srcR : R3 × ℝ → ℝ := fun p =>
      Ψ (raw.M h p.1 p.2) * (raw.P h p.1 p.2 ^ 2 - ‖raw.V h p.1 p.2‖ ^ 2) / p.2 ^ 3
    (∫ p, (srcR p - srcL p) ∂μ) =
      (∫ y, Ψ (raw.M h y T) * (raw.P h y T ^ 2 + ‖raw.V h y T‖ ^ 2) / (2 * T ^ 2) ∂dν) -
      ∫ y, Ψ (raw.M h y ε) * (raw.P h y ε ^ 2 + ‖raw.V h y ε‖ ^ 2) / (2 * ε ^ 2) ∂dν := by
  intro μ srcL srcR
  let W : R3 × ℝ → R3 := fun p => (Ψ (raw.M h p.1 p.2) * raw.P h p.1 p.2 / p.2 ^ 2) • raw.V h p.1 p.2
  let E : R3 × ℝ → ℝ := fun p =>
    Ψ (raw.M h p.1 p.2) * (raw.P h p.1 p.2 ^ 2 + ‖raw.V h p.1 p.2‖ ^ 2) / (2 * p.2 ^ 2)
  let dP : R3 × ℝ → ℝ := fun p =>
    6 * p.2 * sphereMean h p.1 p.2 + 3 * p.2 ^ 2 * deriv (sphereMean h p.1) p.2
  let E' : R3 × ℝ → ℝ := fun p =>
    (-Φ (raw.M h p.1 p.2) * raw.P h p.1 p.2) * (raw.P h p.1 p.2 ^ 2 + ‖raw.V h p.1 p.2‖ ^ 2) / (2 * p.2 ^ 2) +
      Ψ (raw.M h p.1 p.2) * (raw.P h p.1 p.2 * dP p +
        inner ℝ (raw.V h p.1 p.2) (∇ (fun z => raw.P h z p.2) p.1)) / p.2 ^ 2 -
      Ψ (raw.M h p.1 p.2) * (raw.P h p.1 p.2 ^ 2 + ‖raw.V h p.1 p.2‖ ^ 2) / p.2 ^ 3
  have hW_cd : ∀ t ∈ Icc ε T, ContDiff ℝ 1 (fun y => W (y, t)) := by
    intro t ht
    have ht0 : 0 < t := hε.trans_le ht.1
    have hMt : ContDiff ℝ 1 (fun y => raw.M h y t) :=
      ((h3 hh).2.2.1.comp_contDiff (contDiff_id.prodMk contDiff_const) (fun _ => ht0)).of_le (by norm_num)
    exact (((hΨ_cd.comp hMt).mul (contDiff_P_slice h3 hh ht0)).div_const (t ^ 2)).smul (contDiff_V_slice h3 hh ht0)
  have hW_bd := wave_slab_W_bd h3 hh hε hεT hΨ_deriv hΨ_mem hK' hΦ_nn hΦ_le
  have hE_deriv : ∀ y, ∀ t ∈ Icc ε T, HasDerivAt (fun s => E (y, s)) (E' (y, t)) t := by
    intro y t ht
    have ht0 : 0 < t := hε.trans_le ht.1
    have h3t := (h3 hh).2.2.2.2.2.1 y t ht0
    have hΨd : HasDerivAt (fun s => Ψ (raw.M h y s)) (-Φ (raw.M h y t) * raw.P h y t) t :=
      (hΨ_deriv _).comp t h3t.1
    have hPd := hasDerivAt_P_explicit h3 hh (y := y) ht0
    have hP2d : HasDerivAt (fun s => raw.P h y s ^ 2) (2 * raw.P h y t * dP (y, t)) t :=
      (hPd.pow 2).congr_deriv (by dsimp [dP]; ring)
    have hV2d : HasDerivAt (fun s => ‖raw.V h y s‖ ^ 2)
        (2 * inner ℝ (raw.V h y t) (∇ (fun z => raw.P h z t) y)) t := by
      have h1 : (fun s => ‖raw.V h y s‖ ^ 2) = fun s => inner ℝ (raw.V h y s) (raw.V h y s) :=
        funext fun s => (real_inner_self_eq_norm_sq _).symm
      rw [h1]
      exact (h3t.2.2.2.2.2.1.inner ℝ h3t.2.2.2.2.2.1).congr_deriv (by
        rw [real_inner_comm (∇ (fun z => raw.P h z t) y)]; ring)
    have hnum := hΨd.mul (hP2d.add hV2d)
    have hden : HasDerivAt (fun s : ℝ => 2 * s ^ 2) (4 * t) t :=
      ((hasDerivAt_pow 2 t).const_mul (2 : ℝ)).congr_deriv (by ring)
    exact (hnum.div hden (mul_ne_zero two_ne_zero (pow_ne_zero 2 ht0.ne'))).congr_deriv (by
      dsimp [E', dP]; field_simp [ht0.ne']; ring)
  have hpde : ∀ y, ∀ t ∈ Icc ε T,
      E' (y, t) - OneSided.A.spaceDiv (fun z => W (z, t)) y = srcR (y, t) - srcL (y, t) := by
    intro y t ht
    have ht0 : 0 < t := hε.trans_le ht.1
    have h3t := (h3 hh).2.2.2.2.2.1 y t ht0
    have hPdiv : dP (y, t) = OneSided.A.spaceDiv (fun z => raw.V h z t) y + 2 * raw.P h y t / t :=
      (hasDerivAt_P_explicit h3 hh ht0).unique h3t.2.2.2.2.2.2.2
    have hPt_diff : DifferentiableAt ℝ (fun z => raw.P h z t) y :=
      (contDiff_P_slice h3 hh ht0).differentiable one_ne_zero y
    have hVt_diff : DifferentiableAt ℝ (fun z => raw.V h z t) y :=
      (contDiff_V_slice h3 hh ht0).differentiable one_ne_zero y
    have hΨM_d : HasFDerivAt (fun z => Ψ (raw.M h z t))
        ((-Φ (raw.M h y t)) • innerSL ℝ (raw.V h y t)) y := by
      refine ((hΨ_deriv (raw.M h y t)).hasFDerivAt.comp y h3t.2.1).congr_fderiv ?_
      ext v; simp; ring
    have hsc : HasFDerivAt (fun z => Ψ (raw.M h z t) * raw.P h z t / t ^ 2)
        ((t ^ 2)⁻¹ • (Ψ (raw.M h y t) • fderiv ℝ (fun z => raw.P h z t) y +
          raw.P h y t • (-Φ (raw.M h y t)) • innerSL ℝ (raw.V h y t))) y :=
      ((hΨM_d.mul hPt_diff.hasFDerivAt).const_smul (t ^ 2)⁻¹).congr_of_eventuallyEq
        (Eventually.of_forall fun z => by simp [div_eq_inv_mul])
    have hdivW : OneSided.A.spaceDiv (fun z => W (z, t)) y =
        -Φ (raw.M h y t) * raw.P h y t * ‖raw.V h y t‖ ^ 2 / t ^ 2 +
          Ψ (raw.M h y t) * inner ℝ (raw.V h y t) (∇ (fun z => raw.P h z t) y) / t ^ 2 +
          Ψ (raw.M h y t) * raw.P h y t * OneSided.A.spaceDiv (fun z => raw.V h z t) y / t ^ 2 := by
      dsimp [W]
      rw [OneSided.A.spaceDiv_smul hsc hVt_diff]
      have hgP : fderiv ℝ (fun z => raw.P h z t) y (raw.V h y t) =
          inner ℝ (raw.V h y t) (∇ (fun z => raw.P h z t) y) := by
        rw [real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply]
      simp only [smul_apply, add_apply, smul_eq_mul, hgP,
        innerSL_apply_apply, real_inner_self_eq_norm_sq]
      ring
    dsimp [E', srcR, srcL]; rw [hPdiv, hdivW]; field_simp [ht0.ne']; ring
  obtain ⟨hE_cont, hE'_cont, hsrc_cont⟩ := wave_slab_cont h3 hh (T := T) hε hΨ_cd hΦ_cont
  obtain ⟨hE_bd, hE'_bd, hsrc_bd⟩ := wave_slab_decay h3 hh hε hεT hΨ_mem hK' hΦ_nn hΦ_le
  exact flatSlab_identity (W := W) (E := E) (E' := E') (src := fun p => srcR p - srcL p)
    hεT.le hW_cd hW_bd hE_cont hE_bd hE_deriv hE'_cont hE'_bd hsrc_cont hsrc_bd hpde

private lemma wave_slab_flat_identity (h3 : L3Statement) {h : R3 → ℝ} {C A : ℝ}
    (hh : PositiveDensity h C A) {ε T : ℝ} (hε : 0 < ε) (hεT : ε < T)
    {Ψ Φ : ℝ → ℝ} (hΨ_cd : ContDiff ℝ 1 Ψ) (hΦ_cont : Continuous Φ)
    (hΨ_deriv : ∀ s, HasDerivAt Ψ (-Φ s) s) (hΨ_mem : ∀ s, Ψ s ∈ Icc (0 : ℝ) 1)
    {K' : ℝ} (hK' : 0 ≤ K') (hΦ_nn : ∀ s, 0 ≤ Φ s) (hΦ_le : ∀ s, Φ s ≤ K') :
    let μ := Measure.prod dν (volume.restrict (Ioc ε T))
    let srcL : R3 × ℝ → ℝ := fun p =>
      Φ (raw.M h p.1 p.2) * raw.P h p.1 p.2 * (raw.P h p.1 p.2 ^ 2 - ‖raw.V h p.1 p.2‖ ^ 2) / (2 * p.2 ^ 2)
    let srcR : R3 × ℝ → ℝ := fun p =>
      Ψ (raw.M h p.1 p.2) * (raw.P h p.1 p.2 ^ 2 - ‖raw.V h p.1 p.2‖ ^ 2) / p.2 ^ 3
    Integrable srcL μ ∧ Integrable srcR μ ∧
      (∫ p, srcL p ∂μ) ≤ (∫ p, srcR p ∂μ) + 9 * ε ^ 2 * C * raw.mass h := by
  intro μ srcL srcR
  have hL3 := L3_slab_bounds h3 hh hε hεT.le
  have hT0 : 0 < T := hε.trans hεT
  set Λ := A * (1 + T) ^ 8
  have hΛ : 0 ≤ Λ := mul_nonneg hh.decay_pos.le (by positivity)
  set B0 := 3 * T ^ 2 * Λ
  have hB0 : 0 ≤ B0 := by positivity
  let E : R3 × ℝ → ℝ := fun p =>
    Ψ (raw.M h p.1 p.2) * (raw.P h p.1 p.2 ^ 2 + ‖raw.V h p.1 p.2‖ ^ 2) / (2 * p.2 ^ 2)
  have hM_cont : ContinuousOn (fun p : R3 × ℝ => raw.M h p.1 p.2) (univ ×ˢ Icc ε T) :=
    ((h3 hh).2.2.1.mono fun p (hp : p ∈ univ ×ˢ Icc ε T) => hε.trans_le hp.2.1).continuousOn
  have hP_cont : ContinuousOn (fun p : R3 × ℝ => raw.P h p.1 p.2) (univ ×ˢ Icc ε T) :=
    (((continuous_const.mul (continuous_snd.pow 2)).mul (h3 hh).1.continuous).continuousOn).congr
      fun p (hp : p ∈ univ ×ˢ Icc ε T) => ((h3 hh).2.2.2.2.2.1 p.1 p.2 (hε.trans_le hp.2.1)).2.2.1
  have hV_cont : ContinuousOn (fun p : R3 × ℝ => raw.V h p.1 p.2) (univ ×ˢ Icc ε T) :=
    (((continuous_const.mul (continuous_snd.pow 2)).smul (h3 hh).2.1.continuous).continuousOn).congr
      fun p (hp : p ∈ univ ×ˢ Icc ε T) => ((h3 hh).2.2.2.2.2.1 p.1 p.2 (hε.trans_le hp.2.1)).2.2.2.1
  have h1div3 : ∀ t ∈ Icc ε T, (t ^ 3)⁻¹ ≤ (ε ^ 3)⁻¹ := fun t ht =>
    inv_anti₀ (pow_pos hε 3) (pow_le_pow_left₀ hε.le ht.1 3)
  have h1div2_2 : ∀ t ∈ Icc ε T, (2 * t ^ 2)⁻¹ ≤ (2 * ε ^ 2)⁻¹ := fun t ht =>
    inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le ht.1 2) (by norm_num))
  have hsum_bd : ∀ y, ∀ t ∈ Icc ε T, raw.P h y t ^ 2 + ‖raw.V h y t‖ ^ 2 ≤ 2 * B0 ^ 2 / (1 + ‖y‖) ^ 8 := fun y t ht => by
    have hb := hL3 y t ht
    have hP_le : |raw.P h y t| ≤ B0 :=
      (hb.1.trans_eq (by ring : B0 / (1 + ‖y‖) ^ 8 = B0 * (1 / (1 + ‖y‖) ^ 8))).trans
        ((mul_le_mul_of_nonneg_left (inv_one_add_norm_pow_le_one y) hB0).trans_eq (mul_one _))
    have hV_le : ‖raw.V h y t‖ ≤ B0 :=
      (hb.2.1.trans_eq (by ring : B0 / (1 + ‖y‖) ^ 8 = B0 * (1 / (1 + ‖y‖) ^ 8))).trans
        ((mul_le_mul_of_nonneg_left (inv_one_add_norm_pow_le_one y) hB0).trans_eq (mul_one _))
    have h1 : raw.P h y t ^ 2 ≤ B0 ^ 2 / (1 + ‖y‖) ^ 8 := by
      rw [sq, ← abs_mul_abs_self]; exact (mul_le_mul hP_le hb.1 (abs_nonneg _) hB0).trans_eq (by ring)
    have h2 : ‖raw.V h y t‖ ^ 2 ≤ B0 ^ 2 / (1 + ‖y‖) ^ 8 := by
      rw [sq]; exact (mul_le_mul hV_le hb.2.1 (norm_nonneg _) hB0).trans_eq (by ring)
    linarith [show 2 * B0 ^ 2 / (1 + ‖y‖) ^ 8 = B0 ^ 2 / (1 + ‖y‖) ^ 8 + B0 ^ 2 / (1 + ‖y‖) ^ 8 by ring]
  have hdiff_bd : ∀ y, ∀ t ∈ Icc ε T,
      0 ≤ raw.P h y t ^ 2 - ‖raw.V h y t‖ ^ 2 ∧
        raw.P h y t ^ 2 - ‖raw.V h y t‖ ^ 2 ≤ B0 ^ 2 / (1 + ‖y‖) ^ 8 := fun y t ht => by
    have hb := hL3 y t ht
    have hlt : ‖raw.V h y t‖ < raw.P h y t := ((h3 hh).2.2.2.2.2.1 y t (hε.trans_le ht.1)).2.2.2.2.1
    have hP_le : |raw.P h y t| ≤ B0 :=
      (hb.1.trans_eq (by ring : B0 / (1 + ‖y‖) ^ 8 = B0 * (1 / (1 + ‖y‖) ^ 8))).trans
        ((mul_le_mul_of_nonneg_left (inv_one_add_norm_pow_le_one y) hB0).trans_eq (mul_one _))
    refine ⟨by nlinarith [norm_nonneg (raw.V h y t)], ?_⟩
    have h1 : raw.P h y t ^ 2 ≤ B0 ^ 2 / (1 + ‖y‖) ^ 8 := by
      rw [sq, ← abs_mul_abs_self]; exact (mul_le_mul hP_le hb.1 (abs_nonneg _) hB0).trans_eq (by ring)
    exact (sub_le_self _ (sq_nonneg _)).trans h1
  have hflat : (∫ p, (srcR p - srcL p) ∂μ) = (∫ y, E (y, T) ∂dν) - ∫ y, E (y, ε) ∂dν :=
    wave_slab_eq h3 hh hε hεT hΨ_cd hΦ_cont hΨ_deriv hΨ_mem hK' hΦ_nn hΦ_le
  have hsub_ae : ∀ᵐ p : R3 × ℝ ∂μ, p ∈ univ ×ˢ Ioc ε T :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc) |>.mono fun p hp =>
      ⟨mem_univ _, hp⟩
  have hdom_slab : ∀ K : ℝ, Integrable (fun p : R3 × ℝ => K / (1 + ‖p.1‖) ^ 8) μ := fun K => by
    simpa [μ] using (integrable_const_div_one_add_norm_pow K (n := 8) (by norm_num)).mul_prod
      (((continuousOn_const (c := (1 : ℝ))).integrableOn_Icc (a := ε) (b := T)).mono_set Ioc_subset_Icc_self)
  have hsrcL_int : Integrable srcL μ := by
    have hcont : ContinuousOn srcL (univ ×ˢ Icc ε T) :=
      (((hΦ_cont.comp_continuousOn hM_cont).mul hP_cont).mul ((hP_cont.pow 2).sub (hV_cont.norm.pow 2))).div
        (continuous_const.mul (continuous_snd.pow 2)).continuousOn fun p hp =>
          mul_ne_zero two_ne_zero (pow_ne_zero 2 (hε.trans_le hp.2.1).ne')
    have hm := (hcont.mono (prod_mono Subset.rfl Ioc_subset_Icc_self)).aestronglyMeasurable
      (MeasurableSet.univ.prod measurableSet_Ioc) (μ := μ)
    rw [Measure.restrict_eq_self_of_ae_mem hsub_ae] at hm
    refine (hdom_slab (K' * B0 ^ 3 / (2 * ε ^ 2))).mono' hm (hsub_ae.mono fun p hp => ?_)
    have ht := Ioc_subset_Icc_self hp.2; have ht0 := hε.trans_le ht.1; have hb := hL3 p.1 p.2 ht
    have hlt : ‖raw.V h p.1 p.2‖ < raw.P h p.1 p.2 := ((h3 hh).2.2.2.2.2.1 p.1 p.2 ht0).2.2.2.2.1
    have hPnn : 0 ≤ raw.P h p.1 p.2 := (norm_nonneg _).trans hlt.le
    have hP_le : raw.P h p.1 p.2 ≤ B0 :=
      ((abs_of_nonneg hPnn ▸ hb.1).trans_eq (by ring : B0 / (1 + ‖p.1‖) ^ 8 = B0 * (1 / (1 + ‖p.1‖) ^ 8))).trans
        ((mul_le_mul_of_nonneg_left (inv_one_add_norm_pow_le_one p.1) hB0).trans_eq (mul_one _))
    have hd := hdiff_bd p.1 p.2 ht
    rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (mul_nonneg (hΦ_nn _) hPnn) hd.1) (by positivity)),
      div_eq_mul_inv]
    calc Φ (raw.M h p.1 p.2) * raw.P h p.1 p.2 * (raw.P h p.1 p.2 ^ 2 - ‖raw.V h p.1 p.2‖ ^ 2) * (2 * p.2 ^ 2)⁻¹
        ≤ K' * B0 * (B0 ^ 2 / (1 + ‖p.1‖) ^ 8) * (2 * ε ^ 2)⁻¹ :=
          mul_le_mul (mul_le_mul (mul_le_mul (hΦ_le _) hP_le hPnn hK') hd.2 hd.1 (by positivity))
            (h1div2_2 p.2 ht) (by positivity) (by positivity)
      _ = (K' * B0 ^ 3 / (2 * ε ^ 2)) / (1 + ‖p.1‖) ^ 8 := by ring
  have hsrcR_int : Integrable srcR μ := by
    have hcont : ContinuousOn srcR (univ ×ˢ Icc ε T) :=
      ((hΨ_cd.continuous.comp_continuousOn hM_cont).mul ((hP_cont.pow 2).sub (hV_cont.norm.pow 2))).div
        (continuous_snd.pow 3).continuousOn fun p hp => pow_ne_zero 3 (hε.trans_le hp.2.1).ne'
    have hm := (hcont.mono (prod_mono Subset.rfl Ioc_subset_Icc_self)).aestronglyMeasurable
      (MeasurableSet.univ.prod measurableSet_Ioc) (μ := μ)
    rw [Measure.restrict_eq_self_of_ae_mem hsub_ae] at hm
    refine (hdom_slab (B0 ^ 2 / ε ^ 3)).mono' hm (hsub_ae.mono fun p hp => ?_)
    have ht := Ioc_subset_Icc_self hp.2; have ht0 := hε.trans_le ht.1
    have hd := hdiff_bd p.1 p.2 ht
    rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (hΨ_mem _).1 hd.1) (pow_nonneg ht0.le 3)), div_eq_mul_inv]
    calc Ψ (raw.M h p.1 p.2) * (raw.P h p.1 p.2 ^ 2 - ‖raw.V h p.1 p.2‖ ^ 2) * (p.2 ^ 3)⁻¹
        ≤ 1 * (B0 ^ 2 / (1 + ‖p.1‖) ^ 8) * (ε ^ 3)⁻¹ :=
          mul_le_mul (mul_le_mul (hΨ_mem _).2 hd.2 hd.1 zero_le_one) (h1div3 p.2 ht)
            (by positivity) (by positivity)
      _ = (B0 ^ 2 / ε ^ 3) / (1 + ‖p.1‖) ^ 8 := by ring
  have htop_nn : 0 ≤ ∫ y, E (y, T) ∂dν :=
    integral_nonneg fun y => div_nonneg (mul_nonneg (hΨ_mem _).1 (by positivity)) (by positivity)
  have hbot_le : (∫ y, E (y, ε) ∂dν) ≤ 9 * ε ^ 2 * C * raw.mass h := by
    have hsm := ((h3 hh).2.2.2.2.2.2.1 ε hε.le).2.1
    have hEε_int : Integrable (fun y => E (y, ε)) dν := by
      refine (integrable_const_div_one_add_norm_pow (B0 ^ 2 / ε ^ 2) (n := 8) (by norm_num)).mono' ?_ (ae_of_all _ fun y => ?_)
      · exact (continuousOn_univ.mp ((((hΨ_cd.continuous.comp_continuousOn hM_cont).mul
          ((hP_cont.pow 2).add (hV_cont.norm.pow 2))).div
          (continuous_const.mul (continuous_snd.pow 2)).continuousOn fun p hp =>
            mul_ne_zero two_ne_zero (pow_ne_zero 2 (hε.trans_le hp.2.1).ne')).comp
          (continuous_id.prodMk continuous_const).continuousOn fun z _ => ⟨mem_univ _, le_rfl, hεT.le⟩)).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (hΨ_mem _).1 (by positivity)) (by positivity))]
        calc Ψ (raw.M h y ε) * (raw.P h y ε ^ 2 + ‖raw.V h y ε‖ ^ 2) / (2 * ε ^ 2)
            ≤ 1 * (2 * B0 ^ 2 / (1 + ‖y‖) ^ 8) / (2 * ε ^ 2) :=
              div_le_div_of_nonneg_right (mul_le_mul (hΨ_mem _).2 (hsum_bd y ε ⟨le_rfl, hεT.le⟩)
                (by positivity) zero_le_one) (by positivity)
          _ = (B0 ^ 2 / ε ^ 2) / (1 + ‖y‖) ^ 8 := by ring
    calc (∫ y, E (y, ε) ∂dν) ≤ ∫ y, (9 * ε ^ 2 * C) * sphereMean h y ε ∂dν := by
          refine integral_mono hEε_int (hsm.1.const_mul _) fun y => ?_
          have h3y := (h3 hh).2.2.2.2.2.1 y ε hε
          have hPeq : raw.P h y ε = 3 * ε ^ 2 * sphereMean h y ε := h3y.2.2.1
          have hlt : ‖raw.V h y ε‖ < raw.P h y ε := h3y.2.2.2.2.1
          have hsm_nn : 0 ≤ sphereMean h y ε := integral_nonneg fun ω => (hh.pos _).le
          have hsm_le : sphereMean h y ε ≤ C := by
            unfold sphereMean
            calc (∫ ω : Metric.sphere (0 : R3) 1, h (y + ε • (ω : R3)) ∂unitSphereMeasure)
                ≤ ∫ _ : Metric.sphere (0 : R3) 1, C ∂unitSphereMeasure :=
                  integral_mono (((h3 hh).2.2.2.1 y ε).2.1) (integrable_const C) fun ω => hh.bounded _
              _ = C := by simp
          have hP2 : raw.P h y ε ^ 2 + ‖raw.V h y ε‖ ^ 2 ≤ 2 * raw.P h y ε ^ 2 := by
            nlinarith [norm_nonneg (raw.V h y ε)]
          dsimp [E]
          calc Ψ (raw.M h y ε) * (raw.P h y ε ^ 2 + ‖raw.V h y ε‖ ^ 2) / (2 * ε ^ 2)
              ≤ 1 * (2 * raw.P h y ε ^ 2) / (2 * ε ^ 2) :=
                div_le_div_of_nonneg_right (mul_le_mul (hΨ_mem _).2 hP2 (by positivity) zero_le_one) (by positivity)
            _ = 9 * ε ^ 2 * sphereMean h y ε * sphereMean h y ε := by rw [hPeq]; field_simp [hε.ne']; ring
            _ ≤ 9 * ε ^ 2 * C * sphereMean h y ε := by
                nlinarith [mul_le_mul_of_nonneg_left hsm_le (show 0 ≤ 9 * ε ^ 2 * sphereMean h y ε by positivity)]
      _ = 9 * ε ^ 2 * C * raw.mass h := by rw [integral_const_mul, hsm.2]
  rw [integral_sub hsrcR_int hsrcL_int] at hflat
  exact ⟨hsrcL_int, hsrcR_int, by linarith⟩

private lemma hKernel_eq_defect (h3 : L3Statement) (h4 : L4Statement) {h : R3 → ℝ} {C A : ℝ}
    (hh : PositiveDensity h C A) {u : ℝ} (hu : u ∈ Ioo 0 (raw.mass h)) (y : R3) :
    raw.hKernel h u y =
      (raw.P h y (raw.r h u y) ^ 2 - ‖raw.V h y (raw.r h u y)‖ ^ 2) / (9 * raw.r h u y ^ 2) := by
  have h4u := (h4 hh).2.2.1 u hu y
  set r := raw.r h u y
  have hr : 0 < r := h4u.2.2.2.1
  have hPpos : 0 < raw.P h y r := h4u.2.2.2.2.2.1
  have hPeq : raw.P h y r = 3 * r ^ 2 * sphereMean h y r := ((h3 hh).2.2.2.2.2.1 y r hr).2.2.1
  have hgrad : ∇ (raw.r h u) y = -(raw.P h y r)⁻¹ • raw.V h y r := h4u.2.2.2.2.2.2.2.1.gradient
  have hnorm_grad : ‖∇ (raw.r h u) y‖ ^ 2 = ‖raw.V h y r‖ ^ 2 / raw.P h y r ^ 2 := by
    rw [hgrad, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.mpr hPpos),
      mul_pow, inv_pow, div_eq_inv_mul]
  unfold Units.hKernel Units.sigma
  dsimp only
  rw [hnorm_grad, show sphereMean h y r = raw.P h y r / (3 * r ^ 2) by
    rw [hPeq]; field_simp [hr.ne']]
  dsimp only [r] at hr hPpos ⊢
  field_simp [hr.ne', hPpos.ne']; ring

private lemma qS_eq_defect (h3 : L3Statement) (h4 : L4Statement) {h : R3 → ℝ} {C A : ℝ}
    (hh : PositiveDensity h C A) {y : R3} {t : ℝ} (ht : 0 < t) :
    (raw.P h y t ^ 2 - ‖raw.V h y t‖ ^ 2) / t ^ 3 =
      3 * raw.q h (raw.M h y t) y * raw.S h (raw.M h y t) y * raw.P h y t := by
  have hm : raw.M h y t ∈ Ioo 0 (raw.mass h) := ((h4 hh).1 y).2.1.mapsTo ht
  have h4u := (h4 hh).2.2.1 (raw.M h y t) hm y
  have hr : raw.r h (raw.M h y t) y = t := by
    have hmem : t ∈ {s : ℝ | 0 < s ∧ raw.M h y s = raw.M h y t} := ⟨ht, rfl⟩
    rw [h4u.1] at hmem; exact hmem.symm
  have hPpos : 0 < raw.P h y t := hr ▸ h4u.2.2.2.2.2.1
  have hPeq : raw.P h y t = 3 * t ^ 2 * sphereMean h y t := ((h3 hh).2.2.2.2.2.1 y t ht).2.2.1
  have hgrad : ∇ (raw.r h (raw.M h y t)) y = -(raw.P h y t)⁻¹ • raw.V h y t := by
    have hg := h4u.2.2.2.2.2.2.2.1.gradient
    rw [hr] at hg; exact hg
  have hnorm_grad : ‖∇ (raw.r h (raw.M h y t)) y‖ ^ 2 = ‖raw.V h y t‖ ^ 2 / raw.P h y t ^ 2 := by
    rw [hgrad, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.mpr hPpos),
      mul_pow, inv_pow, div_eq_inv_mul]
  unfold Units.q Units.S Units.sigma
  rw [ite_eq_left hm, ite_eq_right hm.1.ne', ite_eq_left hm, hr, hnorm_grad,
    show sphereMean h y t = raw.P h y t / (3 * t ^ 2) by rw [hPeq]; field_simp [ht.ne']]
  field_simp [ht.ne', hPpos.ne']

private lemma hKernel_pull_eq (h3 : L3Statement) (h4 : L4Statement) {h : R3 → ℝ} {C A : ℝ}
    (hh : PositiveDensity h C A) {y : R3} {t : ℝ} (ht : 0 < t) :
    (raw.P h y t ^ 2 - ‖raw.V h y t‖ ^ 2) / (2 * t ^ 2) =
      (9 / 2 : ℝ) * raw.hKernel h (raw.M h y t) y := by
  have hm : raw.M h y t ∈ Ioo 0 (raw.mass h) := ((h4 hh).1 y).2.1.mapsTo ht
  have h4u := (h4 hh).2.2.1 (raw.M h y t) hm y
  have hr : raw.r h (raw.M h y t) y = t := by
    have hmem : t ∈ {s : ℝ | 0 < s ∧ raw.M h y s = raw.M h y t} := ⟨ht, rfl⟩
    rw [h4u.1] at hmem; exact hmem.symm
  rw [hKernel_eq_defect h3 h4 hh hm y, hr]
  field_simp [ht.ne']

private lemma measurable_indicator_of_continuousOn_isOpen {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] {s : Set X} (hs : IsOpen s) {f : X → ℝ}
    (hf : ContinuousOn f s) : Measurable (s.indicator f) := by
  classical
  refine measurable_of_isOpen fun U hU => ?_
  have hpre : s.indicator f ⁻¹' U = (s ∩ f ⁻¹' U) ∪ if (0 : ℝ) ∈ U then sᶜ else ∅ := by
    ext x; by_cases hx : x ∈ s <;> simp [hx]
  rw [hpre]
  have hsub : IsOpen ((Subtype.val : s → X) ⁻¹' (f ⁻¹' U)) :=
    hU.preimage (continuousOn_iff_continuous_domRestrict.mp hf)
  rw [isOpen_induced_iff] at hsub
  rcases hsub with ⟨V, hV, hVeq⟩
  have hinter : s ∩ f ⁻¹' U = s ∩ V := by
    ext x
    constructor
    · rintro ⟨hxs, hxf⟩
      have : (⟨x, hxs⟩ : s) ∈ (Subtype.val : s → X) ⁻¹' V := by rw [hVeq]; exact hxf
      exact ⟨hxs, this⟩
    · rintro ⟨hxs, hxV⟩
      have : (⟨x, hxs⟩ : s) ∈ (Subtype.val : s → X) ⁻¹' (f ⁻¹' U) := by rw [← hVeq]; exact hxV
      exact ⟨hxs, this⟩
  rw [hinter]
  refine (hs.measurableSet.inter hV.measurableSet).union ?_
  split_ifs
  · exact hs.measurableSet.compl
  · exact MeasurableSet.empty

/-! ### Part A: `L9Statement` via flat-slab multiplier identity -/

private lemma top_face_tendsto_zero (h3 : L3Statement) {h : R3 → ℝ} {C A : ℝ}
    (hh : PositiveDensity h C A) {ε : ℝ} (hε : 0 < ε) {F : ℝ → ℝ}
    (hF_cont : Continuous F) (hF_mem : ∀ s, F s ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun n : ℕ =>
      ∫ y, F (raw.M h y (ε + (n : ℝ) + 1)) * raw.P h y (ε + (n : ℝ) + 1) / (ε + (n : ℝ) + 1) ^ 3 ∂dν)
      atTop (𝓝 0) := by
  let Tn (n : ℕ) : ℝ := ε + (n : ℝ) + 1
  have hTn_pos : ∀ n, 0 < Tn n := fun n => by dsimp [Tn]; positivity
  have hpt : ∀ (n : ℕ) (y : R3),
      0 ≤ F (raw.M h y (Tn n)) * raw.P h y (Tn n) / Tn n ^ 3 ∧
      F (raw.M h y (Tn n)) * raw.P h y (Tn n) / Tn n ^ 3 ≤ (3 / Tn n) * sphereMean h y (Tn n) := by
    intro n y
    have hTn := hTn_pos n
    have hPeq := ((h3 hh).2.2.2.2.2.1 y (Tn n) hTn).2.2.1
    have hsm_nn : 0 ≤ sphereMean h y (Tn n) := integral_nonneg fun ω => (hh.pos _).le
    rw [hPeq]
    refine ⟨div_nonneg (mul_nonneg (hF_mem _).1 (mul_nonneg (by positivity) hsm_nn)) (pow_nonneg hTn.le 3), ?_⟩
    rw [show F (raw.M h y (Tn n)) * (3 * Tn n ^ 2 * sphereMean h y (Tn n)) / Tn n ^ 3 =
        F (raw.M h y (Tn n)) * ((3 / Tn n) * sphereMean h y (Tn n)) by field_simp [hTn.ne']]
    exact (mul_le_mul_of_nonneg_right (hF_mem _).2 (mul_nonneg (by positivity) hsm_nn)).trans_eq (one_mul _)
  refine squeeze_zero (g := fun n => (3 / Tn n) * raw.mass h)
    (fun n => integral_nonneg fun y => (hpt n y).1) (fun n => ?_) ?_
  · have hTn := hTn_pos n
    have hsm := ((h3 hh).2.2.2.2.2.2.1 (Tn n) hTn.le).2.1
    have hMt : Continuous (fun y => raw.M h y (Tn n)) :=
      ((h3 hh).2.2.1.comp_contDiff (contDiff_id.prodMk contDiff_const) (fun _ => hTn)).continuous
    have hint : Integrable (fun y => F (raw.M h y (Tn n)) * raw.P h y (Tn n) / Tn n ^ 3) dν :=
      (hsm.1.const_mul (3 / Tn n)).mono'
        ((((hF_cont.comp hMt).mul (contDiff_P_slice h3 hh hTn).continuous).div_const _).aestronglyMeasurable)
        (ae_of_all _ fun y => by rw [Real.norm_of_nonneg (hpt n y).1]; exact (hpt n y).2)
    have hle := integral_mono hint (hsm.1.const_mul _) (fun y => (hpt n y).2)
    rwa [integral_const_mul, hsm.2] at hle
  · have h1 : Tendsto (fun n : ℕ => (3 * raw.mass h) / ((n : ℝ) + (ε + 1))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := ε + 1)))
    exact h1.congr fun n => by dsimp [Tn]; ring

private lemma deriv_B1_eq_deriv_B2_of_l7 (h3 : L3Statement) (h4 : L4Statement)
    (h4s : L4SubstitutionStatement) (h7 : L7Statement)
    {h : R3 → ℝ} {C A : ℝ} (hh : PositiveDensity h C A) :
    ∀ u ∈ Ioo (0 : ℝ) (raw.mass h), deriv (raw.B1 h) u = deriv (raw.B h) u := by
  have h7h := h7 hh
  set m := raw.mass h
  have hm_pos : 0 < m := positiveDensity_mass_pos hh
  have hdb2_m : deriv (raw.B h) m = 0 := by
    have hconst : HasDerivWithinAt (raw.B h) 0 (Ici m) m :=
      (hasDerivAt_const m (raw.B h m)).hasDerivWithinAt.congr
        (fun s hs => (h7h.2.2.2.2.2.2.2.2.2.1 s hs).2.2) rfl
    have hfull := (h7h.2.2.2.2.2.2.2.2.2.2.2.2 m hm_pos).2.2.2.2.2.2.1
    have h1 := (hfull.hasDerivWithinAt (s := Ici m)).derivWithin (uniqueDiffWithinAt_Ici m)
    have h2 := hconst.derivWithin (uniqueDiffWithinAt_Ici m)
    exact hfull.deriv.trans (h1.symm.trans h2)
  have htest : ∀ a b : ℝ, 0 < a → a < b → b < m →
      let F' : ℝ → ℝ := fun s => rampDeriv ((s - a) / (b - a)) / (b - a)
      (∫ s in Ioo a b, F' s * (deriv (raw.B1 h) s - deriv (raw.B h) s)) = 0 := by
    intro a b ha hab hbm F'
    let F : ℝ → ℝ := fun s => ramp ((s - a) / (b - a))
    have hba : 0 < b - a := sub_pos.mpr hab
    have hF_deriv : ∀ s, HasDerivAt F (F' s) s := fun s => by
      have hlin : HasDerivAt (fun x : ℝ => (x - a) / (b - a)) (1 / (b - a)) s :=
        ((hasDerivAt_id s).sub_const a).div_const (b - a)
      exact ((hasDerivAt_ramp _).comp s hlin).congr_deriv (by dsimp [F']; ring)
    have hF_cd : ContDiff ℝ 1 F := contDiff_ramp.comp (by fun_prop)
    have hF'_cont : Continuous F' := (continuous_rampDeriv.comp (by fun_prop)).div_const _
    have hF_mem : ∀ s, F s ∈ Icc (0 : ℝ) 1 := fun s => ramp_mem_Icc _
    have hF'_nn : ∀ s, 0 ≤ F' s := fun s => div_nonneg (rampDeriv_nonneg _) hba.le
    have hF'_le : ∀ s, F' s ≤ 2 / (b - a) := fun s =>
      div_le_div_of_nonneg_right (rampDeriv_le _) hba.le
    have hF_zero : ∀ s ≤ a, F s = 0 := fun s hs =>
      ramp_eq_zero (div_nonpos_of_nonpos_of_nonneg (by linarith) hba.le)
    have hF_one : ∀ s, b ≤ s → F s = 1 := fun s hs =>
      ramp_eq_one ((one_le_div hba).mpr (by linarith))
    have hF'_zero : ∀ s, s ∉ Ioo a b → F' s = 0 := fun s hs => by
      have hnot : (s - a) / (b - a) ∉ Ioo (0 : ℝ) 1 := by
        rintro ⟨h1, h2⟩
        exact hs ⟨by nlinarith [(lt_div_iff₀ hba).mp h1], by nlinarith [(div_lt_iff₀ hba).mp h2]⟩
      simp [F', rampDeriv_eq_zero hnot]
    set ε : ℝ := (a / (2 * C)) ^ (1 / 3 : ℝ)
    have hε : 0 < ε := Real.rpow_pos_of_pos (div_pos ha (mul_pos two_pos hh.cap_pos)) _
    have hM_small : ∀ y t, 0 ≤ t → t ≤ ε → raw.M h y t < a := fun y t ht0 htε => by
      have hε3 : ε ^ 3 = a / (2 * C) := by
        dsimp [ε]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos ha (mul_pos two_pos hh.cap_pos)).le]
        norm_num
      have h1 : raw.M h y t ≤ C * t ^ 3 :=
        (((h3 hh).2.2.2.2.2.2.1 t ht0).2.2 y).2.trans (min_le_left _ _)
      have h2 : C * t ^ 3 ≤ C * ε ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0 htε 3) hh.cap_pos.le
      have h3c : C * ε ^ 3 = a / 2 := by rw [hε3]; field_simp [hh.cap_pos.ne']
      linarith
    let src1 : R3 × ℝ → ℝ := fun p =>
      F' (raw.M h p.1 p.2) * (raw.P h p.1 p.2 ^ 2 - ‖raw.V h p.1 p.2‖ ^ 2) / p.2 ^ 3
    let src2 : R3 × ℝ → ℝ := fun p => F (raw.M h p.1 p.2) * raw.P h p.1 p.2 / p.2 ^ 4
    -- Flat-slab balance on ℝ³ × (ε, T]
    have hslab : ∀ T : ℝ, ε ≤ T →
        (∫ p, (src1 p - src2 p) ∂(Measure.prod dν (volume.restrict (Ioc ε T)))) =
          ∫ y, F (raw.M h y T) * raw.P h y T / T ^ 3 ∂dν := fun T hεT =>
      multiplier_slab_balance h3 hh hε hεT hF_cd hF'_cont hF_deriv hF_mem
        (by positivity) hF'_nn hF'_le fun y => hF_zero _ (hM_small y ε hε.le le_rfl).le
    -- Global integrability and evaluation of `src1` and `src2` on `raw.cylinder` via `h4s`
    let dst := (volume.restrict (Ioo 0 m)).prod dν
    have hsrc1_eq : ∀ p : R3 × ℝ, 0 < p.2 →
        src1 p = (F' (raw.M h p.1 p.2) * (3 * raw.q h (raw.M h p.1 p.2) p.1 *
          raw.S h (raw.M h p.1 p.2) p.1)) * raw.P h p.1 p.2 := fun ⟨y, t⟩ ht => by
      dsimp [src1]; rw [mul_div_assoc, qS_eq_defect h3 h4 hh ht]; ring
    have hsrc2_eq : ∀ p : R3 × ℝ, 0 < p.2 →
        src2 p = (F (raw.M h p.1 p.2) * raw.q h (raw.M h p.1 p.2) p.1 ^ 4) * raw.P h p.1 p.2 := fun ⟨y, t⟩ ht => by
      have hm_in : raw.M h y t ∈ Ioo 0 m := ((h4 hh).1 y).2.1.mapsTo ht
      have hr : raw.r h (raw.M h y t) y = t := by
        have hmem : t ∈ {s : ℝ | 0 < s ∧ raw.M h y s = raw.M h y t} := ⟨ht, rfl⟩
        rw [((h4 hh).2.2.1 (raw.M h y t) hm_in y).1] at hmem; exact hmem.symm
      have hq : raw.q h (raw.M h y t) y = t⁻¹ := by unfold Units.q; rw [ite_eq_left hm_in, hr]
      dsimp [src2]; rw [hq, inv_pow, div_eq_mul_inv]; ring
    have hθ1_meas : Measurable ((univ ×ˢ Ioi (0 : ℝ)).indicator
        (fun p : R3 × ℝ => F' (raw.M h p.1 p.2) * (3 * raw.q h (raw.M h p.1 p.2) p.1 *
          raw.S h (raw.M h p.1 p.2) p.1))) := by
      have hM_meas : Measurable (fun p : R3 × ℝ => raw.M h p.1 p.2) :=
        LiebOxford.BlueprintVerify.StoppingRadiusReduction.ballMass_measurable_prod
          (hh.smooth.continuous.measurable.const_mul (c ^ 3))
      have hq_meas : Measurable (fun p : R3 × ℝ => raw.q h (raw.M h p.1 p.2) p.1) :=
        (h4 hh).2.2.2.2.2.2.1.comp (hM_meas.prodMk measurable_fst)
      have hS_meas : Measurable (fun p : R3 × ℝ => raw.S h (raw.M h p.1 p.2) p.1) :=
        (h4 hh).2.2.2.2.2.2.2.1.comp (hM_meas.prodMk measurable_fst)
      exact ((hF'_cont.measurable.comp hM_meas).mul
        ((measurable_const.mul hq_meas).mul hS_meas)).indicator (MeasurableSet.univ.prod measurableSet_Ioi)
    have hθ2_meas : Measurable ((univ ×ˢ Ioi (0 : ℝ)).indicator
        (fun p : R3 × ℝ => F (raw.M h p.1 p.2) * raw.q h (raw.M h p.1 p.2) p.1 ^ 4)) := by
      have hM_meas : Measurable (fun p : R3 × ℝ => raw.M h p.1 p.2) :=
        LiebOxford.BlueprintVerify.StoppingRadiusReduction.ballMass_measurable_prod
          (hh.smooth.continuous.measurable.const_mul (c ^ 3))
      have hq_meas : Measurable (fun p : R3 × ℝ => raw.q h (raw.M h p.1 p.2) p.1) :=
        (h4 hh).2.2.2.2.2.2.1.comp (hM_meas.prodMk measurable_fst)
      exact ((hF_cd.continuous.measurable.comp hM_meas).mul (hq_meas.pow_const 4)).indicator
        (MeasurableSet.univ.prod measurableSet_Ioi)
    have hdb1_cont : ContinuousOn (deriv (raw.B1 h)) (Icc a b) :=
      (h7h.2.2.2.2.2.2.2.1.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).mono
        fun s hs => ha.trans_le hs.1
    have hd2b_cont : ContinuousOn (d2 (raw.B h)) (Icc a m) := by
      have hc2 := h7h.2.2.2.2.2.2.2.2.1
      have h1 : ContinuousOn (deriv (deriv (raw.B h))) (Ioi 0) :=
        (hc2.deriv_of_isOpen isOpen_Ioi (by norm_num)).continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl
      exact h1.mono fun s hs => ha.trans_le hs.1
    have hpull1_int : Integrable (fun p : ℝ × R3 =>
        F' p.1 * (3 * raw.q h p.1 p.2 * raw.S h p.1 p.2)) dst := by
      have hmeas : AEStronglyMeasurable (fun p : ℝ × R3 =>
          F' p.1 * (3 * raw.q h p.1 p.2 * raw.S h p.1 p.2)) dst :=
        ((hF'_cont.measurable.comp measurable_fst).mul
          ((measurable_const.mul (h4 hh).2.2.2.2.2.2.1).mul (h4 hh).2.2.2.2.2.2.2.1)).aestronglyMeasurable
      refine ⟨hmeas, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ⟨s, y⟩ => by
        refine mul_nonneg (hF'_nn s) (mul_nonneg (mul_nonneg (by norm_num) ?_) ((h4 hh).2.2.2.2.2.2.2.2.1 s y).1)
        unfold Units.q; split_ifs with hs
        · exact inv_nonneg.mpr ((h4 hh).2.2.1 s hs y).2.2.2.1.le
        · exact le_rfl)]
      rw [MeasureTheory.lintegral_prod _ hmeas.aemeasurable.ennreal_ofReal]
      have heval : ∀ s ∈ Ioo 0 m,
          (∫⁻ y, ENNReal.ofReal (F' s * (3 * raw.q h s y * raw.S h s y)) ∂dν) =
            ENNReal.ofReal (F' s * ((9 / 2 : ℝ) * deriv (raw.B1 h) s)) := by
        intro s hs
        have h7s := h7h.2.2.2.2.2.2.2.2.2.2.2.2 s hs.1
        have hqS_nn : ∀ y, 0 ≤ raw.q h s y * raw.S h s y := fun y =>
          mul_nonneg (by unfold Units.q; rw [ite_eq_left hs]; exact inv_nonneg.mpr ((h4 hh).2.2.1 s hs y).2.2.2.1.le)
            ((h4 hh).2.2.2.2.2.2.2.2.1 s y).1
        have hi : Integrable (fun y => F' s * (3 * raw.q h s y * raw.S h s y)) dν := by
          simpa [mul_assoc] using (h7s.2.2.1.const_mul (3 : ℝ)).const_mul (F' s)
        rw [← ofReal_integral_eq_lintegral_ofReal hi
          (ae_of_all _ fun y => mul_nonneg (hF'_nn s) (by nlinarith [hqS_nn y])),
          show (fun y => F' s * (3 * raw.q h s y * raw.S h s y)) =
            fun y => (F' s * 3) * (raw.q h s y * raw.S h s y) by funext y; ring,
          integral_const_mul, h7s.2.2.2.2.2.1.deriv]
        congr 1; ring
      rw [setLIntegral_congr_fun measurableSet_Ioo heval]
      have h1d : IntegrableOn (fun s => F' s * ((9 / 2 : ℝ) * deriv (raw.B1 h) s)) (Ioo 0 m) volume := by
        have hIab : IntegrableOn (fun s => F' s * ((9 / 2 : ℝ) * deriv (raw.B1 h) s)) (Ioo a b) volume :=
          ((hF'_cont.continuousOn.mul (continuousOn_const.mul hdb1_cont)).integrableOn_Icc).mono_set
            Ioo_subset_Icc_self
        rw [← integrable_indicator_iff measurableSet_Ioo]
        have heq : (Ioo 0 m).indicator (fun s => F' s * ((9 / 2 : ℝ) * deriv (raw.B1 h) s)) =
            (Ioo a b).indicator (fun s => F' s * ((9 / 2 : ℝ) * deriv (raw.B1 h) s)) := by
          funext s
          by_cases h1 : s ∈ Ioo a b
          · rw [indicator_of_mem h1, indicator_of_mem (show s ∈ Ioo 0 m from ⟨ha.trans h1.1, h1.2.trans hbm⟩)]
          · rw [indicator_of_notMem h1]
            by_cases h2 : s ∈ Ioo 0 m
            · rw [indicator_of_mem h2, hF'_zero s h1, zero_mul]
            · rw [indicator_of_notMem h2]
        rw [heq, integrable_indicator_iff measurableSet_Ioo]
        exact hIab
      exact (lt_of_le_of_lt (lintegral_mono fun s => by
        rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)) h1d.2)
    have hpull2_int : Integrable (fun p : ℝ × R3 => F p.1 * raw.q h p.1 p.2 ^ 4) dst := by
      have hmeas : AEStronglyMeasurable (fun p : ℝ × R3 => F p.1 * raw.q h p.1 p.2 ^ 4) dst :=
        ((hF_cd.continuous.measurable.comp measurable_fst).mul
          ((h4 hh).2.2.2.2.2.2.1.pow_const 4)).aestronglyMeasurable
      refine ⟨hmeas, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ⟨s, y⟩ =>
        mul_nonneg (hF_mem s).1 (by positivity))]
      rw [MeasureTheory.lintegral_prod _ hmeas.aemeasurable.ennreal_ofReal]
      have heval : ∀ s ∈ Ioo 0 m,
          (∫⁻ y, ENNReal.ofReal (F s * raw.q h s y ^ 4) ∂dν) =
            ENNReal.ofReal (F s * (-(9 / 2 : ℝ) * d2 (raw.B h) s)) := by
        intro s hs
        have h7s := h7h.2.2.2.2.2.2.2.2.2.2.2.2 s hs.1
        rw [← ofReal_integral_eq_lintegral_ofReal (h7s.2.2.2.2.1.const_mul (F s))
          (ae_of_all _ fun y => mul_nonneg (hF_mem s).1 (by positivity)),
          integral_const_mul]
        have hd2_eq : d2 (raw.B h) s = (-2 / 9 : ℝ) * ∫ y, raw.q h s y ^ 4 ∂dν :=
          h7s.2.2.2.2.2.2.2.1.deriv
        rw [hd2_eq]; congr 1; ring
      rw [setLIntegral_congr_fun measurableSet_Ioo heval]
      have h1d : IntegrableOn (fun s => F s * (-(9 / 2 : ℝ) * d2 (raw.B h) s)) (Ioo 0 m) volume := by
        have hIam : IntegrableOn (fun s => F s * (-(9 / 2 : ℝ) * d2 (raw.B h) s)) (Ioo a m) volume :=
          ((hF_cd.continuous.continuousOn.mul (continuousOn_const.mul hd2b_cont)).integrableOn_Icc).mono_set
            Ioo_subset_Icc_self
        rw [← integrable_indicator_iff measurableSet_Ioo]
        have heq : (Ioo 0 m).indicator (fun s => F s * (-(9 / 2 : ℝ) * d2 (raw.B h) s)) =ᵐ[volume]
            (Ioo a m).indicator (fun s => F s * (-(9 / 2 : ℝ) * d2 (raw.B h) s)) := by
          have hae : ∀ᵐ s : ℝ ∂volume, s ≠ a := by
            rw [ae_iff]; simp [measure_singleton]
          filter_upwards [hae] with s hsa
          by_cases h1 : s ∈ Ioo a m
          · rw [indicator_of_mem h1, indicator_of_mem (show s ∈ Ioo 0 m from ⟨ha.trans h1.1, h1.2⟩)]
          · rw [indicator_of_notMem h1]
            by_cases h2 : s ∈ Ioo 0 m
            · have hle : s ≤ a := le_of_not_gt fun hgt => h1 ⟨hgt, h2.2⟩
              rw [indicator_of_mem h2, hF_zero s hle, zero_mul]
            · rw [indicator_of_notMem h2]
        exact ((integrable_indicator_iff measurableSet_Ioo).mpr hIam).congr heq.symm
      exact (lt_of_le_of_lt (lintegral_mono fun s => by
        rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)) h1d.2)
    have hsub1 := ((h4s hh).2 _ hθ1_meas).2
    have hsub2 := ((h4s hh).2 _ hθ2_meas).2
    have hpull1_eq : (fun p : ℝ × R3 =>
        F' (raw.M h p.2 (raw.r h p.1 p.2)) * (3 * raw.q h (raw.M h p.2 (raw.r h p.1 p.2)) p.2 *
          raw.S h (raw.M h p.2 (raw.r h p.1 p.2)) p.2)) =ᵐ[dst]
        fun p : ℝ × R3 => F' p.1 * (3 * raw.q h p.1 p.2 * raw.S h p.1 p.2) :=
      (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)).mono fun ⟨s, y⟩ hs => by
        dsimp only; rw [((h4 hh).2.2.1 s hs y).2.2.2.2.1]
    have hpull2_eq : (fun p : ℝ × R3 =>
        F (raw.M h p.2 (raw.r h p.1 p.2)) * raw.q h (raw.M h p.2 (raw.r h p.1 p.2)) p.2 ^ 4) =ᵐ[dst]
        fun p : ℝ × R3 => F p.1 * raw.q h p.1 p.2 ^ 4 :=
      (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)).mono fun ⟨s, y⟩ hs => by
        dsimp only; rw [((h4 hh).2.2.1 s hs y).2.2.2.2.1]
    have hsrc1_int : Integrable src1 raw.cylinder :=
      (hsub1.1.mpr (hpull1_int.congr hpull1_eq.symm)).congr (ae_cylinder_pos.mono fun p hp => (hsrc1_eq p hp).symm)
    have hsrc2_int : Integrable src2 raw.cylinder :=
      (hsub2.1.mpr (hpull2_int.congr hpull2_eq.symm)).congr (ae_cylinder_pos.mono fun p hp => (hsrc2_eq p hp).symm)
    -- Pass T = ε + n + 1 → ∞ by DCT
    have hlim_zero : (∫ p, (src1 p - src2 p) ∂raw.cylinder) = 0 := by
      let Tn (n : ℕ) : ℝ := ε + (n : ℝ) + 1
      have hseq : ∀ n : ℕ, (∫ p, (univ ×ˢ Ioc ε (Tn n)).indicator (fun q => src1 q - src2 q) p ∂raw.cylinder) =
          ∫ y, F (raw.M h y (Tn n)) * raw.P h y (Tn n) / Tn n ^ 3 ∂dν := fun n => by
        have hεT : ε ≤ Tn n := by dsimp [Tn]; linarith [Nat.cast_nonneg (α := ℝ) n]
        have hind : (∫ p, (univ ×ˢ Ioc ε (Tn n)).indicator (fun q => src1 q - src2 q) p ∂raw.cylinder) =
            ∫ p, (src1 p - src2 p) ∂(Measure.prod dν (volume.restrict (Ioc ε (Tn n)))) := by
          rw [integral_indicator (MeasurableSet.univ.prod measurableSet_Ioc)]
          unfold Units.cylinder
          rw [← Measure.prod_restrict, Measure.restrict_univ,
            Measure.restrict_restrict_of_subset (s := Ioc ε (Tn n)) (t := Ioi 0) (fun t ht => hε.trans ht.1)]
        rw [hind, hslab (Tn n) hεT]
      have hLHS : Tendsto (fun n : ℕ =>
          ∫ p, (univ ×ˢ Ioc ε (Tn n)).indicator (fun q => src1 q - src2 q) p ∂raw.cylinder)
          atTop (𝓝 (∫ p, (src1 p - src2 p) ∂raw.cylinder)) := by
        refine tendsto_integral_of_dominated_convergence (fun p => ‖src1 p - src2 p‖)
          (fun n => ((hsrc1_int.sub hsrc2_int).aestronglyMeasurable).indicator
            (MeasurableSet.univ.prod measurableSet_Ioc))
          (hsrc1_int.sub hsrc2_int).norm
          (fun n => ae_of_all _ fun p => by
            by_cases hp : p ∈ univ ×ˢ Ioc ε (Tn n) <;> simp [indicator, hp]) ?_
        filter_upwards [ae_cylinder_pos] with ⟨y, t⟩ ht
        by_cases hle : t ≤ ε
        · have h0 : src1 (y, t) - src2 (y, t) = 0 := by
            have hlt : raw.M h y t < a := hM_small y t ht.le hle
            dsimp [src1, src2]
            rw [hF_zero _ hlt.le, hF'_zero _ (fun hm => not_lt_of_ge hlt.le hm.1)]; simp
          rw [h0]
          refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
          have hnot : (y, t) ∉ univ ×ˢ Ioc ε (Tn n) := fun hmem => not_lt_of_ge hle hmem.2.1
          simp [indicator, hnot]
        · push Not at hle
          obtain ⟨N, hN⟩ := exists_nat_gt t
          refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn => ?_⟩)
          have hmem : (y, t) ∈ univ ×ˢ Ioc ε (Tn n) :=
            ⟨mem_univ _, hle, by dsimp [Tn]; have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn; linarith⟩
          simp [indicator, hmem]
      have hRHS : Tendsto (fun n : ℕ => ∫ y, F (raw.M h y (Tn n)) * raw.P h y (Tn n) / Tn n ^ 3 ∂dν)
          atTop (𝓝 0) :=
        top_face_tendsto_zero h3 hh hε hF_cd.continuous hF_mem
      exact tendsto_nhds_unique (hLHS.congr hseq) hRHS
    -- Evaluate ∫ src1 and ∫ src2 via `h4s.2` and 1D IBP
    have hint1 : (∫ p, src1 p ∂raw.cylinder) = (9 / 2 : ℝ) * ∫ s in Ioo a b, F' s * deriv (raw.B1 h) s := by
      rw [integral_congr_ae (ae_cylinder_pos.mono fun p hp => hsrc1_eq p hp),
        (hsub1.2 (hsub1.1.mpr (hpull1_int.congr hpull1_eq.symm))).1,
        integral_congr_ae hpull1_eq, MeasureTheory.integral_prod _ hpull1_int]
      have hfib : ∀ s ∈ Ioo 0 m, (∫ y, F' s * (3 * raw.q h s y * raw.S h s y) ∂dν) =
          (9 / 2 : ℝ) * (F' s * deriv (raw.B1 h) s) := fun s hs => by
        rw [show (fun y => F' s * (3 * raw.q h s y * raw.S h s y)) =
            fun y => (F' s * 3) * (raw.q h s y * raw.S h s y) by funext y; ring,
          integral_const_mul, (h7h.2.2.2.2.2.2.2.2.2.2.2.2 s hs.1).2.2.2.2.2.1.deriv]
        ring
      rw [setIntegral_congr_fun measurableSet_Ioo hfib, integral_const_mul]
      congr 1
      rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (ae_of_all _ fun s => ?_)
      by_cases h1 : s ∈ Ioo a b
      · rw [indicator_of_mem h1, indicator_of_mem (show s ∈ Ioo 0 m from ⟨ha.trans h1.1, h1.2.trans hbm⟩)]
      · rw [indicator_of_notMem h1]
        by_cases h2 : s ∈ Ioo 0 m
        · rw [indicator_of_mem h2, hF'_zero s h1, zero_mul]
        · rw [indicator_of_notMem h2]
    have hint2 : (∫ p, src2 p ∂raw.cylinder) = (9 / 2 : ℝ) * ∫ s in Ioo a b, F' s * deriv (raw.B h) s := by
      rw [integral_congr_ae (ae_cylinder_pos.mono fun p hp => hsrc2_eq p hp),
        (hsub2.2 (hsub2.1.mpr (hpull2_int.congr hpull2_eq.symm))).1,
        integral_congr_ae hpull2_eq, MeasureTheory.integral_prod _ hpull2_int]
      have hfib : ∀ s ∈ Ioo 0 m, (∫ y, F s * raw.q h s y ^ 4 ∂dν) =
          -(9 / 2 : ℝ) * (F s * d2 (raw.B h) s) := fun s hs => by
        rw [integral_const_mul, show d2 (raw.B h) s = (-2 / 9 : ℝ) * ∫ y, raw.q h s y ^ 4 ∂dν from
          (h7h.2.2.2.2.2.2.2.2.2.2.2.2 s hs.1).2.2.2.2.2.2.2.1.deriv]
        ring
      rw [setIntegral_congr_fun measurableSet_Ioo hfib, integral_const_mul]
      have hred : (∫ s in Ioo 0 m, F s * d2 (raw.B h) s) = ∫ s in a..m, F s * d2 (raw.B h) s := by
        rw [intervalIntegral.integral_of_le (hab.trans hbm).le, integral_Ioc_eq_integral_Ioo,
          ← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
        refine integral_congr_ae ?_
        filter_upwards [show ∀ᵐ s : ℝ ∂volume, s ≠ a by rw [ae_iff]; simp [measure_singleton]] with s hsa
        by_cases h1 : s ∈ Ioo a m
        · rw [indicator_of_mem h1, indicator_of_mem (show s ∈ Ioo 0 m from ⟨ha.trans h1.1, h1.2⟩)]
        · rw [indicator_of_notMem h1]
          by_cases h2 : s ∈ Ioo 0 m
          · rw [indicator_of_mem h2, hF_zero s (le_of_not_gt fun hgt => h1 ⟨hgt, h2.2⟩), zero_mul]
          · rw [indicator_of_notMem h2]
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (a := a) (b := m) (u := F) (v := deriv (raw.B h)) (u' := F') (v' := d2 (raw.B h))
        (fun s _ => hF_deriv s)
        (fun s hs => by
          rw [Set.uIcc_of_le (hab.trans hbm).le] at hs
          have hhd := (h7h.2.2.2.2.2.2.2.2.2.2.2.2 s (ha.trans_le hs.1)).2.2.2.2.2.2.2.1
          unfold d2; exact hhd.deriv ▸ hhd)
        (hF'_cont.intervalIntegrable _ _)
        (hd2b_cont.intervalIntegrable_of_Icc (hab.trans hbm).le)
      rw [hF_zero a le_rfl, hdb2_m, mul_zero, zero_mul, sub_zero, zero_sub] at hibp
      have hcut : (∫ s in a..m, F' s * deriv (raw.B h) s) = ∫ s in Ioo a b, F' s * deriv (raw.B h) s := by
        rw [intervalIntegral.integral_of_le (hab.trans hbm).le, integral_Ioc_eq_integral_Ioo,
          ← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
        refine integral_congr_ae (ae_of_all _ fun s => ?_)
        by_cases h1 : s ∈ Ioo a b
        · rw [indicator_of_mem h1, indicator_of_mem (show s ∈ Ioo a m from ⟨h1.1, h1.2.trans hbm⟩)]
        · rw [indicator_of_notMem h1]
          by_cases h2 : s ∈ Ioo a m
          · rw [indicator_of_mem h2, hF'_zero s h1, zero_mul]
          · rw [indicator_of_notMem h2]
      rw [hred, hibp, hcut]; ring
    have hdiff_eq : (∫ s in Ioo a b, F' s * (deriv (raw.B1 h) s - deriv (raw.B h) s)) =
        (∫ s in Ioo a b, F' s * deriv (raw.B1 h) s) - ∫ s in Ioo a b, F' s * deriv (raw.B h) s := by
      have hi1 : IntegrableOn (fun s => F' s * deriv (raw.B1 h) s) (Ioo a b) volume :=
        (hF'_cont.continuousOn.mul hdb1_cont).integrableOn_Icc.mono_set Ioo_subset_Icc_self
      have hi2 : IntegrableOn (fun s => F' s * deriv (raw.B h) s) (Ioo a b) volume :=
        (hF'_cont.continuousOn.mul
          ((h7h.2.2.2.2.2.2.2.2.1.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)).mono
            fun s (hs : s ∈ Icc a b) => ha.trans_le hs.1)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
      rw [← integral_sub hi1 hi2]
      exact setIntegral_congr_fun measurableSet_Ioo fun s _ => by ring
    rw [integral_sub hsrc1_int hsrc2_int, hint1, hint2] at hlim_zero
    linarith
  -- Continuity contradiction on g := deriv B₁ - deriv B₂
  intro u hu
  let g : ℝ → ℝ := fun s => deriv (raw.B1 h) s - deriv (raw.B h) s
  have hg_cont : ContinuousOn g (Ioo 0 m) :=
    ((h7h.2.2.2.2.2.2.2.1.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).mono Ioo_subset_Ioi_self).sub
      ((h7h.2.2.2.2.2.2.2.2.1.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)).mono Ioo_subset_Ioi_self)
  by_contra hne
  have hg_ne : g u ≠ 0 := sub_ne_zero.mpr hne
  have hcontAt : ContinuousAt g u := hg_cont.continuousAt (Ioo_mem_nhds hu.1 hu.2)
  rcases lt_or_gt_of_ne hg_ne with hneg | hpos
  · have hev : ∀ᶠ s in 𝓝 u, g s < 0 := hcontAt.eventually (Iio_mem_nhds hneg)
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hδ_prop⟩ := hev
    set r := min (δ / 2) (min (u / 2) ((m - u) / 2))
    have hr : 0 < r := lt_min (half_pos hδ) (lt_min (half_pos hu.1) (half_pos (sub_pos.mpr hu.2)))
    have ha : 0 < u - r := by linarith [min_le_right (δ / 2) (min (u / 2) ((m - u) / 2)), min_le_left (u / 2) ((m - u) / 2)]
    have hbm : u + r < m := by linarith [min_le_right (δ / 2) (min (u / 2) ((m - u) / 2)), min_le_right (u / 2) ((m - u) / 2)]
    have h0 := htest (u - r) (u + r) ha (by linarith) hbm
    have hneg_int : (∫ s in Ioo (u - r) (u + r), (rampDeriv ((s - (u - r)) / (u + r - (u - r))) / (u + r - (u - r))) * g s) < 0 := by
      have hi : IntegrableOn (fun s => (rampDeriv ((s - (u - r)) / (u + r - (u - r))) / (u + r - (u - r))) * g s)
          (Ioo (u - r) (u + r)) volume :=
        (((continuous_rampDeriv.comp (by fun_prop)).div_const _).continuousOn.mul
          (hg_cont.mono fun s (hs : s ∈ Icc (u - r) (u + r)) => ⟨ha.trans_le hs.1, hs.2.trans_lt hbm⟩)).integrableOn_Icc.mono_set
          Ioo_subset_Icc_self
      have hneg_all : ∀ s ∈ Ioo (u - r) (u + r),
          (rampDeriv ((s - (u - r)) / (u + r - (u - r))) / (u + r - (u - r))) * g s < 0 := fun s hs => by
        have hgs : g s < 0 := hδ_prop (by
          rw [Real.dist_eq, abs_lt]
          have hrδ : r ≤ δ / 2 := min_le_left _ _
          exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)
        have hfp : 0 < rampDeriv ((s - (u - r)) / (u + r - (u - r))) / (u + r - (u - r)) :=
          div_pos (rampDeriv_pos ⟨div_pos (by linarith [hs.1]) (by linarith),
            (div_lt_one (by linarith)).mpr (by linarith [hs.2])⟩) (by linarith)
        exact mul_neg_of_pos_of_neg hfp hgs
      have hpos_neg : 0 < ∫ s in Ioo (u - r) (u + r),
          -((rampDeriv ((s - (u - r)) / (u + r - (u - r))) / (u + r - (u - r))) * g s) := by
        rw [setIntegral_pos_iff_support_of_nonneg_ae
          ((ae_restrict_mem measurableSet_Ioo).mono fun s hs => neg_nonneg.mpr (hneg_all s hs).le) hi.neg]
        have hsupp : Function.support (fun s => -((rampDeriv ((s - (u - r)) / (u + r - (u - r))) /
            (u + r - (u - r))) * g s)) ∩ Ioo (u - r) (u + r) = Ioo (u - r) (u + r) := by
          ext s; simp only [mem_inter_iff, Function.mem_support, and_iff_right_iff_imp]
          intro hs; exact (neg_pos.mpr (hneg_all s hs)).ne'
        rw [hsupp, Real.volume_Ioo]
        exact ENNReal.ofReal_pos.mpr (by linarith)
      rw [integral_neg] at hpos_neg; linarith
    linarith
  · have hev : ∀ᶠ s in 𝓝 u, 0 < g s := hcontAt.eventually (Ioi_mem_nhds hpos)
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hδ_prop⟩ := hev
    set r := min (δ / 2) (min (u / 2) ((m - u) / 2))
    have hr : 0 < r := lt_min (half_pos hδ) (lt_min (half_pos hu.1) (half_pos (sub_pos.mpr hu.2)))
    have ha : 0 < u - r := by linarith [min_le_right (δ / 2) (min (u / 2) ((m - u) / 2)), min_le_left (u / 2) ((m - u) / 2)]
    have hbm : u + r < m := by linarith [min_le_right (δ / 2) (min (u / 2) ((m - u) / 2)), min_le_right (u / 2) ((m - u) / 2)]
    have h0 := htest (u - r) (u + r) ha (by linarith) hbm
    have hpos_int : 0 < ∫ s in Ioo (u - r) (u + r),
        (rampDeriv ((s - (u - r)) / (u + r - (u - r))) / (u + r - (u - r))) * g s := by
      have hi : IntegrableOn (fun s => (rampDeriv ((s - (u - r)) / (u + r - (u - r))) / (u + r - (u - r))) * g s)
          (Ioo (u - r) (u + r)) volume :=
        (((continuous_rampDeriv.comp (by fun_prop)).div_const _).continuousOn.mul
          (hg_cont.mono fun s (hs : s ∈ Icc (u - r) (u + r)) => ⟨ha.trans_le hs.1, hs.2.trans_lt hbm⟩)).integrableOn_Icc.mono_set
          Ioo_subset_Icc_self
      have hpos_all : ∀ s ∈ Ioo (u - r) (u + r),
          0 < (rampDeriv ((s - (u - r)) / (u + r - (u - r))) / (u + r - (u - r))) * g s := fun s hs => by
        have hgs : 0 < g s := hδ_prop (by
          rw [Real.dist_eq, abs_lt]
          have hrδ : r ≤ δ / 2 := min_le_left _ _
          exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)
        have hfp : 0 < rampDeriv ((s - (u - r)) / (u + r - (u - r))) / (u + r - (u - r)) :=
          div_pos (rampDeriv_pos ⟨div_pos (by linarith [hs.1]) (by linarith),
            (div_lt_one (by linarith)).mpr (by linarith [hs.2])⟩) (by linarith)
        exact mul_pos hfp hgs
      rw [setIntegral_pos_iff_support_of_nonneg_ae
        ((ae_restrict_mem measurableSet_Ioo).mono fun s hs => (hpos_all s hs).le) hi]
      have hsupp : Function.support (fun s => (rampDeriv ((s - (u - r)) / (u + r - (u - r))) /
          (u + r - (u - r))) * g s) ∩ Ioo (u - r) (u + r) = Ioo (u - r) (u + r) := by
        ext s; simp only [mem_inter_iff, Function.mem_support, and_iff_right_iff_imp]
        intro hs; exact (hpos_all s hs).ne'
      rw [hsupp, Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (by linarith)
    linarith

/-- Proof of `L9Statement` via flat-slab divergence (no 4D graph domains or `L8`). -/
theorem l9_of (h3 : L3Statement) (h4 : L4Statement) (h4s : L4SubstitutionStatement)
    (h5 : L5Statement) (h6 : L6Statement) : L9Statement := by
  intro h C A hh
  have h7 : L7Statement := l7_of h3 h4 h5 h6
  have h7h := h7 hh
  set m := raw.mass h
  set b := raw.B h
  have hdb_eq : ∀ u ∈ Ioo 0 m, deriv (raw.B1 h) u = deriv b u :=
    deriv_B1_eq_deriv_B2_of_l7 h3 h4 h4s h7 hh
  have h91 : ∀ u : ℝ, 0 < u →
      4 * (∫ p, superMass h u p ∂raw.cylinder) = 3 * (∫ y, raw.q h u y * raw.S h u y ∂dν) := by
    intro u hu
    by_cases hum : u < m
    · have h7u := h7h.2.2.2.2.2.2.2.2.2.2.2.2 u hu
      have heq := hdb_eq u ⟨hu, hum⟩
      rw [h7u.2.2.2.2.2.1.deriv, h7u.2.2.2.2.2.2.1.deriv] at heq
      linarith
    · push Not at hum
      have hsm0 : (∫ p, superMass h u p ∂raw.cylinder) = 0 := by
        refine integral_eq_zero_of_ae (ae_cylinder_pos.mono fun p hp => ?_)
        dsimp only [Pi.zero_apply]
        unfold superMass
        have hle : raw.M h p.1 p.2 ≤ m := (((h3 hh).2.2.2.2.2.2.1 p.2 hp.le).2.2 p.1).2.trans (min_le_right _ _)
        rw [max_eq_right (by linarith), zero_div]
      have hqS0 : (∫ y, raw.q h u y * raw.S h u y ∂dν) = 0 :=
        integral_eq_zero_of_ae (ae_of_all _ fun y => by
          dsimp only [Pi.zero_apply]; rw [((h4 hh).2.2.2.2.2.1 u hum y).1, zero_mul])
      rw [hsm0, hqS0, mul_zero, mul_zero]
  have hb1_eq_b2 : EqOn (raw.B1 h) b (Ici 0) := by
    have hdiff_deriv0 : ∀ u ∈ Ioi (0 : ℝ), deriv (fun s => raw.B1 h s - b s) u = 0 := by
      intro u hu
      have h7u := h7h.2.2.2.2.2.2.2.2.2.2.2.2 u hu
      change deriv (raw.B1 h - raw.B h) u = 0
      rw [(h7u.2.2.2.2.2.1.sub h7u.2.2.2.2.2.2.1).deriv]
      linarith [h91 u hu]
    have hdiff_diff : DifferentiableOn ℝ (fun s => raw.B1 h s - b s) (Ioi 0) := fun u hu =>
      ((h7h.2.2.2.2.2.2.2.2.2.2.2.2 u hu).2.2.2.2.2.1.sub
        (h7h.2.2.2.2.2.2.2.2.2.2.2.2 u hu).2.2.2.2.2.2.1).differentiableAt.differentiableWithinAt
    have hmono : MonotoneOn (fun s => raw.B1 h s - b s) (Ioi 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ioi 0) hdiff_diff.continuousOn
        (by rw [interior_Ioi]; exact hdiff_diff)
        (fun s hs => by rw [interior_Ioi] at hs; rw [hdiff_deriv0 s hs])
    have hanti : AntitoneOn (fun s => raw.B1 h s - b s) (Ioi 0) :=
      antitoneOn_of_deriv_nonpos (convex_Ioi 0) hdiff_diff.continuousOn
        (by rw [interior_Ioi]; exact hdiff_diff)
        (fun s hs => by rw [interior_Ioi] at hs; rw [hdiff_deriv0 s hs])
    have hconst : ∀ u ∈ Ioi (0 : ℝ), ∀ v ∈ Ioi (0 : ℝ),
        raw.B1 h u - b u = raw.B1 h v - b v := fun u hu v hv => by
      rcases le_total u v with hle | hle
      · exact le_antisymm (hmono hu hv hle) (hanti hu hv hle)
      · exact le_antisymm (hanti hv hu hle) (hmono hv hu hle)
    have hcont0 : ContinuousOn (fun s => raw.B1 h s - b s) (Ici 0) :=
      h7h.2.2.2.1.sub h7h.2.2.2.2.1
    intro u hu
    rcases eq_or_lt_of_le (show 0 ≤ u from hu) with rfl | hpos
    · exact h7h.2.2.2.2.2.1.trans h7h.2.2.2.2.2.2.1.symm
    · have hlim0 : Tendsto (fun v => raw.B1 h v - b v) (𝓝[>] 0) (𝓝 0) := by
        simpa [b, h7h.2.2.2.2.2.1, h7h.2.2.2.2.2.2.1] using
          ((hcont0 0 (mem_Ici.mpr le_rfl)).mono Ioi_subset_Ici_self).tendsto
      have hlim_u : Tendsto (fun v => raw.B1 h v - b v) (𝓝[>] 0) (𝓝 (raw.B1 h u - b u)) :=
        tendsto_const_nhds.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun v hv => hconst u hpos v hv)
      linarith [tendsto_nhds_unique hlim_u hlim0]
  have hb_props : ∀ u : ℝ, 0 < u →
      Integrable (superMass h u) raw.cylinder ∧ Integrable (raw.q h u * raw.S h u) dν ∧
      4 * (∫ p, superMass h u p ∂raw.cylinder) = 3 * (∫ y, raw.q h u y * raw.S h u y ∂dν) ∧
      b u ∈ Ioc 0 (raw.power h * u ^ (2 / 3 : ℝ)) ∧
      deriv b u ∈ Icc 0 (raw.power h * u ^ (-(1 / 3) : ℝ)) ∧ d2 b u ≤ 0 := by
    have hd2_nonpos : ∀ s : ℝ, 0 < s → d2 b s ≤ 0 := fun s hs => by
      unfold d2
      rw [(h7h.2.2.2.2.2.2.2.2.2.2.2.2 s hs).2.2.2.2.2.2.2.1.deriv]
      have hnn : 0 ≤ ∫ y, raw.q h s y ^ 4 ∂dν := integral_nonneg fun y => by positivity
      linarith
    have hdb_anti : AntitoneOn (deriv b) (Ioi 0) :=
      antitoneOn_of_deriv_nonpos (convex_Ioi 0)
        (h7h.2.2.2.2.2.2.2.2.1.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num))
        (fun s hs => ((h7h.2.2.2.2.2.2.2.2.2.2.2.2 s (by rwa [interior_Ioi] at hs)).2.2.2.2.2.2.2.1).differentiableAt.differentiableWithinAt)
        (fun s hs => hd2_nonpos s (by rwa [interior_Ioi] at hs))
    intro u hu
    have h7u := h7h.2.2.2.2.2.2.2.2.2.2.2.2 u hu
    have hdb_nn : 0 ≤ deriv b u := by
      rw [h7u.2.2.2.2.2.2.1.deriv]
      refine mul_nonneg (by norm_num) (integral_nonneg_of_ae (ae_cylinder_pos.mono fun p hp => ?_))
      unfold superMass; exact div_nonneg (le_max_right _ _) (pow_nonneg hp.le 5)
    have htangent : u * deriv b u ≤ b u := by
      have hsub_le : ∀ s ∈ Ioo (0 : ℝ) u, (u - s) * deriv b u ≤ b u - b s := fun s hs => by
        have hcont : ContinuousOn (deriv b) (Icc s u) :=
          (h7h.2.2.2.2.2.2.2.2.1.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)).mono
            fun t ht => hs.1.trans_le ht.1
        have hftc : (∫ t in s..u, deriv b t) = b u - b s :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun t ht => by
              rw [uIcc_of_le hs.2.le] at ht
              have hdt := (h7h.2.2.2.2.2.2.2.2.2.2.2.2 t (hs.1.trans_le ht.1)).2.2.2.2.2.2.1
              exact hdt.deriv ▸ hdt)
            (hcont.intervalIntegrable_of_Icc hs.2.le)
        rw [← hftc]
        have hm := intervalIntegral.integral_mono_on (μ := volume) hs.2.le intervalIntegrable_const
          (hcont.intervalIntegrable_of_Icc hs.2.le) fun t ht => hdb_anti (hs.1.trans_le ht.1) hu ht.2
        simpa [intervalIntegral.integral_const, smul_eq_mul] using hm
      have hlimL : Tendsto (fun s => (u - s) * deriv b u) (𝓝[>] 0) (𝓝 (u * deriv b u)) := by
        simpa using ((tendsto_const_nhds (x := u)).sub
          ((continuous_id.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds)).mul_const (deriv b u)
      have hlimR : Tendsto (fun s => b u - b s) (𝓝[>] 0) (𝓝 (b u)) := by
        simpa [b, h7h.2.2.2.2.2.2.1] using (tendsto_const_nhds (x := b u)).sub
          ((h7h.2.2.2.2.1 0 (mem_Ici.mpr le_rfl)).mono Ioi_subset_Ici_self).tendsto
      refine le_of_tendsto_of_tendsto hlimL hlimR ?_
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hu), self_mem_nhdsWithin] with s hsu hs0
      exact hsub_le s ⟨hs0, hsu⟩
    have hdb_le : deriv b u ≤ raw.power h * u ^ (-(1 / 3) : ℝ) := by
      have hle1 : u * deriv b u ≤ raw.power h * u ^ (2 / 3 : ℝ) := htangent.trans h7u.2.2.2.2.2.2.2.2.2
      rw [← le_div_iff₀' hu] at hle1
      refine hle1.trans_eq ?_
      rw [mul_div_assoc]; congr 1; rw [← Real.rpow_sub_one hu.ne']; norm_num
    exact ⟨h7u.2.2.2.1, h7u.2.2.1, h91 u hu, ⟨h7u.2.2.2.2.2.2.2.2.1, h7u.2.2.2.2.2.2.2.2.2⟩,
      ⟨hdb_nn, hdb_le⟩, hd2_nonpos u hu⟩
  exact ⟨hb1_eq_b2, h7h.2.2.2.2.2.2.2.2.1, hb_props⟩

/-! ### Part B: `L10Statement` via flat-slab wave energy + Fatou's lemma -/

private lemma hKernel_continuousOn (h3 : L3Statement) (h4 : L4Statement)
    {h : R3 → ℝ} {C A : ℝ} (hh : PositiveDensity h C A) :
    ContinuousOn (fun p : ℝ × R3 => raw.hKernel h p.1 p.2) (Ioo 0 (raw.mass h) ×ˢ univ) := by
  have hr_cont : ContinuousOn (fun p : ℝ × R3 => raw.r h p.1 p.2) (Ioo 0 (raw.mass h) ×ˢ univ) :=
    ((h4 hh).2.1.mono fun p (hp : p ∈ Ioo 0 (raw.mass h) ×ˢ univ) => hp.1).continuousOn
  have hP_pos_cont : ContinuousOn (fun q : R3 × ℝ => raw.P h q.1 q.2) (univ ×ˢ Ioi 0) :=
    (((continuous_const.mul (continuous_snd.pow 2)).mul (h3 hh).1.continuous).continuousOn).congr
      fun q (hq : q ∈ univ ×ˢ Ioi 0) => ((h3 hh).2.2.2.2.2.1 q.1 q.2 hq.2).2.2.1
  have hV_pos_cont : ContinuousOn (fun q : R3 × ℝ => raw.V h q.1 q.2) (univ ×ˢ Ioi 0) :=
    (((continuous_const.mul (continuous_snd.pow 2)).smul (h3 hh).2.1.continuous).continuousOn).congr
      fun q (hq : q ∈ univ ×ˢ Ioi 0) => ((h3 hh).2.2.2.2.2.1 q.1 q.2 hq.2).2.2.2.1
  have hmap : MapsTo (fun p : ℝ × R3 => (p.2, raw.r h p.1 p.2)) (Ioo 0 (raw.mass h) ×ˢ univ) (univ ×ˢ Ioi 0) :=
    fun p hp => ⟨mem_univ _, ((h4 hh).2.2.1 p.1 hp.1 p.2).2.2.2.1⟩
  have hP_comp := hP_pos_cont.comp (continuousOn_snd.prodMk hr_cont) hmap
  have hV_comp := hV_pos_cont.comp (continuousOn_snd.prodMk hr_cont) hmap
  refine (((hP_comp.pow 2).sub (hV_comp.norm.pow 2)).div
    ((continuousOn_const (c := (9 : ℝ))).mul (hr_cont.pow 2)) fun p (hp : p ∈ Ioo 0 (raw.mass h) ×ˢ univ) =>
      mul_ne_zero (by norm_num : (9 : ℝ) ≠ 0) (pow_ne_zero 2 ((h4 hh).2.2.1 p.1 hp.1 p.2).2.2.2.1.ne')).congr ?_
  intro p hp
  exact hKernel_eq_defect h3 h4 hh hp.1 p.2

private lemma l10_mollified_bound (h3 : L3Statement) (h4 : L4Statement)
    (h4s : L4SubstitutionStatement) (h5 : L5Statement) (h6 : L6Statement)
    {h : R3 → ℝ} {C A : ℝ} (hh : PositiveDensity h C A)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hbm : b < raw.mass h) :
    let Φ : ℝ → ℝ := fun s => rampDeriv ((s - a) / (b - a)) / (b - a)
    (∫⁻ y, (∫⁻ s in Ioo 0 (raw.mass h), ENNReal.ofReal (Φ s * raw.hKernel h s y)) ∂dν) ≤
      ENNReal.ofReal (∫ s in Ioo a b, Φ s * raw.B h s) := by
  intro Φ
  have h7 : L7Statement := l7_of h3 h4 h5 h6
  have h7h := h7 hh
  have h9 := l9_of h3 h4 h4s h5 h6 hh
  set m := raw.mass h
  have hm_pos : 0 < m := positiveDensity_mass_pos hh
  have hC_pos : 0 < C := hh.cap_pos
  have hkernel_nn : ∀ u ∈ Ioo 0 m, ∀ y, 0 ≤ raw.hKernel h u y := fun u hu y => by
    unfold Units.hKernel
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      ((h4 hh).2.2.1 u hu y).2.2.2.2.2.2.2.2.2.2.1.le
  have hkernel_cont := hKernel_continuousOn h3 h4 hh
  let Ψ : ℝ → ℝ := fun s => 1 - ramp ((s - a) / (b - a))
  have hba : 0 < b - a := sub_pos.mpr hab
  have hΨ_deriv : ∀ s, HasDerivAt Ψ (-Φ s) s := fun s => by
    have hlin : HasDerivAt (fun x : ℝ => (x - a) / (b - a)) (1 / (b - a)) s :=
      ((hasDerivAt_id s).sub_const a).div_const (b - a)
    exact ((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_ramp _).comp s hlin)).congr_deriv (by
      dsimp [Φ]; ring)
  have hΨ_cd : ContDiff ℝ 1 Ψ := contDiff_const.sub (contDiff_ramp.comp (by fun_prop))
  have hΦ_cont : Continuous Φ := (continuous_rampDeriv.comp (by fun_prop)).div_const _
  have hΨ_mem : ∀ s, Ψ s ∈ Icc (0 : ℝ) 1 := fun s => by
    have h := ramp_mem_Icc ((s - a) / (b - a)); exact ⟨by linarith [h.2], by linarith [h.1]⟩
  have hΦ_nn : ∀ s, 0 ≤ Φ s := fun s => div_nonneg (rampDeriv_nonneg _) hba.le
  have hΦ_le : ∀ s, Φ s ≤ 2 / (b - a) := fun s => div_le_div_of_nonneg_right (rampDeriv_le _) hba.le
  have hΨ_one : ∀ s ≤ a, Ψ s = 1 := fun s hs => by
    dsimp [Ψ]; rw [ramp_eq_zero (div_nonpos_of_nonpos_of_nonneg (by linarith) hba.le), sub_zero]
  have hΨ_zero : ∀ s, b ≤ s → Ψ s = 0 := fun s hs => by
    dsimp [Ψ]; rw [ramp_eq_one ((one_le_div hba).mpr (by linarith)), sub_self]
  have hΦ_zero : ∀ s, s ∉ Ioo a b → Φ s = 0 := fun s hs => by
    have hnot : (s - a) / (b - a) ∉ Ioo (0 : ℝ) 1 := by
      rintro ⟨h1, h2⟩
      exact hs ⟨by nlinarith [(lt_div_iff₀ hba).mp h1], by nlinarith [(div_lt_iff₀ hba).mp h2]⟩
    simp [Φ, rampDeriv_eq_zero hnot]
  -- Step 1: 1D upper bound ∫⁻_{Ioo 0 m} Ψ(s) * (9/2) * B'(s) ≤ ofReal((9/2) * ∫_a^b Φ B)
  have hRHS_1d : (∫⁻ s in Ioo 0 m, ENNReal.ofReal (Ψ s * ((9 / 2 : ℝ) * deriv (raw.B h) s))) ≤
      ENNReal.ofReal ((9 / 2 : ℝ) * ∫ s in Ioo a b, Φ s * raw.B h s) := by
    have hB_cont : ContinuousOn (raw.B h) (Icc a b) :=
      h7h.2.2.2.2.1.mono fun s hs => ha.le.trans hs.1
    have hdb_cont_on : ∀ η : ℝ, 0 < η → ContinuousOn (deriv (raw.B h)) (Icc η b) := fun η hη =>
      (h9.2.1.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)).mono fun s hs => hη.trans_le hs.1
    have hcut : ∀ η : ℝ, 0 < η → η < a →
        (∫ s in Ioo η b, Ψ s * deriv (raw.B h) s) ≤ ∫ s in Ioo a b, Φ s * raw.B h s := by
      intro η hη hηa
      have hdb_i1 : IntegrableOn (deriv (raw.B h)) (Ioo η a) volume :=
        ((hdb_cont_on η hη).mono (Icc_subset_Icc le_rfl hab.le)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
      have hdb_i2 : IntegrableOn (fun s => Ψ s * deriv (raw.B h) s) (Ioo a b) volume :=
        (hΨ_cd.continuous.continuousOn.mul ((hdb_cont_on η hη).mono (Icc_subset_Icc hηa.le le_rfl))).integrableOn_Icc.mono_set
          Ioo_subset_Icc_self
      have hsplit : (∫ s in Ioo η b, Ψ s * deriv (raw.B h) s) =
          (∫ s in Ioo η a, deriv (raw.B h) s) + ∫ s in Ioo a b, Ψ s * deriv (raw.B h) s := by
        have hunion : Ioo η a ∪ Ioo a b =ᵐ[volume] Ioo η b := by
          have hsub : Ioo η a ∪ Ioo a b ⊆ Ioo η b :=
            union_subset (Ioo_subset_Ioo_right hab.le) (Ioo_subset_Ioo_left hηa.le)
          have hdiff : Ioo η b \ (Ioo η a ∪ Ioo a b) ⊆ {a} := fun x ⟨hx, hnot⟩ => by
            rw [mem_singleton_iff]; by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact hnot (Or.inl ⟨hx.1, hlt⟩)
            · exact hnot (Or.inr ⟨hgt, hx.2⟩)
          exact (ae_eq_set (μ := volume)).mpr
            ⟨measure_mono_null (Set.sdiff_eq_empty.mpr hsub).subset (by simp),
              measure_mono_null hdiff (measure_singleton a)⟩
        rw [← setIntegral_congr_set hunion, setIntegral_union
          (disjoint_left.mpr fun _ (h1 : _ ∈ Ioo η a) (h2 : _ ∈ Ioo a b) => not_lt_of_gt h1.2 h2.1) measurableSet_Ioo
          (hdb_i1.congr_fun (fun s hs => by rw [hΨ_one s hs.2.le, one_mul]) measurableSet_Ioo) hdb_i2]
        congr 1
        exact setIntegral_congr_fun measurableSet_Ioo fun s hs => by rw [hΨ_one s hs.2.le, one_mul]
      have hftc1 : (∫ s in Ioo η a, deriv (raw.B h) s) = raw.B h a - raw.B h η := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hηa.le]
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s hs => by
            rw [Set.uIcc_of_le hηa.le] at hs
            have hdt := (h7h.2.2.2.2.2.2.2.2.2.2.2.2 s (hη.trans_le hs.1)).2.2.2.2.2.2.1
            exact hdt.deriv ▸ hdt)
          (((hdb_cont_on η hη).mono (Icc_subset_Icc le_rfl hab.le)).intervalIntegrable_of_Icc hηa.le)
      have hibp : (∫ s in Ioo a b, Ψ s * deriv (raw.B h) s) =
          -raw.B h a + ∫ s in Ioo a b, Φ s * raw.B h s := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le]
        have h_ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
          (a := a) (b := b) (u := Ψ) (v := raw.B h) (u' := fun s => -Φ s) (v' := deriv (raw.B h))
          (fun s _ => hΨ_deriv s)
          (fun s hs => by
            rw [Set.uIcc_of_le hab.le] at hs
            have hdt := (h7h.2.2.2.2.2.2.2.2.2.2.2.2 s (ha.trans_le hs.1)).2.2.2.2.2.2.1
            exact hdt.deriv ▸ hdt)
          (hΦ_cont.neg.intervalIntegrable a b)
          (((hdb_cont_on η hη).mono (Icc_subset_Icc hηa.le le_rfl)).intervalIntegrable_of_Icc hab.le)
        rw [hΨ_zero b le_rfl, hΨ_one a le_rfl, zero_mul, one_mul, zero_sub] at h_ibp
        rw [h_ibp, show (∫ s in a..b, (-Φ s) * raw.B h s) = -(∫ s in Ioo a b, Φ s * raw.B h s) by
          rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo, ← integral_neg]
          exact setIntegral_congr_fun measurableSet_Ioo fun s _ => by ring]
        ring
      have hBη_pos : 0 < raw.B h η := (h9.2.2 η hη).2.2.2.1.1
      linarith
    -- Let η_k = a / (k + 2) → 0+ via Fatou
    let g : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (Ψ s * ((9 / 2 : ℝ) * deriv (raw.B h) s))
    let fn (k : ℕ) : ℝ → ℝ≥0∞ := (Ioo (a / ((k : ℝ) + 2)) b).indicator g
    have hmeas_g : Measurable ((Ioo 0 m).indicator g) := by
      have hcont : ContinuousOn (fun s => Ψ s * ((9 / 2 : ℝ) * deriv (raw.B h) s)) (Ioo 0 m) :=
        hΨ_cd.continuous.continuousOn.mul (continuousOn_const.mul
          ((h9.2.1.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)).mono Ioo_subset_Ioi_self))
      have heq : (Ioo 0 m).indicator g =
          fun s => ENNReal.ofReal ((Ioo 0 m).indicator (fun s => Ψ s * ((9 / 2 : ℝ) * deriv (raw.B h) s)) s) := by
        funext s; by_cases hs : s ∈ Ioo 0 m <;> simp [indicator, g, hs]
      rw [heq]
      exact (measurable_indicator_of_continuousOn_isOpen isOpen_Ioo hcont).ennreal_ofReal
    have hpt : ∀ s ∈ Ioo 0 m, g s ≤ liminf (fun k => fn k s) atTop := fun s hs => by
      by_cases hsb : s < b
      · obtain ⟨N, hN⟩ := exists_nat_gt (a / s)
        refine le_liminf_of_le (by isBoundedDefault) (eventually_atTop.mpr ⟨N, fun k hk => ?_⟩)
        have hlt : a / ((k : ℝ) + 2) < s := by
          have hkpos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
          rw [div_lt_iff₀ hkpos]
          have h1 : a / s < (k : ℝ) + 2 := lt_of_lt_of_le hN (by exact_mod_cast (by omega : N ≤ k + 2))
          have h2 := (div_lt_iff₀ hs.1).mp h1
          linarith
        simp [fn, indicator_of_mem (show s ∈ Ioo (a / ((k : ℝ) + 2)) b from ⟨hlt, hsb⟩)]
      · push Not at hsb
        have hg0 : g s = 0 := by simp [g, hΨ_zero s hsb]
        rw [hg0]; exact bot_le
    have hbound_k : ∀ k : ℕ, (∫⁻ s in Ioo 0 m, fn k s) ≤
        ENNReal.ofReal ((9 / 2 : ℝ) * ∫ s in Ioo a b, Φ s * raw.B h s) := fun k => by
      set η := a / ((k : ℝ) + 2)
      have hη : 0 < η := div_pos ha (by positivity)
      have hηa : η < a := (div_lt_iff₀ (by positivity)).mpr (by nlinarith)
      have hsub : Ioo η b ⊆ Ioo 0 m := Ioo_subset_Ioo hη.le hbm.le
      rw [setLIntegral_indicator measurableSet_Ioo, inter_eq_left.mpr hsub]
      have hi : IntegrableOn (fun s => Ψ s * ((9 / 2 : ℝ) * deriv (raw.B h) s)) (Ioo η b) volume :=
        (hΨ_cd.continuous.continuousOn.mul (continuousOn_const.mul (hdb_cont_on η hη))).integrableOn_Icc.mono_set
          Ioo_subset_Icc_self
      rw [← ofReal_integral_eq_lintegral_ofReal hi ((ae_restrict_mem measurableSet_Ioo).mono fun s hs =>
        mul_nonneg (hΨ_mem s).1 (mul_nonneg (by norm_num) (h9.2.2 s (hη.trans hs.1)).2.2.2.2.1.1))]
      refine ENNReal.ofReal_le_ofReal ?_
      have hpull : (∫ s in Ioo η b, Ψ s * ((9 / 2 : ℝ) * deriv (raw.B h) s)) =
          (9 / 2 : ℝ) * ∫ s in Ioo η b, Ψ s * deriv (raw.B h) s := by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioo fun s _ => by ring
      rw [hpull]
      exact mul_le_mul_of_nonneg_left (hcut η hη hηa) (by norm_num)
    calc (∫⁻ s in Ioo 0 m, g s)
        ≤ ∫⁻ s in Ioo 0 m, liminf (fun k => fn k s) atTop :=
          setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ hpt)
      _ ≤ liminf (fun k => ∫⁻ s in Ioo 0 m, fn k s) atTop := by
          refine lintegral_liminf_le' fun k => ?_
          exact (hmeas_g.aemeasurable.congr
            ((ae_restrict_mem measurableSet_Ioo).mono fun s hs => by simp [indicator, hs])).indicator
            measurableSet_Ioo
      _ ≤ ENNReal.ofReal ((9 / 2 : ℝ) * ∫ s in Ioo a b, Φ s * raw.B h s) :=
          liminf_le_of_frequently_le' (Eventually.of_forall hbound_k).frequently
  -- Step 2: Flat-slab wave energy inequality on ℝ³ × (ε, T]
  have hwave_slab : ∀ ε T : ℝ, 0 < ε → ε < T →
      (∫⁻ p in univ ×ˢ Ioc ε T,
          ENNReal.ofReal (Φ (raw.M h p.1 p.2) * ((9 / 2 : ℝ) * raw.hKernel h (raw.M h p.1 p.2) p.1) *
            raw.P h p.1 p.2) ∂raw.cylinder) ≤
        ENNReal.ofReal ((9 / 2 : ℝ) * (∫ s in Ioo a b, Φ s * raw.B h s) + 9 * ε ^ 2 * C * m) := by
    intro ε T hε hεT
    let μ := Measure.prod dν (volume.restrict (Ioc ε T))
    let srcL : R3 × ℝ → ℝ := fun p =>
      Φ (raw.M h p.1 p.2) * raw.P h p.1 p.2 * (raw.P h p.1 p.2 ^ 2 - ‖raw.V h p.1 p.2‖ ^ 2) / (2 * p.2 ^ 2)
    let srcR : R3 × ℝ → ℝ := fun p =>
      Ψ (raw.M h p.1 p.2) * (raw.P h p.1 p.2 ^ 2 - ‖raw.V h p.1 p.2‖ ^ 2) / p.2 ^ 3
    obtain ⟨hsrcL_int, hsrcR_int, hreal_le⟩ :=
      wave_slab_flat_identity h3 hh hε hεT hΨ_cd hΦ_cont hΨ_deriv hΨ_mem (by positivity) hΦ_nn hΦ_le
    have hμ_eq : raw.cylinder.restrict (univ ×ˢ Ioc ε T) = μ := by
      unfold Units.cylinder
      rw [← Measure.prod_restrict, Measure.restrict_univ,
        Measure.restrict_restrict_of_subset (s := Ioc ε T) (t := Ioi 0) (fun t ht => hε.trans ht.1)]
    have hsub_ae : ∀ᵐ p : R3 × ℝ ∂μ, p ∈ univ ×ˢ Ioc ε T :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc) |>.mono fun p hp =>
        ⟨mem_univ _, hp⟩
    -- Lift to ENNReal and bound ∫ srcR ∂μ by hRHS_1d via h4s.1
    have hsrcR_le_full : ENNReal.ofReal (∫ p, srcR p ∂μ) ≤
        ENNReal.ofReal ((9 / 2 : ℝ) * ∫ s in Ioo a b, Φ s * raw.B h s) := by
      rw [ofReal_integral_eq_lintegral_ofReal hsrcR_int (hsub_ae.mono fun p hp => by
        have ht0 := hε.trans hp.2.1
        have hlt := ((h3 hh).2.2.2.2.2.1 p.1 p.2 ht0).2.2.2.2.1
        exact div_nonneg (mul_nonneg (hΨ_mem _).1 (by nlinarith [norm_nonneg (raw.V h p.1 p.2)]))
          (pow_nonneg ht0.le 3))]
      change (∫⁻ p, ENNReal.ofReal (srcR p) ∂μ) ≤ _
      rw [← hμ_eq]
      calc (∫⁻ p in univ ×ˢ Ioc ε T, ENNReal.ofReal (srcR p) ∂raw.cylinder)
          ≤ ∫⁻ p, ENNReal.ofReal (srcR p) ∂raw.cylinder := setLIntegral_le_lintegral _ _
        _ = ∫⁻ p, ENNReal.ofReal (Ψ (raw.M h p.1 p.2) * (3 * raw.q h (raw.M h p.1 p.2) p.1 *
              raw.S h (raw.M h p.1 p.2) p.1)) * ENNReal.ofReal (raw.P h p.1 p.2) ∂raw.cylinder := by
            refine lintegral_congr_ae (ae_cylinder_pos.mono fun ⟨y, t⟩ ht => ?_)
            have hPnn : 0 ≤ raw.P h y t := (norm_nonneg _).trans ((h3 hh).2.2.2.2.2.1 y t ht).2.2.2.2.1.le
            dsimp [srcR]
            rw [mul_div_assoc, qS_eq_defect h3 h4 hh ht, ← mul_assoc, ENNReal.ofReal_mul (by
              refine mul_nonneg (hΨ_mem _).1 (mul_nonneg (mul_nonneg (by norm_num) ?_)
                ((h4 hh).2.2.2.2.2.2.2.2.1 _ y).1)
              unfold Units.q; split_ifs with hm_in
              · exact inv_nonneg.mpr ((h4 hh).2.2.1 _ hm_in y).2.2.2.1.le
              · exact le_rfl)]
        _ = ∫⁻ s in Ioo 0 m, ENNReal.ofReal (Ψ s * ((9 / 2 : ℝ) * deriv (raw.B h) s)) := by
            have hM_meas : Measurable (fun p : R3 × ℝ => raw.M h p.1 p.2) :=
              LiebOxford.BlueprintVerify.StoppingRadiusReduction.ballMass_measurable_prod
                (hh.smooth.continuous.measurable.const_mul (c ^ 3))
            have hθ_meas : Measurable ((univ ×ˢ Ioi (0 : ℝ)).indicator (fun p : R3 × ℝ =>
                ENNReal.ofReal (Ψ (raw.M h p.1 p.2) * (3 * raw.q h (raw.M h p.1 p.2) p.1 *
                  raw.S h (raw.M h p.1 p.2) p.1)))) :=
              (((hΨ_cd.continuous.measurable.comp hM_meas).mul
                ((measurable_const.mul ((h4 hh).2.2.2.2.2.2.1.comp (hM_meas.prodMk measurable_fst))).mul
                  ((h4 hh).2.2.2.2.2.2.2.1.comp (hM_meas.prodMk measurable_fst)))).ennreal_ofReal).indicator
                (MeasurableSet.univ.prod measurableSet_Ioi)
            rw [((h4s hh).1 _ hθ_meas).2.2]
            have hpull_ae : (fun p : ℝ × R3 => ENNReal.ofReal (Ψ (raw.M h p.2 (raw.r h p.1 p.2)) *
                (3 * raw.q h (raw.M h p.2 (raw.r h p.1 p.2)) p.2 *
                  raw.S h (raw.M h p.2 (raw.r h p.1 p.2)) p.2))) =ᵐ[Measure.prod (volume.restrict (Ioo 0 m)) dν]
                fun p : ℝ × R3 => ENNReal.ofReal (Ψ p.1 * (3 * raw.q h p.1 p.2 * raw.S h p.1 p.2)) :=
              (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)).mono fun ⟨s, y⟩ hs => by
                dsimp only; rw [((h4 hh).2.2.1 s hs y).2.2.2.2.1]
            have hmeas_p : Measurable (fun p : ℝ × R3 =>
                ENNReal.ofReal (Ψ p.1 * (3 * raw.q h p.1 p.2 * raw.S h p.1 p.2))) :=
              ((hΨ_cd.continuous.measurable.comp measurable_fst).mul
                ((measurable_const.mul (h4 hh).2.2.2.2.2.2.1).mul (h4 hh).2.2.2.2.2.2.2.1)).ennreal_ofReal
            rw [lintegral_congr_ae hpull_ae, MeasureTheory.lintegral_prod _ hmeas_p.aemeasurable]
            refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
            have h7s := h7h.2.2.2.2.2.2.2.2.2.2.2.2 s hs.1
            have hi : Integrable (fun y => Ψ s * (3 * raw.q h s y * raw.S h s y)) dν := by
              simpa [mul_assoc] using (h7s.2.2.1.const_mul (3 : ℝ)).const_mul (Ψ s)
            rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun y =>
              mul_nonneg (hΨ_mem s).1 (mul_nonneg (mul_nonneg (by norm_num) (by
                unfold Units.q; rw [ite_eq_left hs]; exact inv_nonneg.mpr ((h4 hh).2.2.1 s hs y).2.2.2.1.le))
                ((h4 hh).2.2.2.2.2.2.2.2.1 s y).1)),
              show (fun y => Ψ s * (3 * raw.q h s y * raw.S h s y)) =
                fun y => (Ψ s * 3) * (raw.q h s y * raw.S h s y) by funext y; ring,
              integral_const_mul, mul_assoc,
              show (3 : ℝ) * ∫ y, raw.q h s y * raw.S h s y ∂dν =
                4 * ∫ p, superMass h s p ∂raw.cylinder from (h9.2.2 s hs.1).2.2.1.symm,
              show (∫ p, superMass h s p ∂raw.cylinder) = (9 / 8 : ℝ) * deriv (raw.B h) s by
                rw [h7s.2.2.2.2.2.2.1.deriv]; ring]
            congr 1; ring
        _ ≤ ENNReal.ofReal ((9 / 2 : ℝ) * ∫ s in Ioo a b, Φ s * raw.B h s) := hRHS_1d
    have hsrcL_eq : ∀ᵐ p : R3 × ℝ ∂μ,
        ENNReal.ofReal (Φ (raw.M h p.1 p.2) * ((9 / 2 : ℝ) * raw.hKernel h (raw.M h p.1 p.2) p.1) *
          raw.P h p.1 p.2) = ENNReal.ofReal (srcL p) :=
      hsub_ae.mono fun ⟨y, t⟩ hp => by
        dsimp [srcL]
        rw [← hKernel_pull_eq h3 h4 hh (hε.trans hp.2.1)]
        congr 1; ring
    rw [hμ_eq, lintegral_congr_ae hsrcL_eq,
      ← ofReal_integral_eq_lintegral_ofReal hsrcL_int (hsub_ae.mono fun p hp => by
        have ht0 := hε.trans hp.2.1
        have hlt := ((h3 hh).2.2.2.2.2.1 p.1 p.2 ht0).2.2.2.2.1
        exact div_nonneg (mul_nonneg (mul_nonneg (hΦ_nn _) ((norm_nonneg _).trans hlt.le))
          (by nlinarith [norm_nonneg (raw.V h p.1 p.2)])) (by positivity))]
    calc ENNReal.ofReal (∫ p, srcL p ∂μ)
        ≤ ENNReal.ofReal ((∫ p, srcR p ∂μ) + 9 * ε ^ 2 * C * m) := ENNReal.ofReal_le_ofReal hreal_le
      _ = ENNReal.ofReal (∫ p, srcR p ∂μ) + ENNReal.ofReal (9 * ε ^ 2 * C * m) :=
          ENNReal.ofReal_add (integral_nonneg_of_ae (hsub_ae.mono fun p hp => by
            have ht0 := hε.trans hp.2.1
            have hlt := ((h3 hh).2.2.2.2.2.1 p.1 p.2 ht0).2.2.2.2.1
            exact div_nonneg (mul_nonneg (hΨ_mem _).1 (by nlinarith [norm_nonneg (raw.V h p.1 p.2)]))
              (pow_nonneg ht0.le 3))) (by positivity)
      _ ≤ ENNReal.ofReal ((9 / 2 : ℝ) * ∫ s in Ioo a b, Φ s * raw.B h s) + ENNReal.ofReal (9 * ε ^ 2 * C * m) :=
          add_le_add hsrcR_le_full le_rfl
      _ = ENNReal.ofReal ((9 / 2 : ℝ) * (∫ s in Ioo a b, Φ s * raw.B h s) + 9 * ε ^ 2 * C * m) :=
          (ENNReal.ofReal_add (mul_nonneg (by norm_num) (setIntegral_nonneg measurableSet_Ioo fun s hs =>
            mul_nonneg (hΦ_nn s) (h9.2.2 s (ha.trans hs.1)).2.2.2.1.1.le)) (by positivity)).symm
  -- Step 3: Let ε_k = 1/(k+2), T_k = k+2 → ∞ by Fatou, apply h4s.1 and Tonelli
  let F : R3 × ℝ → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (Φ (raw.M h p.1 p.2) * ((9 / 2 : ℝ) * raw.hKernel h (raw.M h p.1 p.2) p.1) *
      raw.P h p.1 p.2)
  have hM_meas : Measurable (fun p : R3 × ℝ => raw.M h p.1 p.2) :=
    LiebOxford.BlueprintVerify.StoppingRadiusReduction.ballMass_measurable_prod
      (hh.smooth.continuous.measurable.const_mul (c ^ 3))
  have hhK_meas : Measurable ((Ioo 0 m ×ˢ univ).indicator (fun p : ℝ × R3 => raw.hKernel h p.1 p.2)) :=
    measurable_indicator_of_continuousOn_isOpen (isOpen_Ioo.prod isOpen_univ) hkernel_cont
  have hF_meas : AEMeasurable F raw.cylinder := by
    have h1a : Measurable (fun p : R3 × ℝ => Φ (raw.M h p.1 p.2)) := hΦ_cont.measurable.comp hM_meas
    have h1b : Measurable (fun p : R3 × ℝ => (9 / 2 : ℝ) *
        ((Ioo 0 m ×ˢ univ).indicator (fun q : ℝ × R3 => raw.hKernel h q.1 q.2) (raw.M h p.1 p.2, p.1))) :=
      measurable_const.mul (hhK_meas.comp (hM_meas.prodMk measurable_fst))
    have h1c : Measurable (fun p : R3 × ℝ => 3 * p.2 ^ 2 * sphereMean h p.1 p.2) :=
      (measurable_const.mul (measurable_snd.pow_const 2)).mul (h3 hh).1.continuous.measurable
    have h1 : Measurable (fun p : R3 × ℝ =>
        ENNReal.ofReal (Φ (raw.M h p.1 p.2) * ((9 / 2 : ℝ) *
          ((Ioo 0 m ×ˢ univ).indicator (fun q : ℝ × R3 => raw.hKernel h q.1 q.2) (raw.M h p.1 p.2, p.1))) *
          (3 * p.2 ^ 2 * sphereMean h p.1 p.2))) :=
      ((h1a.mul h1b).mul h1c).ennreal_ofReal
    refine h1.aemeasurable.congr (ae_cylinder_pos.mono fun ⟨y, t⟩ ht => ?_)
    have hm_in : raw.M h y t ∈ Ioo 0 m := ((h4 hh).1 y).2.1.mapsTo ht
    simp [F, indicator_of_mem (show (raw.M h y t, y) ∈ Ioo 0 m ×ˢ univ from ⟨hm_in, mem_univ _⟩),
      ((h3 hh).2.2.2.2.2.1 y t ht).2.2.1]
  have hfull_le : (∫⁻ p, F p ∂raw.cylinder) ≤
      ENNReal.ofReal ((9 / 2 : ℝ) * ∫ s in Ioo a b, Φ s * raw.B h s) := by
    let fk (k : ℕ) : R3 × ℝ → ℝ≥0∞ := (univ ×ˢ Ioc (((k : ℝ) + 2)⁻¹) ((k : ℝ) + 2)).indicator F
    have hpt : ∀ᵐ p : R3 × ℝ ∂raw.cylinder, F p ≤ liminf (fun k => fk k p) atTop :=
      ae_cylinder_pos.mono fun ⟨y, t⟩ ht => by
        obtain ⟨N1, hN1⟩ := exists_nat_gt t⁻¹
        obtain ⟨N2, hN2⟩ := exists_nat_gt t
        refine le_liminf_of_le (by isBoundedDefault) (eventually_atTop.mpr ⟨max N1 N2, fun k hk => ?_⟩)
        have h1 : ((k : ℝ) + 2)⁻¹ < t := by
          have hlt : t⁻¹ < (k : ℝ) + 2 := lt_of_lt_of_le hN1 (by
            have : (N1 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr ((le_max_left _ _).trans hk); linarith)
          exact (inv_lt_comm₀ ht (by positivity)).mp hlt
        have h2 : t ≤ (k : ℝ) + 2 := by
          have : (N2 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr ((le_max_right _ _).trans hk); linarith
        simp [fk, indicator_of_mem (show (y, t) ∈ univ ×ˢ Ioc (((k : ℝ) + 2)⁻¹) ((k : ℝ) + 2) from ⟨mem_univ _, h1, h2⟩)]
    have hlimR : Tendsto (fun k : ℕ =>
        ENNReal.ofReal ((9 / 2 : ℝ) * (∫ s in Ioo a b, Φ s * raw.B h s) + 9 * (((k : ℝ) + 2)⁻¹) ^ 2 * C * m))
        atTop (𝓝 (ENNReal.ofReal ((9 / 2 : ℝ) * ∫ s in Ioo a b, Φ s * raw.B h s))) := by
      refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
      have hinv : Tendsto (fun k : ℕ => (((k : ℝ) + 2)⁻¹) ^ 2) atTop (𝓝 0) := by
        simpa only [zero_pow two_ne_zero, Function.comp_apply] using
          ((tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))).pow 2)
      simpa using tendsto_const_nhds.add (((hinv.const_mul (9 : ℝ)).mul_const C).mul_const m)
    calc (∫⁻ p, F p ∂raw.cylinder)
        ≤ ∫⁻ p, liminf (fun k => fk k p) atTop ∂raw.cylinder := lintegral_mono_ae hpt
      _ ≤ liminf (fun k => ∫⁻ p, fk k p ∂raw.cylinder) atTop :=
          lintegral_liminf_le' fun k => hF_meas.indicator (MeasurableSet.univ.prod measurableSet_Ioc)
      _ ≤ liminf (fun k : ℕ => ENNReal.ofReal ((9 / 2 : ℝ) * (∫ s in Ioo a b, Φ s * raw.B h s) +
            9 * (((k : ℝ) + 2)⁻¹) ^ 2 * C * m)) atTop := by
          refine liminf_le_liminf (Eventually.of_forall fun k => ?_) (by isBoundedDefault) (by isBoundedDefault)
          rw [lintegral_indicator (MeasurableSet.univ.prod measurableSet_Ioc)]
          have hεk : (0 : ℝ) < ((k : ℝ) + 2)⁻¹ := by positivity
          have hlt : ((k : ℝ) + 2)⁻¹ < (k : ℝ) + 2 := by
            have hk1 : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
            exact ((inv_lt_one_of_one_lt₀ hk1).trans hk1)
          exact hwave_slab (((k : ℝ) + 2)⁻¹) ((k : ℝ) + 2) hεk hlt
      _ = ENNReal.ofReal ((9 / 2 : ℝ) * ∫ s in Ioo a b, Φ s * raw.B h s) := hlimR.liminf_eq
  -- Apply h4s.1 and cancel 9/2
  have hθ_meas : Measurable ((univ ×ˢ Ioi (0 : ℝ)).indicator (fun p : R3 × ℝ =>
      ENNReal.ofReal (Φ (raw.M h p.1 p.2) * ((9 / 2 : ℝ) *
        (Ioo 0 m ×ˢ univ).indicator (fun q : ℝ × R3 => raw.hKernel h q.1 q.2) (raw.M h p.1 p.2, p.1))))) :=
    (((hΦ_cont.measurable.comp hM_meas).mul
      (measurable_const.mul (hhK_meas.comp (hM_meas.prodMk measurable_fst)))).ennreal_ofReal).indicator
      (MeasurableSet.univ.prod measurableSet_Ioi)
  have hF_eq : (∫⁻ p, F p ∂raw.cylinder) =
      ENNReal.ofReal (9 / 2 : ℝ) *
        ∫⁻ y, (∫⁻ s in Ioo 0 m, ENNReal.ofReal (Φ s * raw.hKernel h s y)) ∂dν := by
    have heq1 : (∫⁻ p, F p ∂raw.cylinder) =
        ∫⁻ p, ENNReal.ofReal (Φ (raw.M h p.1 p.2) * ((9 / 2 : ℝ) *
          (Ioo 0 m ×ˢ univ).indicator (fun q : ℝ × R3 => raw.hKernel h q.1 q.2) (raw.M h p.1 p.2, p.1))) *
          ENNReal.ofReal (raw.P h p.1 p.2) ∂raw.cylinder := by
      refine lintegral_congr_ae (ae_cylinder_pos.mono fun ⟨y, t⟩ ht => ?_)
      have hm_in : raw.M h y t ∈ Ioo 0 m := ((h4 hh).1 y).2.1.mapsTo ht
      have hPnn : 0 ≤ raw.P h y t := (norm_nonneg _).trans ((h3 hh).2.2.2.2.2.1 y t ht).2.2.2.2.1.le
      simp only [F, indicator_of_mem (show (raw.M h y t, y) ∈ Ioo 0 m ×ˢ univ from ⟨hm_in, mem_univ _⟩)]
      rw [ENNReal.ofReal_mul (mul_nonneg (hΦ_nn _) (mul_nonneg (by norm_num) (hkernel_nn _ hm_in y)))]
    rw [heq1, ((h4s hh).1 _ hθ_meas).2.2]
    have hpull_ae : (fun p : ℝ × R3 =>
        ENNReal.ofReal (Φ (raw.M h p.2 (raw.r h p.1 p.2)) * ((9 / 2 : ℝ) *
          (Ioo 0 m ×ˢ univ).indicator (fun q : ℝ × R3 => raw.hKernel h q.1 q.2)
            (raw.M h p.2 (raw.r h p.1 p.2), p.2)))) =ᵐ[Measure.prod (volume.restrict (Ioo 0 m)) dν]
        fun p : ℝ × R3 => ENNReal.ofReal (9 / 2 : ℝ) *
          ENNReal.ofReal (Φ p.1 * (Ioo 0 m ×ˢ univ).indicator (fun q : ℝ × R3 => raw.hKernel h q.1 q.2) p) :=
      (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)).mono fun ⟨s, y⟩ hs => by
        dsimp only; rw [((h4 hh).2.2.1 s hs y).2.2.2.2.1, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 9 / 2)]
        congr 1; ring
    have hm_prod : Measurable (fun p : ℝ × R3 =>
        ENNReal.ofReal (Φ p.1 * (Ioo 0 m ×ˢ univ).indicator (fun q : ℝ × R3 => raw.hKernel h q.1 q.2) p)) :=
      ((hΦ_cont.measurable.comp measurable_fst).mul hhK_meas).ennreal_ofReal
    rw [lintegral_congr_ae hpull_ae, lintegral_const_mul'' _ hm_prod.aemeasurable,
      MeasureTheory.lintegral_prod_symm _ hm_prod.aemeasurable]
    congr 1
    refine lintegral_congr fun y => setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    simp [indicator_of_mem (show (s, y) ∈ Ioo 0 m ×ˢ univ from ⟨hs, mem_univ _⟩)]
  rw [hF_eq, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 9 / 2)] at hfull_le
  have hinv : (ENNReal.ofReal (9 / 2 : ℝ))⁻¹ * ENNReal.ofReal (9 / 2 : ℝ) = 1 :=
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (by norm_num)).ne' ENNReal.ofReal_ne_top
  calc (∫⁻ y, (∫⁻ s in Ioo 0 m, ENNReal.ofReal (Φ s * raw.hKernel h s y)) ∂dν)
      = (ENNReal.ofReal (9 / 2 : ℝ))⁻¹ * (ENNReal.ofReal (9 / 2 : ℝ) *
          ∫⁻ y, (∫⁻ s in Ioo 0 m, ENNReal.ofReal (Φ s * raw.hKernel h s y)) ∂dν) := by
        rw [← mul_assoc, hinv, one_mul]
    _ ≤ (ENNReal.ofReal (9 / 2 : ℝ))⁻¹ * (ENNReal.ofReal (9 / 2 : ℝ) *
          ENNReal.ofReal (∫ s in Ioo a b, Φ s * raw.B h s)) := by gcongr
    _ = ENNReal.ofReal (∫ s in Ioo a b, Φ s * raw.B h s) := by rw [← mul_assoc, hinv, one_mul]

private lemma l10_pointwise_bound (h3 : L3Statement) (h4 : L4Statement)
    (h4s : L4SubstitutionStatement) (h5 : L5Statement) (h6 : L6Statement)
    {h : R3 → ℝ} {C A : ℝ} (hh : PositiveDensity h C A) {u : ℝ} (hu : u ∈ Ioo 0 (raw.mass h)) :
    (∫⁻ y, ENNReal.ofReal (raw.hKernel h u y) ∂dν) ≤ ENNReal.ofReal (raw.B h u) := by
  have h7 : L7Statement := l7_of h3 h4 h5 h6
  have h7h := h7 hh
  set m := raw.mass h
  have hkernel_nn : ∀ s ∈ Ioo 0 m, ∀ y, 0 ≤ raw.hKernel h s y := fun s hs y => by
    unfold Units.hKernel
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      ((h4 hh).2.2.1 s hs y).2.2.2.2.2.2.2.2.2.2.1.le
  have hkernel_cont := hKernel_continuousOn h3 h4 hh
  let δ (n : ℕ) : ℝ := min u (m - u) / ((n : ℝ) + 2)
  have hδ_pos (n : ℕ) : 0 < δ n := div_pos (lt_min hu.1 (sub_pos.mpr hu.2)) (by positivity)
  have hδ_lt (n : ℕ) : δ n < min u (m - u) :=
    (div_lt_iff₀ (by positivity)).mpr (by nlinarith [lt_min hu.1 (sub_pos.mpr hu.2)])
  let Φn (n : ℕ) (s : ℝ) : ℝ := rampDeriv ((s - (u - δ n)) / (2 * δ n)) / (2 * δ n)
  have hΦn_cont (n : ℕ) : Continuous (Φn n) :=
    (continuous_rampDeriv.comp ((continuous_id.sub continuous_const).div_const _)).div_const _
  have hΦn_intOn (n : ℕ) : IntegrableOn (Φn n) (Ioo (u - δ n) (u + δ n)) volume :=
    (hΦn_cont n).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hΦn_int (n : ℕ) : (∫ s in Ioo (u - δ n) (u + δ n), Φn n s) = 1 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [hδ_pos n])]
    have hd : ∀ s, HasDerivAt (fun x => ramp ((x - (u - δ n)) / (2 * δ n))) (Φn n s) s := fun s => by
      have hlin : HasDerivAt (fun x : ℝ => (x - (u - δ n)) / (2 * δ n)) (1 / (2 * δ n)) s :=
        ((hasDerivAt_id s).sub_const _).div_const _
      exact ((hasDerivAt_ramp _).comp s hlin).congr_deriv (by dsimp [Φn]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) ((hΦn_cont n).intervalIntegrable _ _)]
    have h1 : (u + δ n - (u - δ n)) / (2 * δ n) = 1 := by field_simp [(hδ_pos n).ne']; ring
    have h0 : (u - δ n - (u - δ n)) / (2 * δ n) = 0 := by ring
    rw [h1, h0, ramp_eq_one le_rfl, ramp_eq_zero le_rfl, sub_zero]
  let Fn (n : ℕ) (y : R3) : ℝ≥0∞ :=
    ∫⁻ s in Ioo 0 m, ENNReal.ofReal (Φn n s * raw.hKernel h s y)
  have hpt : ∀ y : R3, ENNReal.ofReal (raw.hKernel h u y) ≤ liminf (fun n => Fn n y) atTop := by
    intro y
    have hcont_s : ContinuousAt (fun s => raw.hKernel h s y) u :=
      (hkernel_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        (s := Ioo 0 m) (fun s hs => ⟨hs, mem_univ _⟩)).continuousAt (Ioo_mem_nhds hu.1 hu.2)
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    rcases eq_or_lt_of_le (hkernel_nn u hu y) with h0 | hpos
    · rw [← h0, ENNReal.ofReal_zero]; exact bot_le
    · have hε_real : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
      have hev : ∀ᶠ s in 𝓝 u, raw.hKernel h u y - (ε : ℝ) ≤ raw.hKernel h s y :=
        (hcont_s.eventually (Ioi_mem_nhds (show raw.hKernel h u y - (ε : ℝ) < raw.hKernel h u y by linarith))).mono
          fun _ h => h.le
      rw [Metric.eventually_nhds_iff] at hev
      obtain ⟨ρ, hρ, hρ_prop⟩ := hev
      obtain ⟨N, hN⟩ := exists_nat_gt (min u (m - u) / ρ)
      have hle_N : ∀ n ≥ N, ENNReal.ofReal (raw.hKernel h u y - (ε : ℝ)) ≤ Fn n y := fun n hn => by
        have hδn := hδ_pos n
        have hδ_lt_ρ : δ n < ρ := by
          dsimp [δ]
          rw [div_lt_iff₀ (by positivity)]
          have h1 : min u (m - u) / ρ < (n : ℝ) + 2 :=
            lt_of_lt_of_le hN (by exact_mod_cast (by omega : N ≤ n + 2))
          have h2 := (div_lt_iff₀ hρ).mp h1
          linarith
        have ha : 0 < u - δ n := by linarith [hδ_lt n, min_le_left u (m - u)]
        have hbm : u + δ n < m := by linarith [hδ_lt n, min_le_right u (m - u)]
        have hsub : Ioo (u - δ n) (u + δ n) ⊆ Ioo 0 m := Ioo_subset_Ioo ha.le hbm.le
        have hΦ_nn : ∀ s, 0 ≤ Φn n s := fun s => div_nonneg (rampDeriv_nonneg _) (by positivity)
        have hΦ_lint : (∫⁻ s in Ioo (u - δ n) (u + δ n), ENNReal.ofReal (Φn n s)) = 1 := by
          rw [← ofReal_integral_eq_lintegral_ofReal (hΦn_intOn n) (ae_of_all _ hΦ_nn),
            hΦn_int n, ENNReal.ofReal_one]
        calc ENNReal.ofReal (raw.hKernel h u y - (ε : ℝ))
            = ENNReal.ofReal (raw.hKernel h u y - (ε : ℝ)) *
                ∫⁻ s in Ioo (u - δ n) (u + δ n), ENNReal.ofReal (Φn n s) := by rw [hΦ_lint, mul_one]
          _ = ∫⁻ s in Ioo (u - δ n) (u + δ n),
                ENNReal.ofReal (raw.hKernel h u y - (ε : ℝ)) * ENNReal.ofReal (Φn n s) :=
              (lintegral_const_mul _ (hΦn_cont n).measurable.ennreal_ofReal).symm
          _ ≤ ∫⁻ s in Ioo (u - δ n) (u + δ n), ENNReal.ofReal (Φn n s * raw.hKernel h s y) := by
              refine setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ fun s hs => ?_)
              by_cases hsub0 : 0 ≤ raw.hKernel h u y - (ε : ℝ)
              · rw [← ENNReal.ofReal_mul hsub0, mul_comm]
                refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (hΦ_nn s))
                exact hρ_prop (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)
              · push Not at hsub0
                rw [ENNReal.ofReal_of_nonpos hsub0.le, zero_mul]; exact bot_le
          _ ≤ Fn n y := lintegral_mono_set hsub
      have hlim_le : ENNReal.ofReal (raw.hKernel h u y - (ε : ℝ)) ≤ liminf (fun n => Fn n y) atTop :=
        le_liminf_of_le (by isBoundedDefault) (eventually_atTop.mpr ⟨N, hle_N⟩)
      calc ENNReal.ofReal (raw.hKernel h u y)
          = ENNReal.ofReal ((raw.hKernel h u y - (ε : ℝ)) + (ε : ℝ)) := by ring_nf
        _ ≤ ENNReal.ofReal (raw.hKernel h u y - (ε : ℝ)) + ENNReal.ofReal (ε : ℝ) := ENNReal.ofReal_add_le
        _ = ENNReal.ofReal (raw.hKernel h u y - (ε : ℝ)) + (ε : ℝ≥0∞) := by
            rw [ENNReal.ofReal_coe_nnreal]
        _ ≤ liminf (fun n => Fn n y) atTop + (ε : ℝ≥0∞) := add_le_add hlim_le le_rfl
  have hFn_meas (n : ℕ) : Measurable (Fn n) := by
    have hhK_meas : Measurable ((Ioo 0 m ×ˢ univ).indicator (fun p : ℝ × R3 => raw.hKernel h p.1 p.2)) :=
      measurable_indicator_of_continuousOn_isOpen (isOpen_Ioo.prod isOpen_univ) hkernel_cont
    have hprod : Measurable (fun p : R3 × ℝ =>
        ENNReal.ofReal (Φn n p.2 *
          (Ioo 0 m ×ˢ univ).indicator (fun q : ℝ × R3 => raw.hKernel h q.1 q.2) (p.2, p.1))) :=
      (((hΦn_cont n).measurable.comp measurable_snd).mul
        (hhK_meas.comp (measurable_snd.prodMk measurable_fst))).ennreal_ofReal
    have h1 : Measurable (fun y => ∫⁻ s in Ioo 0 m, ENNReal.ofReal (Φn n s *
        (Ioo 0 m ×ˢ univ).indicator (fun q : ℝ × R3 => raw.hKernel h q.1 q.2) (s, y))) :=
      (hprod : Measurable (Function.uncurry fun y s => ENNReal.ofReal (Φn n s *
        (Ioo 0 m ×ˢ univ).indicator (fun q : ℝ × R3 => raw.hKernel h q.1 q.2) (s, y)))).lintegral_prod_right
        (ν := volume.restrict (Ioo 0 m))
    have heq : Fn n = fun y => ∫⁻ s in Ioo 0 m, ENNReal.ofReal (Φn n s *
        (Ioo 0 m ×ˢ univ).indicator (fun q : ℝ × R3 => raw.hKernel h q.1 q.2) (s, y)) := by
      funext y
      refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
      simp [indicator_of_mem (show (s, y) ∈ Ioo 0 m ×ˢ univ from ⟨hs, mem_univ _⟩)]
    rw [heq]; exact h1
  have hlimB : Tendsto (fun n : ℕ => ENNReal.ofReal (∫ s in Ioo (u - δ n) (u + δ n), Φn n s * raw.B h s))
      atTop (𝓝 (ENNReal.ofReal (raw.B h u))) := by
    refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hB_cont : ContinuousAt (raw.B h) u := h7h.2.2.2.2.1.continuousAt (Ici_mem_nhds hu.1)
    have hev := hB_cont.eventually (Metric.ball_mem_nhds (raw.B h u) hε)
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨ρ, hρ, hρ_prop⟩ := hev
    obtain ⟨N, hN⟩ := exists_nat_gt (min u (m - u) / ρ)
    refine ⟨N, fun n hn => ?_⟩
    have hδn := hδ_pos n
    have hδ_lt_ρ : δ n < ρ := by
      dsimp [δ]; rw [div_lt_iff₀ (by positivity)]
      have h1 : min u (m - u) / ρ < (n : ℝ) + 2 :=
        lt_of_lt_of_le hN (by exact_mod_cast (by omega : N ≤ n + 2))
      linarith [(div_lt_iff₀ hρ).mp h1]
    have ha : 0 < u - δ n := by linarith [hδ_lt n, min_le_left u (m - u)]
    have hbm : u + δ n < m := by linarith [hδ_lt n, min_le_right u (m - u)]
    have hΦ_nn : ∀ s, 0 ≤ Φn n s := fun s => div_nonneg (rampDeriv_nonneg _) (by positivity)
    have hi1 : IntegrableOn (fun s => Φn n s * raw.B h s) (Ioo (u - δ n) (u + δ n)) volume :=
      (((hΦn_cont n).continuousOn.mul
        (h7h.2.2.2.2.1.mono fun s (hs : s ∈ Icc (u - δ n) (u + δ n)) => ha.le.trans hs.1)).integrableOn_Icc).mono_set
        Ioo_subset_Icc_self
    have hi2 : IntegrableOn (fun s => Φn n s * raw.B h u) (Ioo (u - δ n) (u + δ n)) volume :=
      ((hΦn_cont n).continuousOn.mul continuousOn_const).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hdiff_eq : (∫ s in Ioo (u - δ n) (u + δ n), Φn n s * raw.B h s) - raw.B h u =
        ∫ s in Ioo (u - δ n) (u + δ n), Φn n s * (raw.B h s - raw.B h u) := by
      have hbu : raw.B h u = ∫ s in Ioo (u - δ n) (u + δ n), Φn n s * raw.B h u := by
        rw [integral_mul_const, hΦn_int n, one_mul]
      conv_lhs => rw [hbu]
      rw [← integral_sub hi1 hi2]
      exact setIntegral_congr_fun measurableSet_Ioo fun s _ => by ring
    rw [Real.dist_eq, hdiff_eq]
    have hcomp : IsCompact (Icc (u - δ n) (u + δ n)) := isCompact_Icc
    have hcont_d : ContinuousOn (fun s => |raw.B h s - raw.B h u|) (Icc (u - δ n) (u + δ n)) :=
      ((h7h.2.2.2.2.1.mono fun s (hs : s ∈ Icc (u - δ n) (u + δ n)) => ha.le.trans hs.1).sub continuousOn_const).abs
    obtain ⟨s₀, hs₀, hs₀_max⟩ := hcomp.exists_isMaxOn ⟨u, by linarith, by linarith⟩ hcont_d
    have hmax_lt : |raw.B h s₀ - raw.B h u| < ε := by
      have := hρ_prop (y := s₀) (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hs₀.1], by linarith [hs₀.2]⟩)
      simpa [Metric.mem_ball, Real.dist_eq] using this
    calc |∫ s in Ioo (u - δ n) (u + δ n), Φn n s * (raw.B h s - raw.B h u)|
        ≤ ∫ s in Ioo (u - δ n) (u + δ n), |Φn n s * (raw.B h s - raw.B h u)| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ s in Ioo (u - δ n) (u + δ n), Φn n s * |raw.B h s₀ - raw.B h u| := by
          refine setIntegral_mono_on (hi1.sub hi2 |>.congr_fun (fun s _ => by dsimp only [Pi.sub_apply]; ring) measurableSet_Ioo).abs
            (((hΦn_cont n).continuousOn.mul continuousOn_const).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
            measurableSet_Ioo fun s hs => ?_
          rw [abs_mul, abs_of_nonneg (hΦ_nn s)]
          exact mul_le_mul_of_nonneg_left (hs₀_max (Ioo_subset_Icc_self hs)) (hΦ_nn s)
      _ = |raw.B h s₀ - raw.B h u| := by rw [integral_mul_const, hΦn_int n, one_mul]
      _ < ε := hmax_lt
  calc (∫⁻ y, ENNReal.ofReal (raw.hKernel h u y) ∂dν)
      ≤ ∫⁻ y, liminf (fun n => Fn n y) atTop ∂dν := lintegral_mono hpt
    _ ≤ liminf (fun n => ∫⁻ y, Fn n y ∂dν) atTop := lintegral_liminf_le hFn_meas
    _ ≤ liminf (fun n => ENNReal.ofReal (∫ s in Ioo (u - δ n) (u + δ n), Φn n s * raw.B h s)) atTop := by
        refine liminf_le_liminf (Eventually.of_forall fun n => ?_) (by isBoundedDefault) (by isBoundedDefault)
        have ha : 0 < u - δ n := by linarith [hδ_lt n, min_le_left u (m - u)]
        have hbm : u + δ n < m := by linarith [hδ_lt n, min_le_right u (m - u)]
        have h := l10_mollified_bound h3 h4 h4s h5 h6 hh ha (by linarith [hδ_pos n]) hbm
        rw [show u + δ n - (u - δ n) = 2 * δ n by ring] at h
        exact h
    _ = ENNReal.ofReal (raw.B h u) := hlimB.liminf_eq

/-- Proof of `L10Statement` via flat-slab wave energy identity and Fatou's lemma
(no 4D graph divergence, no `L3b` chord geometry, no `integrable_hKernel` dominators). -/
theorem l10_of (h3 : L3Statement) (_h3b : L3bStatement) (h4 : L4Statement)
    (h4s : L4SubstitutionStatement) (h5 : L5Statement) (h6 : L6Statement) : L10Statement := by
  intro h C A hh
  have h7 : L7Statement := l7_of h3 h4 h5 h6
  have h7h := h7 hh
  have h9 := l9_of h3 h4 h4s h5 h6 hh
  set m := raw.mass h
  have hkernel_nn : ∀ u ∈ Ioo 0 m, ∀ y, 0 ≤ raw.hKernel h u y := fun u hu y => by
    unfold Units.hKernel
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      ((h4 hh).2.2.1 u hu y).2.2.2.2.2.2.2.2.2.2.1.le
  have hkernel_cont := hKernel_continuousOn h3 h4 hh
  have hmain : ∀ u ∈ Ioo 0 m,
      (∫⁻ y, ENNReal.ofReal (raw.hKernel h u y) ∂dν) ≤ ENNReal.ofReal (raw.B h u) := fun u hu =>
    l10_pointwise_bound h3 h4 h4s h5 h6 hh hu
  -- Step 5: Extract Integrable hKernel, 0 ≤ H ≤ B, and Measurable H
  have hhK_int : ∀ u ∈ Ioo 0 m, Integrable (raw.hKernel h u) dν := fun u hu => by
    have hcont : Continuous (fun y : R3 => raw.hKernel h u y) :=
      continuousOn_univ.mp (hkernel_cont.comp (f := fun y : R3 => (u, y))
        (continuous_const.prodMk continuous_id).continuousOn fun y _ => ⟨hu, mem_univ _⟩)
    refine ⟨hcont.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (hkernel_nn u hu))]
    exact lt_of_le_of_lt (hmain u hu) ENNReal.ofReal_lt_top
  have hH_bounds : ∀ u, 0 ≤ u → raw.H h u ∈ Icc 0 (raw.B h u) := fun u hu => by
    unfold Units.H
    rw [raw_fieldFactor_eq, div_one]
    by_cases hmem : u ∈ Ioo 0 m
    · rw [ite_eq_left hmem]
      refine ⟨integral_nonneg (hkernel_nn u hmem), ?_⟩
      have hle := hmain u hmem
      rw [← ofReal_integral_eq_lintegral_ofReal (hhK_int u hmem) (ae_of_all _ (hkernel_nn u hmem))] at hle
      exact (ENNReal.ofReal_le_ofReal_iff (h9.2.2 u hmem.1).2.2.2.1.1.le).mp hle
    · rw [ite_eq_right hmem]
      rcases eq_or_lt_of_le hu with rfl | hpos
      · exact ⟨le_rfl, by rw [h7h.2.2.2.2.2.2.1]⟩
      · exact ⟨le_rfl, (h9.2.2 u hpos).2.2.2.1.1.le⟩
  have hH_meas : Measurable (raw.H h) := by
    have hhK_ind : Measurable (fun p : ℝ × R3 =>
        ENNReal.ofReal ((Ioo 0 m ×ˢ univ).indicator (fun q : ℝ × R3 => raw.hKernel h q.1 q.2) p)) :=
      (measurable_indicator_of_continuousOn_isOpen (isOpen_Ioo.prod isOpen_univ) hkernel_cont).ennreal_ofReal
    have hlint_meas : Measurable (fun u : ℝ =>
        (∫⁻ y, ENNReal.ofReal ((Ioo 0 m ×ˢ univ).indicator (fun q : ℝ × R3 => raw.hKernel h q.1 q.2) (u, y)) ∂dν).toReal) :=
      ((hhK_ind : Measurable (Function.uncurry fun u y =>
        ENNReal.ofReal ((Ioo 0 m ×ˢ univ).indicator (fun q : ℝ × R3 => raw.hKernel h q.1 q.2) (u, y)))).lintegral_prod_right
        (ν := dν)).ennreal_toReal
    have heq : raw.H h = fun u : ℝ =>
        (∫⁻ y, ENNReal.ofReal ((Ioo 0 m ×ˢ univ).indicator (fun q : ℝ × R3 => raw.hKernel h q.1 q.2) (u, y)) ∂dν).toReal := by
      funext u
      unfold Units.H
      rw [raw_fieldFactor_eq, div_one]
      by_cases hmem : u ∈ Ioo 0 m
      · rw [ite_eq_left hmem]
        have hcongr : (∫⁻ y, ENNReal.ofReal ((Ioo 0 m ×ˢ univ).indicator (fun q : ℝ × R3 => raw.hKernel h q.1 q.2) (u, y)) ∂dν) =
            ∫⁻ y, ENNReal.ofReal (raw.hKernel h u y) ∂dν :=
          lintegral_congr fun y => by simp [indicator_of_mem (show (u, y) ∈ Ioo 0 m ×ˢ univ from ⟨hmem, mem_univ _⟩)]
        rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal (hhK_int u hmem) (ae_of_all _ (hkernel_nn u hmem)),
          ENNReal.toReal_ofReal (integral_nonneg (hkernel_nn u hmem))]
      · rw [ite_eq_right hmem]
        have hzero : (∫⁻ y, ENNReal.ofReal ((Ioo 0 m ×ˢ univ).indicator (fun q : ℝ × R3 => raw.hKernel h q.1 q.2) (u, y)) ∂dν) = 0 :=
          (lintegral_eq_zero_iff (hhK_ind.comp (measurable_const.prodMk measurable_id))).mpr (ae_of_all _ fun y => by
            have hnot : (u, y) ∉ Ioo 0 m ×ˢ univ := fun hm => hmem hm.1
            simp [indicator_of_notMem hnot])
        rw [hzero, ENNReal.toReal_zero]
    rw [heq]; exact hlint_meas
  exact ⟨hH_meas, hH_bounds, hhK_int⟩

end
end LiebOxford.Blueprint.C0.Y
