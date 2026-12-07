import LO_C0_Y_L11

/-!
# L12: Weighted and Unweighted Gradient Budgets and Bochner FTC

Proves `L12Statement` from cluster-X hypotheses `L3`–`L6`.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal Gradient BigOperators
open LiebOxford.Blueprint.OneSided

namespace LiebOxford.Blueprint.C0.Y
noncomputable section

open _root_.LiebOxford.Blueprint.C0.Units (raw)
local notation "du" => (volume.restrict (Ioo (0 : ℝ) 1))

private lemma integral_Ioo_rpow_neg_two_thirds {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (∫ u in Ioo δ (1 : ℝ), u ^ (-(2 / 3 : ℝ))) = 3 * (1 - δ ^ (1 / 3 : ℝ)) := by
  have hcont : ContinuousOn (fun u : ℝ => u ^ (-(2 / 3 : ℝ))) (Icc δ 1) :=
    continuousOn_id.rpow_const fun u (hu : u ∈ Icc δ 1) => Or.inl (lt_of_lt_of_le hδ0 hu.1).ne'
  have hderiv : ∀ u ∈ uIcc δ (1 : ℝ),
      HasDerivAt (fun t : ℝ => 3 * t ^ (1 / 3 : ℝ)) (u ^ (-(2 / 3 : ℝ))) u := by
    intro u hu
    rw [uIcc_of_le hδ1.le] at hu
    have hu0 : 0 < u := lt_of_lt_of_le hδ0 hu.1
    have hr0 : HasDerivAt (fun t : ℝ => t ^ (1 / 3 : ℝ)) ((1 / 3 : ℝ) * u ^ ((1 / 3 : ℝ) - 1)) u :=
      Real.hasDerivAt_rpow_const (Or.inl hu0.ne')
    refine (hr0.const_mul 3).congr_deriv ?_
    rw [show (1 / 3 : ℝ) - 1 = -(2 / 3 : ℝ) by norm_num]; ring
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hδ1.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable_of_Icc hδ1.le)]
  rw [Real.one_rpow]; ring

private lemma integrable_Ioo_rpow_neg_two_thirds :
    Integrable (fun u : ℝ => u ^ (-(2 / 3 : ℝ))) du ∧
      (∫ u, u ^ (-(2 / 3 : ℝ)) ∂du) = 3 := by
  have hint_Ioc : IntervalIntegrable (fun u : ℝ => u ^ (-(2 / 3 : ℝ))) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(2 / 3 : ℝ))
  have hint : Integrable (fun u : ℝ => u ^ (-(2 / 3 : ℝ))) du := by
    have h1 := hint_Ioc.1
    exact h1.mono_set Ioo_subset_Ioc_self
  have hval : (∫ u, u ^ (-(2 / 3 : ℝ)) ∂du) = 3 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(2 / 3 : ℝ))),
      show (-(2 / 3 : ℝ)) + 1 = 1 / 3 by norm_num, Real.one_rpow, Real.zero_rpow (by norm_num)]
    norm_num
  exact ⟨hint, hval⟩

/-- Proof of `L12Statement` from cluster-X hypotheses `L3`–`L6`. -/
theorem l12_of (h3 : L3Statement) (h3b : L3bStatement) (h4 : L4Statement)
    (h4s : L4SubstitutionStatement) (h5 : L5Statement) (h6 : L6Statement) : L12Statement := by
  intro h C A hh
  have h7 := l7_of h3 h4 h5 h6 hh
  have h9 := l9_of h3 h4 h4s h5 h6 hh
  have h11 := l11_of h3 h3b h4 h4s h5 h6 hh
  let m := raw.mass h
  let b := raw.B h
  let φ := raw.phi h
  let z := raw.Z h
  let g := raw.GZ h
  let e : ℝ → ℝ := fun u => u ^ (2 / 3 : ℝ) * ‖g u‖ ^ 2
  let I : ℝ := raw.power h
  have hI_pos : 0 < I := positiveDensity_power_pos hh
  have hb_cd2 : ContDiffOn ℝ 2 b (Ioi 0) := h9.2.1
  have hb_pos : ∀ u, 0 < u → 0 < b u := fun u hu => (h11.2.2.2.2.2.1 u hu).1
  have hb_le : ∀ u, 0 < u → b u ≤ I * u ^ (2 / 3 : ℝ) :=
    fun u hu => (h9.2.2 u hu).2.2.2.1.2
  have hdb_nn : ∀ u, 0 < u → 0 ≤ deriv b u := fun u hu => (h9.2.2 u hu).2.2.2.2.1.1
  -- 1. Endpoint and exhaust values of g
  have hg0 : g 0 = 0 := by simp [g, Units.GZ]
  have hg_ge_m : ∀ u, m ≤ u → g u = 0 := by
    intro u hmu
    have hu_pos : 0 < u := lt_of_lt_of_le (positiveDensity_mass_pos hh) hmu
    dsimp [g]; unfold Units.GZ; rw [ite_eq_left hu_pos]
    have hq0 : raw.q h u = fun _ => 0 := funext fun y => ((h4 hh).2.2.2.2.2.1 u hmu y).1
    have h7u := h7.2.2.2.2.2.2.2.2.2.2.2.2 u hu_pos
    have hgq0 : ∇ (raw.q h u) = fun _ => 0 := by
      refine funext fun y => ?_
      rw [hq0]; unfold gradient
      change (InnerProductSpace.toDual ℝ R3).symm (fderiv ℝ (fun _ : R3 => (0 : ℝ)) y) = 0
      rw [fderiv_const_apply, map_zero]
    have hnorm0 : ‖deriv z u‖ ^ 2 = 0 := by
      rw [h7u.2.1.deriv, norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow,
        represents_norm_sq_eq h7u.1, hgq0]
      simp
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
  -- 2. Continuity of g and e on Ioi 0
  have hg_cont_pos : ContinuousOn g (Ioi 0) := by
    have hdz_cont : ContinuousOn (deriv z) (Ioi 0) :=
      h7.2.1.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl
    refine hdz_cont.congr fun u hu => ?_
    dsimp [g]; unfold Units.GZ; rw [ite_eq_left (show (0 : ℝ) < u from hu)]
  have he_cont_pos : ContinuousOn e (Ioi 0) :=
    ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 2 / 3)).continuousOn).mul
      (hg_cont_pos.norm.pow 2)
  -- 3. Weighted L² budget via the auxiliary function 𝒜(u) = (3/2) u^(2/3) B'(u)
  let 𝒜 : ℝ → ℝ := fun u => (3 / 2 : ℝ) * u ^ (2 / 3 : ℝ) * deriv b u
  have h𝒜_bounds : ∀ u, 0 < u → 0 ≤ 𝒜 u ∧ 𝒜 u ≤ I * u ^ (1 / 3 : ℝ) := by
    intro u hu
    have hbu := hb_pos u hu
    have hφ_pos : 0 < φ u := (h11.2.2.2.2.2.1 u hu).2.1
    -- Concavity of φ with φ 0 = 0 gives u * deriv φ u ≤ φ u
    have htan : u * deriv φ u ≤ φ u := by
      have hconc : ConcaveOn ℝ (Ici 0) φ := h11.2.2.2.1
      have hφ0 : φ 0 = 0 := h11.2.2.2.2.1
      have hslope : ∀ t ∈ Ioo 0 u, (φ u - φ t) / (u - t) ≤ φ u / u := by
        intro t ht
        set θ : ℝ := t / u
        have hθ0 : 0 ≤ θ := div_nonneg ht.1.le hu.le
        have hθ1 : θ ≤ 1 := (div_le_one hu).mpr ht.2.le
        have hcomb := hconc.2 (mem_Ici.mpr le_rfl) (mem_Ici.mpr hu.le)
          (sub_nonneg.mpr hθ1) hθ0 (by ring)
        have hpt : (1 - θ) • (0 : ℝ) + θ • u = t := by
          simp only [smul_eq_mul, mul_zero, zero_add, θ]; exact div_mul_cancel₀ t hu.ne'
        rw [hpt, hφ0, smul_eq_mul, mul_zero, zero_add, smul_eq_mul] at hcomb
        have h1 : t * φ u ≤ u * φ t := by
          have := mul_le_mul_of_nonneg_left hcomb hu.le
          have hrew : u * (θ * φ u) = t * φ u := by
            calc
              u * (θ * φ u) = (θ * u) * φ u := by ring
              _ = t * φ u := by rw [div_mul_cancel₀ t hu.ne']
          linarith
        rw [div_le_div_iff₀ (sub_pos.mpr ht.2) hu]
        nlinarith
      have hhd : HasDerivAt φ (deriv φ u) u :=
        ((h11.2.1 u hu).differentiableWithinAt (by norm_num) |>.differentiableAt (Ioi_mem_nhds hu)).hasDerivAt
      have htend : Tendsto (fun t => (φ u - φ t) / (u - t)) (𝓝[<] u) (𝓝 (deriv φ u)) := by
        have h1 := hasDerivAt_iff_tendsto_slope.mp hhd
        have h2 := h1.mono_left (nhdsWithin_mono u (show Iio u ⊆ {u}ᶜ from fun t ht => ne_of_lt ht))
        refine h2.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        simp only [slope_def_field]
        have hne : u - t ≠ 0 := (sub_pos.mpr ht).ne'
        have hne' : t - u ≠ 0 := (sub_neg.mpr ht).ne
        field_simp [hne, hne']; ring
      have hlim_le : deriv φ u ≤ φ u / u := by
        refine le_of_tendsto htend ?_
        filter_upwards [Ioo_mem_nhdsLT hu] with t ht
        exact hslope t ht
      simpa [mul_comm] using (le_div_iff₀ hu).mp hlim_le
    have hφ_d1 : deriv φ u = (3 / 2 : ℝ) * b u ^ (1 / 2 : ℝ) * deriv b u := by
      have hbd : HasDerivAt b (deriv b u) u :=
        ((hb_cd2 u hu).differentiableWithinAt (by norm_num) |>.differentiableAt (Ioi_mem_nhds hu)).hasDerivAt
      have hrp : HasDerivAt (fun x : ℝ => x ^ (3 / 2 : ℝ)) ((3 / 2 : ℝ) * b u ^ ((3 / 2 : ℝ) - 1)) (b u) :=
        Real.hasDerivAt_rpow_const (Or.inl hbu.ne')
      have hc : HasDerivAt φ ((3 / 2 : ℝ) * b u ^ (1 / 2 : ℝ) * deriv b u) u :=
        (hrp.comp u hbd).congr_deriv (by norm_num)
      exact hc.deriv
    have h32_le : (3 / 2 : ℝ) * u * deriv b u ≤ b u := by
      rw [hφ_d1] at htan
      have hφ_split : φ u = b u ^ (1 / 2 : ℝ) * b u := by
        dsimp [φ, Units.phi]
        rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add hbu, Real.rpow_one]
      rw [hφ_split] at htan
      have hb12 : 0 < b u ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hbu _
      have hmul : b u ^ (1 / 2 : ℝ) * ((3 / 2 : ℝ) * u * deriv b u) ≤ b u ^ (1 / 2 : ℝ) * b u := by
        linarith
      exact le_of_mul_le_mul_left hmul hb12
    refine ⟨mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hu.le _)) (hdb_nn u hu), ?_⟩
    have h𝒜_eq : 𝒜 u = u ^ (-(1 / 3 : ℝ)) * ((3 / 2 : ℝ) * u * deriv b u) := by
      dsimp [𝒜]
      have hu_pow : u ^ (-(1 / 3 : ℝ)) * u = u ^ (2 / 3 : ℝ) := by
        rw [← Real.rpow_add_one hu.ne']; congr 1; norm_num
      calc
        (3 / 2 : ℝ) * u ^ (2 / 3 : ℝ) * deriv b u
            = (3 / 2 : ℝ) * (u ^ (-(1 / 3 : ℝ)) * u) * deriv b u := by rw [hu_pow]
        _ = u ^ (-(1 / 3 : ℝ)) * ((3 / 2 : ℝ) * u * deriv b u) := by ring
    rw [h𝒜_eq]
    calc
      u ^ (-(1 / 3 : ℝ)) * ((3 / 2 : ℝ) * u * deriv b u)
          ≤ u ^ (-(1 / 3 : ℝ)) * b u :=
        mul_le_mul_of_nonneg_left h32_le (Real.rpow_nonneg hu.le _)
      _ ≤ u ^ (-(1 / 3 : ℝ)) * (I * u ^ (2 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_left (hb_le u hu) (Real.rpow_nonneg hu.le _)
      _ = I * (u ^ (-(1 / 3 : ℝ)) * u ^ (2 / 3 : ℝ)) := by ring
      _ = I * u ^ (1 / 3 : ℝ) := by
        rw [← Real.rpow_add hu, show -(1 / 3 : ℝ) + 2 / 3 = 1 / 3 by norm_num]
  have h𝒜_hd : ∀ u, 0 < u →
      HasDerivAt 𝒜 (u ^ (-(1 / 3 : ℝ)) * deriv b u + (3 / 2 : ℝ) * u ^ (2 / 3 : ℝ) * d2 b u) u := by
    intro u hu
    have hrp : HasDerivAt (fun t : ℝ => t ^ (2 / 3 : ℝ)) ((2 / 3 : ℝ) * u ^ ((2 / 3 : ℝ) - 1)) u :=
      Real.hasDerivAt_rpow_const (Or.inl hu.ne')
    have hdbd : HasDerivAt (deriv b) (d2 b u) u :=
      (h7.2.2.2.2.2.2.2.2.2.2.2.2 u hu).2.2.2.2.2.2.2.1.congr_deriv
        (h7.2.2.2.2.2.2.2.2.2.2.2.2 u hu).2.2.2.2.2.2.2.1.deriv.symm
    have hprod := (hrp.const_mul (3 / 2 : ℝ)).mul hdbd
    refine hprod.congr_deriv ?_
    rw [show (2 / 3 : ℝ) - 1 = -(1 / 3 : ℝ) by norm_num]; ring
  have hpt_bud : ∀ u, 0 < u → (3 / 4 : ℝ) * e u ≤ (I / 3) * u ^ (-(2 / 3 : ℝ)) - deriv 𝒜 u := by
    intro u hu
    have hbu := hb_pos u hu
    have h11u := h11.2.2.2.2.2.1 u hu
    have hg_eq : g u = deriv z u := by dsimp [g]; unfold Units.GZ; rw [ite_eq_left hu]
    set γ : ℝ := (3 / 2 : ℝ) * u * deriv b u / b u
    have hquad_γ : 2 * γ - γ ^ 2 ≤ 1 := by nlinarith [sq_nonneg (1 - γ)]
    have hpow1 : u ^ (-(4 / 3 : ℝ)) * u = u ^ (-(1 / 3 : ℝ)) := by
      rw [← Real.rpow_add_one hu.ne']; congr 1; norm_num
    have hpow2 : u ^ (-(4 / 3 : ℝ)) * u ^ 2 = u ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_natCast u 2, ← Real.rpow_add hu]; congr 1; norm_num
    have hpow3 : u ^ (-(4 / 3 : ℝ)) * u ^ (2 / 3 : ℝ) = u ^ (-(2 / 3 : ℝ)) := by
      rw [← Real.rpow_add hu]; congr 1; norm_num
    have halg : (3 / 4 : ℝ) * u ^ (2 / 3 : ℝ) * (-2 * d2 b u - deriv b u ^ 2 / b u) =
        (1 / 3 : ℝ) * u ^ (-(4 / 3 : ℝ)) * b u * (2 * γ - γ ^ 2) - deriv 𝒜 u := by
      rw [(h𝒜_hd u hu).deriv]
      dsimp [γ]
      have hA1 : (1 / 3 : ℝ) * u ^ (-(4 / 3 : ℝ)) * b u * (2 * ((3 / 2 : ℝ) * u * deriv b u / b u)) =
          u ^ (-(1 / 3 : ℝ)) * deriv b u := by
        calc
          _ = (u ^ (-(4 / 3 : ℝ)) * u) * deriv b u * (b u / b u) := by ring
          _ = u ^ (-(1 / 3 : ℝ)) * deriv b u := by rw [hpow1, div_self hbu.ne', mul_one]
      have hA2 : (1 / 3 : ℝ) * u ^ (-(4 / 3 : ℝ)) * b u * (((3 / 2 : ℝ) * u * deriv b u / b u) ^ 2) =
          (3 / 4 : ℝ) * u ^ (2 / 3 : ℝ) * (deriv b u ^ 2 / b u) := by
        calc
          _ = (3 / 4 : ℝ) * (u ^ (-(4 / 3 : ℝ)) * u ^ 2) * (deriv b u ^ 2 / b u) * (b u / b u) := by
            field_simp [hbu.ne']; ring
          _ = (3 / 4 : ℝ) * u ^ (2 / 3 : ℝ) * (deriv b u ^ 2 / b u) := by
            rw [hpow2, div_self hbu.ne', mul_one]
      linarith
    have hstep1 : (3 / 4 : ℝ) * e u ≤ (3 / 4 : ℝ) * u ^ (2 / 3 : ℝ) * (-2 * d2 b u - deriv b u ^ 2 / b u) := by
      dsimp [e]; rw [hg_eq]
      have hcurv : ‖deriv z u‖ ^ 2 ≤ -2 * d2 b u - deriv b u ^ 2 / b u := by linarith [h11u.2.2.2.1]
      have hmul := mul_le_mul_of_nonneg_left hcurv (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4)
        (Real.rpow_nonneg hu.le (2 / 3 : ℝ)))
      linarith
    have hstep2 : (1 / 3 : ℝ) * u ^ (-(4 / 3 : ℝ)) * b u * (2 * γ - γ ^ 2) ≤
        (I / 3) * u ^ (-(2 / 3 : ℝ)) := by
      calc
        (1 / 3 : ℝ) * u ^ (-(4 / 3 : ℝ)) * b u * (2 * γ - γ ^ 2)
            ≤ (1 / 3 : ℝ) * u ^ (-(4 / 3 : ℝ)) * b u * 1 :=
          mul_le_mul_of_nonneg_left hquad_γ (by positivity)
        _ = (1 / 3 : ℝ) * u ^ (-(4 / 3 : ℝ)) * b u := mul_one _
        _ ≤ (1 / 3 : ℝ) * u ^ (-(4 / 3 : ℝ)) * (I * u ^ (2 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left (hb_le u hu) (by positivity)
        _ = (I / 3) * (u ^ (-(4 / 3 : ℝ)) * u ^ (2 / 3 : ℝ)) := by ring
        _ = (I / 3) * u ^ (-(2 / 3 : ℝ)) := by rw [hpow3]
    linarith
  have hbud_δ : ∀ δ ∈ Ioo (0 : ℝ) 1, (∫ u in Ioo δ 1, e u) ≤ (4 / 3 : ℝ) * I := by
    intro δ hδ
    have hsub : Icc δ 1 ⊆ Ioi 0 := fun u hu => lt_of_lt_of_le hδ.1 hu.1
    have he_int_δ : IntegrableOn e (Ioo δ 1) volume :=
      (he_cont_pos.mono hsub).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hrp_cont : ContinuousOn (fun u : ℝ => u ^ (-(2 / 3 : ℝ))) (Icc δ 1) :=
      continuousOn_id.rpow_const fun u (hu : u ∈ Icc δ 1) => Or.inl (hsub hu).ne'
    have hd𝒜_cont : ContinuousOn (deriv 𝒜) (Icc δ 1) := by
      have hdb_cont : ContinuousOn (deriv b) (Ioi 0) :=
        hb_cd2.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)
      have hd2b_cont : ContinuousOn (d2 b) (Ioi 0) := by
        have hcd1 : ContDiffOn ℝ 1 (deriv b) (Ioi 0) := hb_cd2.deriv_of_isOpen isOpen_Ioi (by norm_num)
        exact hcd1.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl
      have hc : ContinuousOn (fun u : ℝ =>
          u ^ (-(1 / 3 : ℝ)) * deriv b u + (3 / 2 : ℝ) * u ^ (2 / 3 : ℝ) * d2 b u) (Icc δ 1) :=
        ((continuousOn_id.rpow_const fun u (hu : u ∈ Icc δ 1) => Or.inl (hsub hu).ne').mul (hdb_cont.mono hsub)).add
          ((continuousOn_const.mul (continuousOn_id.rpow_const fun u (hu : u ∈ Icc δ 1) => Or.inl (hsub hu).ne')).mul
            (hd2b_cont.mono hsub))
      exact hc.congr fun u hu => (h𝒜_hd u (hsub hu)).deriv
    have hrhs_int : IntegrableOn (fun u => (I / 3) * u ^ (-(2 / 3 : ℝ)) - deriv 𝒜 u) (Ioo δ 1) volume :=
      ((hrp_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self).const_mul (I / 3)).sub
        (hd𝒜_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    have hle := setIntegral_mono_on (he_int_δ.const_mul (3 / 4 : ℝ)) hrhs_int measurableSet_Ioo
      fun u hu => hpt_bud u (hδ.1.trans hu.1)
    rw [integral_const_mul, integral_sub
      ((hrp_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self).const_mul (I / 3))
      (hd𝒜_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self),
      integral_const_mul, integral_Ioo_rpow_neg_two_thirds hδ.1 hδ.2] at hle
    have hftc : (∫ u in Ioo δ 1, deriv 𝒜 u) = 𝒜 1 - 𝒜 δ := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hδ.2.le]
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ (hd𝒜_cont.intervalIntegrable_of_Icc hδ.2.le)
      intro u hu
      rw [uIcc_of_le hδ.2.le] at hu
      exact (h𝒜_hd u (hsub hu)).congr_deriv (h𝒜_hd u (hsub hu)).deriv.symm
    rw [hftc] at hle
    have h𝒜1_nn : 0 ≤ 𝒜 1 := (h𝒜_bounds 1 zero_lt_one).1
    have h𝒜δ_le : 𝒜 δ ≤ I * δ ^ (1 / 3 : ℝ) := (h𝒜_bounds δ hδ.1).2
    linarith
  -- Pass δ ↓ 0 via monotone convergence on lintegral
  have he_lin_le : (∫⁻ u, ENNReal.ofReal (e u) ∂du) ≤ ENNReal.ofReal ((4 / 3 : ℝ) * I) := by
    have hunion : Ioo (0 : ℝ) 1 = ⋃ n : ℕ, Ioo (((n : ℝ) + 2)⁻¹) 1 := by
      ext u
      simp only [mem_Ioo, mem_iUnion]
      constructor
      · rintro ⟨hu0, hu1⟩
        obtain ⟨n, hn⟩ := exists_nat_gt u⁻¹
        refine ⟨n, ?_, hu1⟩
        exact (inv_lt_comm₀ hu0 (by positivity)).mp (by linarith)
      · rintro ⟨n, h1, h2⟩
        exact ⟨lt_trans (by positivity) h1, h2⟩
    have hmono : Monotone (fun n : ℕ => Ioo (((n : ℝ) + 2)⁻¹) (1 : ℝ)) := by
      intro a b hab u hu
      refine ⟨lt_of_le_of_lt ?_ hu.1, hu.2⟩
      exact inv_anti₀ (by positivity) (by have : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab; linarith)
    have hset_sup : (∫⁻ u, ENNReal.ofReal (e u) ∂du) =
        ⨆ n : ℕ, ∫⁻ u in Ioo (((n : ℝ) + 2)⁻¹) (1 : ℝ), ENNReal.ofReal (e u) := by
      let g : ℕ → ℝ → ℝ≥0∞ := fun n =>
        (Ioo (((n : ℝ) + 2)⁻¹) (1 : ℝ)).indicator fun u => ENNReal.ofReal (e u)
      have hg_aem : ∀ n, AEMeasurable (g n) volume := fun n => by
        let a : ℝ := ((n : ℝ) + 2)⁻¹
        have ha : 0 < a := by positivity
        have hcont_c : ContinuousOn e (Icc a 1) :=
          he_cont_pos.mono fun u (hu : u ∈ Icc a 1) => lt_of_lt_of_le ha hu.1
        have hmeas_c : Measurable ((Icc a 1).indicator e) :=
          measurable_indicator_of_continuousOn_isClosed isClosed_Icc hcont_c
        have heq : g n = (Ioo a 1).indicator fun u => ENNReal.ofReal ((Icc a 1).indicator e u) := by
          ext u
          dsimp [g, a]
          by_cases hu : u ∈ Ioo (((n : ℝ) + 2)⁻¹) 1
          · rw [indicator_of_mem hu, indicator_of_mem hu, indicator_of_mem (Ioo_subset_Icc_self hu)]
          · rw [indicator_of_notMem hu, indicator_of_notMem hu]
        rw [heq]
        exact (hmeas_c.ennreal_ofReal.indicator measurableSet_Ioo).aemeasurable
      have hg_mono : ∀ᵐ u ∂volume, Monotone fun n => g n u := ae_of_all _ fun u a b hab => by
        dsimp [g]
        by_cases ha : u ∈ Ioo (((a : ℝ) + 2)⁻¹) 1
        · rw [indicator_of_mem ha, indicator_of_mem (hmono hab ha)]
        · rw [indicator_of_notMem ha]; exact zero_le
      have hsup_eq : ∀ u : ℝ,
          (Ioo (0 : ℝ) 1).indicator (fun t => ENNReal.ofReal (e t)) u = ⨆ n : ℕ, g n u := fun u => by
        by_cases hu : u ∈ Ioo (0 : ℝ) 1
        · rw [indicator_of_mem hu]
          rw [hunion, mem_iUnion] at hu
          rcases hu with ⟨n₀, hn₀⟩
          refine le_antisymm ?_ (iSup_le fun n => ?_)
          · exact le_iSup_of_le n₀ (by dsimp [g]; rw [indicator_of_mem hn₀])
          · dsimp [g]
            by_cases hn : u ∈ Ioo (((n : ℝ) + 2)⁻¹) 1
            · rw [indicator_of_mem hn]
            · rw [indicator_of_notMem hn]; exact zero_le
        · rw [indicator_of_notMem hu]
          symm
          refine le_antisymm (iSup_le fun n => ?_) zero_le
          dsimp [g]
          have hnot : u ∉ Ioo (((n : ℝ) + 2)⁻¹) 1 :=
            fun hm => hu (hunion ▸ mem_iUnion.mpr ⟨n, hm⟩)
          rw [indicator_of_notMem hnot]
      rw [← lintegral_indicator measurableSet_Ioo]
      simp_rw [hsup_eq]
      rw [lintegral_iSup' hg_aem hg_mono]
      congr 1; ext n
      exact lintegral_indicator measurableSet_Ioo _
    rw [hset_sup]
    refine iSup_le fun n => ?_
    set δ : ℝ := ((n : ℝ) + 2)⁻¹
    have hδ0 : 0 < δ := by positivity
    have hδ1 : δ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    have hsub : Icc δ 1 ⊆ Ioi 0 := fun u hu => lt_of_lt_of_le hδ0 hu.1
    have he_int_n : IntegrableOn e (Ioo δ 1) volume :=
      (he_cont_pos.mono hsub).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have he_nn : ∀ᵐ u ∂(volume.restrict (Ioo δ 1)), 0 ≤ e u :=
      ae_restrict_of_forall_mem measurableSet_Ioo fun u hu =>
        mul_nonneg (Real.rpow_nonneg (hδ0.trans hu.1).le _) (sq_nonneg _)
    rw [← ofReal_integral_eq_lintegral_ofReal he_int_n he_nn]
    exact ENNReal.ofReal_le_ofReal (hbud_δ δ ⟨hδ0, hδ1⟩)
  have he_aem : AEStronglyMeasurable e du :=
    (he_cont_pos.mono fun u (hu : u ∈ Ioo (0 : ℝ) 1) => hu.1).aestronglyMeasurable measurableSet_Ioo
  have he_nn_du : ∀ᵐ u ∂du, 0 ≤ e u :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun u hu =>
      mul_nonneg (Real.rpow_nonneg hu.1.le _) (sq_nonneg _)
  have he_int : Integrable e du := by
    refine ⟨he_aem, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal he_nn_du]
    exact he_lin_le.trans_lt ENNReal.ofReal_lt_top
  have he_bud : (∫ u, e u ∂du) ≤ (4 / 3 : ℝ) * I := by
    have h := he_lin_le
    rw [← ofReal_integral_eq_lintegral_ofReal he_int he_nn_du] at h
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h
  -- 4. Unweighted L¹ budget via weighted AM-GM
  have hnorm_g_int_and_bud : Integrable (fun u => ‖g u‖) du ∧ (∫ u, ‖g u‖ ∂du) ≤ 2 * Real.sqrt I := by
    set c0 : ℝ := 3 / (2 * Real.sqrt I)
    have hc0_pos : 0 < c0 := by positivity
    obtain ⟨hrp_int, hrp_val⟩ := integrable_Ioo_rpow_neg_two_thirds
    have hdom_int : Integrable (fun u : ℝ => (c0 / 2) * e u + (1 / (2 * c0)) * u ^ (-(2 / 3 : ℝ))) du :=
      (he_int.const_mul (c0 / 2)).add (hrp_int.const_mul (1 / (2 * c0)))
    have hdom_le : ∀ᵐ u ∂du, ‖g u‖ ≤ (c0 / 2) * e u + (1 / (2 * c0)) * u ^ (-(2 / 3 : ℝ)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hu0 : 0 < u := hu.1
      have hsq : 0 ≤ (c0 * u ^ (1 / 3 : ℝ) * ‖g u‖ - u ^ (-(1 / 3 : ℝ))) ^ 2 := sq_nonneg _
      have hp1 : (u ^ (1 / 3 : ℝ)) ^ 2 = u ^ (2 / 3 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]; congr 1; norm_num
      have hp2 : (u ^ (-(1 / 3 : ℝ))) ^ 2 = u ^ (-(2 / 3 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]; congr 1; norm_num
      have hp3 : u ^ (1 / 3 : ℝ) * u ^ (-(1 / 3 : ℝ)) = 1 := by
        rw [← Real.rpow_add hu0, show (1 / 3 : ℝ) + -(1 / 3 : ℝ) = 0 by norm_num, Real.rpow_zero]
      have hexp : 2 * c0 * ‖g u‖ ≤ c0 ^ 2 * e u + u ^ (-(2 / 3 : ℝ)) := by
        dsimp [e]
        have hrel : (c0 * u ^ (1 / 3 : ℝ) * ‖g u‖ - u ^ (-(1 / 3 : ℝ))) ^ 2 =
            c0 ^ 2 * (u ^ (1 / 3 : ℝ)) ^ 2 * ‖g u‖ ^ 2 -
            2 * c0 * (u ^ (1 / 3 : ℝ) * u ^ (-(1 / 3 : ℝ))) * ‖g u‖ + (u ^ (-(1 / 3 : ℝ))) ^ 2 := by ring
        rw [hp1, hp2, hp3, mul_one] at hrel
        linarith
      have hdiv := div_le_div_of_nonneg_right hexp (by positivity : (0 : ℝ) ≤ 2 * c0)
      have hl : 2 * c0 * ‖g u‖ / (2 * c0) = ‖g u‖ := mul_div_cancel_left₀ _ (by positivity)
      have hr : (c0 ^ 2 * e u + u ^ (-(2 / 3 : ℝ))) / (2 * c0) =
          (c0 / 2) * e u + (1 / (2 * c0)) * u ^ (-(2 / 3 : ℝ)) := by
        field_simp [hc0_pos.ne']
      linarith
    have hnorm_int : Integrable (fun u => ‖g u‖) du := by
      refine hdom_int.mono' ((hg_cont_pos.mono fun u (hu : u ∈ Ioo (0 : ℝ) 1) => hu.1).norm.aestronglyMeasurable measurableSet_Ioo) ?_
      filter_upwards [hdom_le] with u hu
      rwa [Real.norm_of_nonneg (norm_nonneg _)]
    have hbud : (∫ u, ‖g u‖ ∂du) ≤ 2 * Real.sqrt I := by
      calc
        (∫ u, ‖g u‖ ∂du) ≤ ∫ u, ((c0 / 2) * e u + (1 / (2 * c0)) * u ^ (-(2 / 3 : ℝ))) ∂du :=
          integral_mono_ae hnorm_int hdom_int hdom_le
        _ = (c0 / 2) * (∫ u, e u ∂du) + (1 / (2 * c0)) * (∫ u, u ^ (-(2 / 3 : ℝ)) ∂du) := by
          rw [integral_add (he_int.const_mul _) (hrp_int.const_mul _),
            integral_const_mul, integral_const_mul]
        _ ≤ (c0 / 2) * ((4 / 3 : ℝ) * I) + (1 / (2 * c0)) * 3 := by
          rw [hrp_val]
          have hmul := mul_le_mul_of_nonneg_left he_bud (by positivity : (0 : ℝ) ≤ c0 / 2)
          linarith
        _ = 2 * Real.sqrt I := by
          have hsqI : Real.sqrt I ^ 2 = I := Real.sq_sqrt hI_pos.le
          have hsI_ne : Real.sqrt I ≠ 0 := (Real.sqrt_pos.mpr hI_pos).ne'
          have hc0_mul : c0 * Real.sqrt I = 3 / 2 := by
            dsimp [c0]; rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hsI_ne]
          have h1 : (c0 / 2) * ((4 / 3 : ℝ) * I) = Real.sqrt I := by
            calc
              (c0 / 2) * ((4 / 3 : ℝ) * I) = (2 / 3 : ℝ) * c0 * I := by ring
              _ = (2 / 3 : ℝ) * c0 * Real.sqrt I ^ 2 := by rw [hsqI]
              _ = (2 / 3 : ℝ) * (c0 * Real.sqrt I) * Real.sqrt I := by ring
              _ = (2 / 3 : ℝ) * (3 / 2 : ℝ) * Real.sqrt I := by rw [hc0_mul]
              _ = Real.sqrt I := by ring
          have h2 : (1 / (2 * c0)) * 3 = Real.sqrt I := by
            rw [one_div, mul_comm, ← div_eq_mul_inv, div_eq_iff (by positivity : (2 : ℝ) * c0 ≠ 0)]
            linarith [hc0_mul]
          linarith
    exact ⟨hnorm_int, hbud⟩
  -- 5. Bochner FTC (`IntervalPrimitive z g`)
  have hg_int : Integrable g du :=
    hnorm_g_int_and_bud.1.mono'
      ((hg_cont_pos.mono fun u (hu : u ∈ Ioo (0 : ℝ) 1) => hu.1).aestronglyMeasurable measurableSet_Ioo)
      (ae_of_all _ fun _ => le_rfl)
  have hprim : IntervalPrimitive z g := by
    refine ⟨h7.1.mono fun u (hu : u ∈ Icc (0 : ℝ) 1) => hu.1, hg_int, ?_⟩
    intro s t hs0 hst ht1
    have hsub_int : IntegrableOn g (Ioo s t) volume :=
      hg_int.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo hs0 ht1) le_rfl)
    refine ⟨hsub_int, ?_⟩
    have hpos_ftc : ∀ a b : ℝ, 0 < a → a ≤ b → b ≤ 1 → (∫ u in Ioo a b, g u) = z b - z a := by
      intro a b ha0 hab hb1
      have hderiv : ∀ u ∈ uIcc a b, HasDerivAt z (g u) u := by
        intro u hu
        rw [uIcc_of_le hab] at hu
        have hu0 : 0 < u := lt_of_lt_of_le ha0 hu.1
        have hdz : HasDerivAt z (deriv z u) u :=
          ((h7.2.1 u hu0).differentiableWithinAt one_ne_zero |>.differentiableAt (Ioi_mem_nhds hu0)).hasDerivAt
        have hgeq : g u = deriv z u := by dsimp [g]; unfold Units.GZ; rw [ite_eq_left hu0]
        rwa [hgeq]
      have hcont_g : ContinuousOn g (Icc a b) := hg_cont_pos.mono fun u (hu : u ∈ Icc a b) => lt_of_lt_of_le ha0 hu.1
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont_g.intervalIntegrable_of_Icc hab)
    rcases eq_or_lt_of_le hs0 with rfl | hs_pos
    · rcases eq_or_lt_of_le hst with rfl | ht_pos
      · simp
      · -- s = 0 < t ≤ 1: let s_n = t / (n + 2) → 0⁺
        let sseq : ℕ → ℝ := fun n => t / ((n : ℝ) + 2)
        have hs_pos_n (n : ℕ) : 0 < sseq n := div_pos ht_pos (by positivity)
        have hs_le_t (n : ℕ) : sseq n ≤ t :=
          (div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)).mpr (by nlinarith)
        have hs_lim : Tendsto sseq atTop (𝓝[≥] (0 : ℝ)) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, Eventually.of_forall fun n => (hs_pos_n n).le⟩
          have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) atTop (𝓝 (0 : ℝ)) :=
            tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa [sseq, div_eq_mul_inv] using h1.const_mul t
        have hrhs_lim : Tendsto (fun n => z t - z (sseq n)) atTop (𝓝 (z t - z 0)) := by
          have hz0 : ContinuousWithinAt z (Ici 0) 0 := h7.1 0 (mem_Ici.mpr le_rfl)
          exact tendsto_const_nhds.sub (hz0.tendsto.comp hs_lim)
        have hlhs_lim : Tendsto (fun n => ∫ u in Ioo (sseq n) t, g u) atTop (𝓝 (∫ u in Ioo 0 t, g u)) := by
          have hrew_n (n : ℕ) : (∫ u in Ioo (sseq n) t, g u) =
              ∫ u, (Ioo (sseq n) t).indicator g u ∂du := by
            rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
              inter_eq_left.mpr (Ioo_subset_Ioo (hs_pos_n n).le ht1)]
          have hrew_0 : (∫ u in Ioo (0 : ℝ) t, g u) = ∫ u, (Ioo (0 : ℝ) t).indicator g u ∂du := by
            rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
              inter_eq_left.mpr (Ioo_subset_Ioo_right ht1)]
          simp_rw [hrew_n]
          rw [hrew_0]
          refine tendsto_integral_of_dominated_convergence (fun u => ‖g u‖)
            (fun n => hg_int.aestronglyMeasurable.indicator measurableSet_Ioo)
            hnorm_g_int_and_bud.1
            (fun n => ae_of_all _ fun u => norm_indicator_le_norm_self g u) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
          by_cases hut : u < t
          · obtain ⟨N, hN⟩ := exists_nat_gt (t / u)
            refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
            have hlt : sseq n < u := by
              dsimp [sseq]
              rw [div_lt_iff₀ (by positivity)]
              have h1 : t / u < (n : ℝ) + 2 := by
                have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
                linarith
              have h2 := (div_lt_iff₀ hu.1).mp h1
              linarith
            rw [indicator_of_mem (show u ∈ Ioo (sseq n) t from ⟨hlt, hut⟩),
              indicator_of_mem (show u ∈ Ioo 0 t from ⟨hu.1, hut⟩)]
          · rw [indicator_of_notMem (show u ∉ Ioo 0 t from fun hm => hut hm.2)]
            refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
            dsimp only
            rw [indicator_of_notMem (show u ∉ Ioo (sseq n) t from fun hm => hut hm.2)]
        have heq_n : (fun n => ∫ u in Ioo (sseq n) t, g u) = fun n => z t - z (sseq n) :=
          funext fun n => hpos_ftc (sseq n) t (hs_pos_n n) (hs_le_t n) ht1
        rw [heq_n] at hlhs_lim
        exact tendsto_nhds_unique hlhs_lim hrhs_lim
    · exact hpos_ftc s t hs_pos hst ht1
  exact ⟨hprim, he_int, he_bud, hnorm_g_int_and_bud.1, hnorm_g_int_and_bud.2, hg0, hg_ge_m⟩

end
end LiebOxford.Blueprint.C0.Y
