import LO_T2O_Statement

/-!
# Lemma S10: Occupancy Bound (`T2OOccupancyStatement`)

Proves `LiebOxford.Blueprint.T2O.LO.occupancy : T2OOccupancyStatement` (Lemma S10 of the
Supplemental Material). For any `TrialDensity`, any charge `u ∈ oWindow`, and any injective `N`-site
configuration `X` (`N > 0`), each counted site `X i` with `0 < ‖X i - z‖ < raw.r h u z`
satisfies `oGap u * (raw.r h u z)⁻¹ ^ 2 ≤ ‖siteResidualGradient h (X i) z‖`. Since the
winner cells of `T2L5ConfigStatement` partition space and contain their own poles, at least
`max (occCount (raw.r h u) X z - 1) 0` counted sites lose at `z`, yielding (B.1).
-/

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology Gradient BigOperators
open LiebOxford.Blueprint.OneSided
open LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)
open LiebOxford.Blueprint.T2
open LiebOxford.Blueprint.T2O

namespace LiebOxford.Blueprint.T2O.LO

noncomputable section

local notation "ν" => Units.raw.space

private lemma oWindow_subset_Ioo_one : oWindow ⊆ Ioo (0 : ℝ) 1 := by
  intro u hu
  unfold oWindow oZm oZp at hu
  exact ⟨by norm_num at hu; linarith [hu.1], by norm_num at hu; linarith [hu.2]⟩

private lemma primF_bulk_mono : MonotoneOn (primF bulkLaw) (Ioi 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ioi (0 : ℝ)) ?_ ?_ ?_
  · exact fun t ht => (C0.Z.primF_bulk_hasDerivAt ht).continuousAt.continuousWithinAt
  · rw [isOpen_Ioi.interior_eq]
    exact fun t ht => (C0.Z.primF_bulk_hasDerivAt ht).differentiableAt.differentiableWithinAt
  · rw [isOpen_Ioi.interior_eq]
    intro t ht
    rw [(C0.Z.primF_bulk_hasDerivAt ht).deriv]
    exact OneSided.S.bulkLaw_nonneg t

private lemma oGap_nonneg {u : ℝ} (hu : u ∈ oWindow) : 0 ≤ oGap u := by
  have hu0 : 0 ≤ u := (oWindow_subset_Ioo_one hu).1.le
  have hF := C0.Z.l13Law.2.2.2.2.2.2.2.1 u hu0
  have hle1 : primF bulkLaw u ≤ 1 := hF.2.trans (min_le_left _ _)
  unfold oGap
  linarith

private lemma siteResidualGradient_norm_ge {h : R3 → ℝ} {cap decay : ℝ}
    (ht : TrialDensity h cap decay) {u : ℝ} (hu : u ∈ oWindow)
    {x z : R3} (hzx : z ≠ x) (hlt : ‖x - z‖ < raw.r h u z) :
    oGap u * (raw.r h u z)⁻¹ ^ 2 ≤ ‖siteResidualGradient h x z‖ := by
  have hh := ht.positive
  have hu01 := oWindow_subset_Ioo_one hu
  have hum : u ∈ Ioo 0 (raw.mass h) := ⟨hu01.1, hu01.2.trans_le ht.mass_ge_one⟩
  set d : ℝ := ‖x - z‖
  set r : ℝ := raw.r h u z
  have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hzx.symm)
  obtain ⟨_, _, _, hr_pos, hMr, _⟩ := (C0.X.l4 hh).2.2.1 u hum z
  obtain ⟨hM_mono, hM_bij, _⟩ := (C0.X.l4 hh).1 z
  set m : ℝ := raw.M h z d
  have hm_pos : 0 < m := (hM_bij.mapsTo hd).1
  have hm_lt_u : m < u := hMr ▸ hM_mono hd hr_pos hlt
  have hFm_le_Fu : primF bulkLaw m ≤ primF bulkLaw u :=
    primF_bulk_mono hm_pos hu01.1 hm_lt_u.le
  have hgap_le : oGap u ≤ 1 - primF bulkLaw m := by
    unfold oGap
    linarith
  set ω : R3 := d⁻¹ • (x - z)
  have hω_norm : ‖ω‖ = 1 := by
    dsimp [ω]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le), inv_mul_cancel₀ hd.ne']
  have hω_inner : inner ℝ ω ω = 1 := by
    rw [real_inner_self_eq_norm_sq, hω_norm, one_pow]
  have hxz_eq : x - z = d • ω := by
    dsimp [ω]
    rw [smul_smul, mul_inv_cancel₀ hd.ne', one_smul]
  have hcoul : coulombGradient x z = (1 / d ^ 2) • ω := by
    unfold coulombGradient
    rw [ite_eq_right hzx, norm_sub_rev z x]
    have hzx_eq : z - x = -(d • ω) := by rw [← hxz_eq, neg_sub]
    rw [hzx_eq, smul_neg, neg_smul, neg_neg, smul_smul]
    congr 1
    change (d ^ 3)⁻¹ * d = 1 / d ^ 2
    field_simp [hd.ne']
  have hEq_z : siteTrial h x =ᶠ[𝓝 z] sitePot (raw.dxDensity h) bulkLaw x := by
    filter_upwards [(isOpen_ne (x := x)).mem_nhds hzx] with w hw
    exact ite_eq_right hw
  have hgrad_trial : ∇ (siteTrial h x) z = ∇ (sitePot (raw.dxDensity h) bulkLaw x) z := by
    unfold gradient
    rw [hEq_z.fderiv_eq]
  obtain ⟨_, _, _, _, _, _, _, _, hBulkGrad, _⟩ := C0.Z.l13 hh
  have hpot_grad : ∇ (sitePot (raw.dxDensity h) bulkLaw x) z =
      (primF bulkLaw m / d ^ 2) • ω +
        (3 * d * bulkLaw m) • (sphereMoment h z d - sphereMean h z d • ω) :=
    (hBulkGrad x z hzx.symm).gradient
  have hres_eq : siteResidualGradient h x z =
      ((1 - primF bulkLaw m) / d ^ 2) • ω +
        (3 * d * bulkLaw m) • (sphereMean h z d • ω - sphereMoment h z d) := by
    unfold siteResidualGradient
    rw [ite_eq_right hzx, hcoul, hgrad_trial, hpot_grad]
    rw [sub_add_eq_sub_sub, ← sub_smul, ← sub_div, sub_eq_add_neg, ← smul_neg, neg_sub]
  have hinner_eq : inner ℝ ω (siteResidualGradient h x z) =
      (1 - primF bulkLaw m) / d ^ 2 +
        (3 * d * bulkLaw m) * (sphereMean h z d - inner ℝ ω (sphereMoment h z d)) := by
    rw [hres_eq, inner_add_right, inner_smul_right, hω_inner, mul_one,
      inner_smul_right, inner_sub_right, inner_smul_right, hω_inner, mul_one]
  obtain ⟨_, _, _, _, _, h3d, _⟩ := C0.X.l3 hh
  obtain ⟨_, _, hP_eq, hV_eq, hV_lt_P, _⟩ := h3d z d hd
  have hmom_lt_mean : ‖sphereMoment h z d‖ < sphereMean h z d := by
    rw [hV_eq, hP_eq, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 3 * d ^ 2)] at hV_lt_P
    exact lt_of_mul_lt_mul_left hV_lt_P (by positivity : (0 : ℝ) ≤ 3 * d ^ 2)
  have hinner_mom_le : inner ℝ ω (sphereMoment h z d) ≤ sphereMean h z d := by
    calc inner ℝ ω (sphereMoment h z d)
        ≤ ‖ω‖ * ‖sphereMoment h z d‖ := real_inner_le_norm _ _
      _ = ‖sphereMoment h z d‖ := by rw [hω_norm, one_mul]
      _ ≤ sphereMean h z d := hmom_lt_mean.le
  have hterm2_nn : 0 ≤ (3 * d * bulkLaw m) * (sphereMean h z d - inner ℝ ω (sphereMoment h z d)) :=
    mul_nonneg (mul_nonneg (by positivity) (OneSided.S.bulkLaw_nonneg m)) (sub_nonneg.mpr hinner_mom_le)
  have hnorm_ge_frac : (1 - primF bulkLaw m) / d ^ 2 ≤ ‖siteResidualGradient h x z‖ := by
    calc (1 - primF bulkLaw m) / d ^ 2
        ≤ inner ℝ ω (siteResidualGradient h x z) := by linarith [hinner_eq, hterm2_nn]
      _ ≤ ‖ω‖ * ‖siteResidualGradient h x z‖ := real_inner_le_norm _ _
      _ = ‖siteResidualGradient h x z‖ := by rw [hω_norm, one_mul]
  have hinv_le : r⁻¹ ^ 2 ≤ (1 : ℝ) / d ^ 2 := by
    have h1 : r⁻¹ ≤ d⁻¹ := inv_anti₀ hd hlt.le
    have h2 : r⁻¹ ^ 2 ≤ d⁻¹ ^ 2 := pow_le_pow_left₀ (inv_nonneg.mpr hr_pos.le) h1 2
    simpa only [one_div, inv_pow] using h2
  have hgap_nn : 0 ≤ oGap u := oGap_nonneg hu
  calc oGap u * r⁻¹ ^ 2
      ≤ (1 - primF bulkLaw m) * ((1 : ℝ) / d ^ 2) :=
        mul_le_mul hgap_le hinv_le (sq_nonneg _) (hgap_nn.trans hgap_le)
    _ = (1 - primF bulkLaw m) / d ^ 2 := by ring
    _ ≤ ‖siteResidualGradient h x z‖ := hnorm_ge_frac

private lemma lintegral_finset_sum_aux {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) (f : ι → α → ℝ≥0∞) (hf : ∀ i ∈ s, Measurable (f i)) :
    (∫⁻ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : Measurable (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, Measurable (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left hfa, ih hfs]

/-- Lemma S10 (`T2OOccupancyStatement`): each counted non-winning site contributes at least
`oGap u ^ 2 * (raw.r h u z)⁻¹ ^ 4` to the losing gradient energy. -/
theorem occupancy : T2OOccupancyStatement := by
  intro h cap decay ht u hu N hN X hInj
  classical
  have h5c := T2.B.l5Config_of T2.A.trial ht hN X hInj
  obtain ⟨hWinInfo, hWinDisj, _, _, hIntInfo, _, _, _, hGradLe, _⟩ := h5c
  have hResGradMeas : Measurable (fun p : R3 × R3 => siteResidualGradient h p.1 p.2) :=
    (T2.A.trial ht).2.2.2.2.1
  have hgap_nn : 0 ≤ oGap u := oGap_nonneg hu
  -- Pointwise lower bound at every z : R3.
  have hpt : ∀ z : R3,
      (oGap u ^ 2 / 6) * ((raw.r h u z)⁻¹ ^ 4 * max (occCount (raw.r h u) X z - 1) 0) ≤
        (1 / 6) * ∑ i : Fin N,
          ((winnerCell h X i)ᶜ).indicator (fun w => ‖siteResidualGradient h (X i) w‖ ^ 2) z := by
    intro z
    let S : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => ‖X i - z‖ < raw.r h u z)
    let L : Finset (Fin N) := S.filter (fun i : Fin N => z ∉ winnerCell h X i)
    let Wset : Finset (Fin N) := S.filter (fun i : Fin N => z ∈ winnerCell h X i)
    have hW_card : Wset.card ≤ 1 := by
      refine Finset.card_le_one.mpr ?_
      intro i hi j hj
      by_contra hij
      have hdisj := hWinDisj hij
      exact Set.disjoint_left.mp hdisj (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
    have hS_split : S.card = Wset.card + L.card := by
      have hunion : Wset ∪ L = S := by
        ext i
        simp only [Finset.mem_union, Wset, L, Finset.mem_filter]
        tauto
      have hdisj : Disjoint Wset L := by
        rw [Finset.disjoint_left]
        intro i hiW hiL
        exact (Finset.mem_filter.mp hiL).2 (Finset.mem_filter.mp hiW).2
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    have hocc_eq : occCount (raw.r h u) X z = (S.card : ℝ) := by
      unfold occCount
      dsimp [S]
    have hmax_le : max (occCount (raw.r h u) X z - 1) 0 ≤ (L.card : ℝ) := by
      rw [hocc_eq]
      refine max_le ?_ (Nat.cast_nonneg _)
      have hnat : S.card ≤ 1 + L.card := by omega
      have hcast : (S.card : ℝ) ≤ (1 : ℝ) + (L.card : ℝ) := by exact_mod_cast hnat
      linarith
    have hterm_le : ∀ i ∈ L,
        oGap u ^ 2 * (raw.r h u z)⁻¹ ^ 4 ≤
          ((winnerCell h X i)ᶜ).indicator (fun w => ‖siteResidualGradient h (X i) w‖ ^ 2) z := by
      intro i hi
      have hiS : i ∈ S := (Finset.mem_filter.mp hi).1
      have hnotWin : z ∉ winnerCell h X i := (Finset.mem_filter.mp hi).2
      have hlt : ‖X i - z‖ < raw.r h u z := (Finset.mem_filter.mp hiS).2
      have hzx : z ≠ X i := fun heq => hnotWin (heq ▸ (hWinInfo i).2)
      have hgrad_ge := siteResidualGradient_norm_ge ht hu hzx hlt
      have hsq : (oGap u * (raw.r h u z)⁻¹ ^ 2) ^ 2 ≤ ‖siteResidualGradient h (X i) z‖ ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hgap_nn (sq_nonneg _)) hgrad_ge 2
      rw [indicator_of_mem (show z ∈ (winnerCell h X i)ᶜ from hnotWin)]
      calc oGap u ^ 2 * (raw.r h u z)⁻¹ ^ 4
          = (oGap u * (raw.r h u z)⁻¹ ^ 2) ^ 2 := by ring
        _ ≤ ‖siteResidualGradient h (X i) z‖ ^ 2 := hsq
    have hsum_L : oGap u ^ 2 * (raw.r h u z)⁻¹ ^ 4 * (L.card : ℝ) ≤
        ∑ i : Fin N,
          ((winnerCell h X i)ᶜ).indicator (fun w => ‖siteResidualGradient h (X i) w‖ ^ 2) z := by
      calc oGap u ^ 2 * (raw.r h u z)⁻¹ ^ 4 * (L.card : ℝ)
          = ∑ _i ∈ L, oGap u ^ 2 * (raw.r h u z)⁻¹ ^ 4 := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ i ∈ L,
              ((winnerCell h X i)ᶜ).indicator (fun w => ‖siteResidualGradient h (X i) w‖ ^ 2) z :=
            Finset.sum_le_sum hterm_le
        _ ≤ ∑ i : Fin N,
              ((winnerCell h X i)ᶜ).indicator (fun w => ‖siteResidualGradient h (X i) w‖ ^ 2) z := by
            refine Finset.sum_le_univ_sum_of_nonneg fun i => ?_
            exact indicator_nonneg (fun _ _ => sq_nonneg _) z
    have hnonneg_fac : 0 ≤ oGap u ^ 2 * (raw.r h u z)⁻¹ ^ 4 := by positivity
    calc (oGap u ^ 2 / 6) * ((raw.r h u z)⁻¹ ^ 4 * max (occCount (raw.r h u) X z - 1) 0)
        = (1 / 6) * (oGap u ^ 2 * (raw.r h u z)⁻¹ ^ 4 * max (occCount (raw.r h u) X z - 1) 0) := by ring
      _ ≤ (1 / 6) * (oGap u ^ 2 * (raw.r h u z)⁻¹ ^ 4 * (L.card : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmax_le hnonneg_fac) (by norm_num)
      _ ≤ (1 / 6) * ∑ i : Fin N,
            ((winnerCell h X i)ᶜ).indicator (fun w => ‖siteResidualGradient h (X i) w‖ ^ 2) z :=
          mul_le_mul_of_nonneg_left hsum_L (by norm_num)
  -- Integrate the pointwise bound in ℝ≥0∞.
  have hmeas_ind (i : Fin N) :
      Measurable (fun z : R3 => ENNReal.ofReal
        (((winnerCell h X i)ᶜ).indicator (fun w => ‖siteResidualGradient h (X i) w‖ ^ 2) z)) := by
    have hm1 : Measurable (fun w : R3 => ‖siteResidualGradient h (X i) w‖ ^ 2) :=
      ((hResGradMeas.comp (measurable_const.prodMk measurable_id)).norm).pow_const 2
    exact (hm1.indicator (hWinInfo i).1.compl).ennreal_ofReal
  have hlhs_eq :
      ENNReal.ofReal (oGap u ^ 2 / 6) *
          (∫⁻ z, ENNReal.ofReal ((raw.r h u z)⁻¹ ^ 4 * max (occCount (raw.r h u) X z - 1) 0) ∂ν) =
        ∫⁻ z, ENNReal.ofReal
          ((oGap u ^ 2 / 6) * ((raw.r h u z)⁻¹ ^ 4 * max (occCount (raw.r h u) X z - 1) 0)) ∂ν := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun z => ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
  have hrhs_eq :
      (∫⁻ z, ENNReal.ofReal ((1 / 6 : ℝ) * ∑ i : Fin N,
          ((winnerCell h X i)ᶜ).indicator (fun w => ‖siteResidualGradient h (X i) w‖ ^ 2) z) ∂ν) =
        ENNReal.ofReal ((1 / 6 : ℝ) * ∑ i : Fin N,
          ∫ y in (winnerCell h X i)ᶜ, ‖siteResidualGradient h (X i) y‖ ^ 2 ∂ν) := by
    have hrew : (fun z : R3 => ENNReal.ofReal ((1 / 6 : ℝ) * ∑ i : Fin N,
          ((winnerCell h X i)ᶜ).indicator (fun w => ‖siteResidualGradient h (X i) w‖ ^ 2) z)) =
        fun z => ENNReal.ofReal (1 / 6 : ℝ) * ∑ i : Fin N,
          ENNReal.ofReal
            (((winnerCell h X i)ᶜ).indicator (fun w => ‖siteResidualGradient h (X i) w‖ ^ 2) z) := by
      funext z
      rw [ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_sum_of_nonneg (fun i _ => indicator_nonneg (fun _ _ => sq_nonneg _) z)]
    rw [hrew, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_finset_sum_aux ν Finset.univ _ (fun i _ => hmeas_ind i)]
    have hterm (i : Fin N) :
        (∫⁻ z, ENNReal.ofReal
            (((winnerCell h X i)ᶜ).indicator (fun w => ‖siteResidualGradient h (X i) w‖ ^ 2) z) ∂ν) =
          ENNReal.ofReal (∫ y in (winnerCell h X i)ᶜ, ‖siteResidualGradient h (X i) y‖ ^ 2 ∂ν) := by
      have hind_eq : (fun z : R3 => ENNReal.ofReal
            (((winnerCell h X i)ᶜ).indicator (fun w => ‖siteResidualGradient h (X i) w‖ ^ 2) z)) =
          ((winnerCell h X i)ᶜ).indicator (fun z => ENNReal.ofReal (‖siteResidualGradient h (X i) z‖ ^ 2)) := by
        funext z
        by_cases hz : z ∈ (winnerCell h X i)ᶜ <;> simp [hz]
      rw [hind_eq, lintegral_indicator (hWinInfo i).1.compl,
        ← ofReal_integral_eq_lintegral_ofReal (hIntInfo i).2.2.2 (ae_of_all _ fun _ => sq_nonneg _)]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => integral_nonneg fun _ => sq_nonneg _),
      ← ENNReal.ofReal_mul (by norm_num)]
  calc ENNReal.ofReal (oGap u ^ 2 / 6) *
          (∫⁻ z, ENNReal.ofReal ((raw.r h u z)⁻¹ ^ 4 * max (occCount (raw.r h u) X z - 1) 0) ∂ν)
      = ∫⁻ z, ENNReal.ofReal
          ((oGap u ^ 2 / 6) * ((raw.r h u z)⁻¹ ^ 4 * max (occCount (raw.r h u) X z - 1) 0)) ∂ν := hlhs_eq
    _ ≤ ∫⁻ z, ENNReal.ofReal ((1 / 6 : ℝ) * ∑ i : Fin N,
          ((winnerCell h X i)ᶜ).indicator (fun w => ‖siteResidualGradient h (X i) w‖ ^ 2) z) ∂ν :=
        lintegral_mono fun z => ENNReal.ofReal_le_ofReal (hpt z)
    _ = ENNReal.ofReal ((1 / 6 : ℝ) * ∑ i : Fin N,
          ∫ y in (winnerCell h X i)ᶜ, ‖siteResidualGradient h (X i) y‖ ^ 2 ∂ν) := hrhs_eq
    _ ≤ ENNReal.ofReal (overlapLoss h X) := ENNReal.ofReal_le_ofReal hGradLe

end

end LiebOxford.Blueprint.T2O.LO

#print axioms LiebOxford.Blueprint.T2O.LO.occupancy
