import LO_T2O_GEO_Common

/-! Proof of Lemma S13 of the Supplemental Material (smoothed clamp): a continuously differentiable clamp. Its two ramps use one thousandth
of the reciprocal-radius interval each. The resulting loss fits within the numerical
margin of the local energy estimate. -/

open MeasureTheory Set
open scoped Classical ENNReal Gradient
open LiebOxford (R3)
open LiebOxford.Blueprint.C0

namespace LiebOxford.Blueprint.T2O.GEO

noncomputable section

theorem contDiff_reciprocal {r : R3 → ℝ} (hr : ContDiff ℝ 1 r) (hp : ∀ w, 0 < r w) :
    ContDiff ℝ 1 (fun w => (r w)⁻¹) :=
  contDiff_iff_contDiffAt.mpr fun w => hr.contDiffAt.inv (hp w).ne'

theorem norm_gradient_eq_fderiv (h : R3 → ℝ) (w : R3) :
    ‖∇ h w‖ = ‖fderiv ℝ h w‖ :=
  (InnerProductSpace.toDual ℝ R3).symm.norm_map _

private theorem reciprocal_grad_le {r : R3 → ℝ} (hr : ContDiff ℝ 1 r)
    (hp : ∀ w, 0 < r w) (hgrad : ∀ w, ‖∇ r w‖ ≤ 1) (w : R3) :
    ‖∇ (fun x => (r x)⁻¹) w‖ ≤ (r w)⁻¹ ^ 2 := by
  have hfd : HasFDerivAt (fun x => (r x)⁻¹) (-(r w ^ 2)⁻¹ • fderiv ℝ r w) w := by
    refine ((hasDerivAt_inv (hp w).ne').comp_hasFDerivAt w
      (hr.differentiable one_ne_zero w).hasFDerivAt).congr_fderiv ?_
    ext u
    simp
  rw [norm_gradient_eq_fderiv, hfd.fderiv, norm_smul, norm_neg,
    Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _)), ← norm_gradient_eq_fderiv]
  rw [inv_pow]
  exact mul_le_of_le_one_right (inv_nonneg.mpr (sq_nonneg _)) (hgrad w)

private theorem unstable_witness {r : R3 → ℝ} (hp : ∀ w, 0 < r w) {y : R3}
    (hy : y ∉ goodSet r) :
    ∃ z : R3, ‖z - y‖ ≤ 4 * r y ∧
      (r z < (1 - oEps) * r y ∨ (1 + oEps) * r y < r z) := by
  simp only [goodSet, stableSet, mem_ofPred_eq] at hy
  push Not at hy
  obtain ⟨z, hd, hz⟩ := hy
  refine ⟨z, hd, ?_⟩
  by_contra! h
  exact (not_le_of_gt hz) (abs_le.mpr
    ⟨by linarith only [(le_div_iff₀ (hp y)).mpr h.1],
      by linarith only [(div_le_iff₀ (hp y)).mpr h.2]⟩)

private theorem reciprocal_interval {R s : ℝ} (hR : 0 < R) (hs : 0 < s)
    (h : s < (1 - oEps) * R ∨ (1 + oEps) * R < s) :
    ∃ a b : ℝ, (((1 + oEps) * R)⁻¹ ≤ a) ∧ b ≤ ((1 - oEps) * R)⁻¹ ∧
      oEps / ((1 + oEps) * R) ≤ b - a ∧
      ((R⁻¹ ≤ a ∧ b ≤ s⁻¹) ∨ (s⁻¹ ≤ a ∧ b ≤ R⁻¹)) := by
  let lo := (1 - oEps) * R
  let hi := (1 + oEps) * R
  have hlo : 0 < lo := mul_pos one_sub_oEps_pos hR
  have hhi : 0 < hi := mul_pos one_add_oEps_pos hR
  have hRlo : lo ≤ R := by dsimp [lo]; nlinarith only [mul_nonneg oEps_pos.le hR.le]
  have hRhi : R ≤ hi := by dsimp [hi]; nlinarith only [mul_nonneg oEps_pos.le hR.le]
  have hlo_diff : lo⁻¹ - R⁻¹ = oEps / lo := by
    dsimp [lo]
    field_simp [hR.ne', one_sub_oEps_pos.ne']
    ring
  have hhi_diff : R⁻¹ - hi⁻¹ = oEps / hi := by
    dsimp [hi]
    field_simp [hR.ne', one_add_oEps_pos.ne']
    ring
  rcases h with hl | hu
  · refine ⟨R⁻¹, lo⁻¹, inv_anti₀ hR hRhi, le_rfl, ?_, Or.inl ⟨le_rfl, inv_anti₀ hs hl.le⟩⟩
    rw [hlo_diff]
    exact div_le_div_of_nonneg_left oEps_pos.le hlo (hRlo.trans hRhi)
  · exact ⟨hi⁻¹, R⁻¹, le_rfl, inv_anti₀ hlo hRlo, hhi_diff.ge,
      Or.inr ⟨inv_anti₀ hhi hu.le, le_rfl⟩⟩

private theorem exists_smooth_clamp {a b : ℝ} (hab : a < b) :
    ∃ H ψ : ℝ → ℝ, ContDiff ℝ 1 H ∧ Continuous ψ ∧
      (∀ s, HasDerivAt H (ψ s) s) ∧ Monotone H ∧
      (∀ s, 0 ≤ ψ s ∧ ψ s ≤ 1) ∧ (∀ s ∉ Icc a b, ψ s = 0) ∧
      (499 / 500) * (b - a) ≤ H b - H a := by
  let δ := (b - a) / 1000
  let ψ : ℝ → ℝ := fun s => max 0 (min 1 (min ((s - a) / δ) ((b - s) / δ)))
  let H : ℝ → ℝ := fun s => ∫ t in a..s, ψ t
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hc : Continuous ψ := by dsimp only [ψ]; fun_prop
  have hd (s : ℝ) : HasDerivAt H (ψ s) s :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable a s)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hderiv : deriv H = ψ := funext fun s => (hd s).deriv
  have hψ (s : ℝ) : 0 ≤ ψ s ∧ ψ s ≤ 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hzero (s : ℝ) (hs : s ∉ Icc a b) : ψ s = 0 := by
    dsimp only [ψ]
    apply max_eq_left
    apply (min_le_right _ _).trans
    rcases lt_or_ge s a with hsa | hsa
    · exact (min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hsa.le) hδ.le)
    · have hbs : b < s := lt_of_not_ge (fun h => hs ⟨hsa, h⟩)
      exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hbs.le) hδ.le)
  refine ⟨H, ψ, contDiff_one_iff_deriv.mpr ⟨fun s => (hd s).differentiableAt, hderiv ▸ hc⟩,
    hc, hd, monotone_of_deriv_nonneg (fun s => (hd s).differentiableAt)
      (fun s => hderiv.symm ▸ (hψ s).1), hψ, hzero, ?_⟩
  have hflat (s : ℝ) (hs : s ∈ Icc (a + δ) (b - δ)) : ψ s = 1 := by
    have hl : 1 ≤ (s - a) / δ := (le_div_iff₀ hδ).mpr (by linarith only [hs.1])
    have hu : 1 ≤ (b - s) / δ := (le_div_iff₀ hδ).mpr (by linarith only [hs.2])
    dsimp only [ψ]
    rw [min_eq_left (le_min hl hu), max_eq_right zero_le_one]
  have hmid : a + δ ≤ b - δ := by dsimp [δ]; linarith
  have hcalc : (∫ s in Icc (a + δ) (b - δ), ψ s) = (499 / 500) * (b - a) := by
    rw [setIntegral_congr_fun measurableSet_Icc hflat, setIntegral_const, measureReal_def,
      Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hmid), smul_eq_mul, mul_one]
    dsimp [δ]
    ring
  have hmul : Icc (a + δ) (b - δ) ⊆ Icc a b :=
    Icc_subset_Icc (by linarith) (by linarith)
  rw [← hcalc]
  have hmono : (∫ s in Icc (a + δ) (b - δ), ψ s) ≤ ∫ s in Icc a b, ψ s :=
    setIntegral_mono_set hc.continuousOn.integrableOn_Icc
      (ae_of_all _ fun s => (hψ s).1) (.of_forall hmul)
  simpa only [H, intervalIntegral.integral_same, sub_zero, intervalIntegral.integral_of_le hab.le,
    integral_Icc_eq_integral_Ioc] using hmono

/-- A bad observation admits a smooth test joining the two reciprocal-radius values.
The upper gradient vanishes off the band and is bounded by its reciprocal-square floor. -/
theorem exists_variation_test {r : R3 → ℝ} (hr : ContDiff ℝ 1 r)
    (hp : ∀ w, 0 < r w) (hgrad : ∀ w, ‖∇ r w‖ ≤ 1) {y : R3} (hy : y ∉ goodSet r) :
    ∃ (z : R3) (h g : R3 → ℝ), ‖z - y‖ ≤ 4 * r y ∧ ContDiff ℝ 1 h ∧ Continuous g ∧
      (∀ w, ‖fderiv ℝ h w‖ ≤ g w) ∧
      (∀ w, g w ≤ (((1 - oEps) * r y)⁻¹) ^ 2) ∧
      (∀ w, g w ≤ ‖∇ (fun x => (r x)⁻¹) w‖) ∧
      (∀ w, r w ∉ Icc ((1 - oEps) * r y) ((1 + oEps) * r y) → g w = 0) ∧
      (499 / 500) * (oEps / ((1 + oEps) * r y)) ≤ |h z - h y| := by
  let lo := (1 - oEps) * r y
  let hi := (1 + oEps) * r y
  let q := fun w => (r w)⁻¹
  have hlo : 0 < lo := mul_pos one_sub_oEps_pos (hp y)
  have hhi : 0 < hi := mul_pos one_add_oEps_pos (hp y)
  obtain ⟨z, hzy, hz⟩ := unstable_witness hp hy
  obtain ⟨a, b, ha, hb, hgap, horder⟩ := reciprocal_interval (hp y) (hp z) hz
  have hab : a < b := sub_pos.mp ((div_pos oEps_pos hhi).trans_le hgap)
  obtain ⟨H, ψ, hH, hψ, hd, hmono, hψ01, hzero, hdiff⟩ := exists_smooth_clamp hab
  let h := H ∘ q
  let g := fun w => ψ (q w) * ‖fderiv ℝ q w‖
  have hq : ContDiff ℝ 1 q := contDiff_reciprocal hr hp
  have hband (w : R3) (hw : q w ∈ Icc a b) : r w ∈ Icc lo hi := by
    refine ⟨?_, ?_⟩
    · simpa only [q, inv_inv] using inv_anti₀ (inv_pos.mpr (hp w)) (hw.2.trans hb)
    · simpa only [q, inv_inv] using inv_anti₀ (inv_pos.mpr hhi) (ha.trans hw.1)
  have hgz (w : R3) (hw : r w ∉ Icc lo hi) : g w = 0 := by
    dsimp only [g]
    rw [hzero _ (fun h => hw (hband w h)), zero_mul]
  have hggrad (w : R3) : g w ≤ ‖∇ q w‖ := by
    rw [norm_gradient_eq_fderiv]
    exact mul_le_of_le_one_left (norm_nonneg _) (hψ01 _).2
  refine ⟨z, h, g, hzy, hH.comp hq, (hψ.comp hq.continuous).mul (hq.continuous_fderiv one_ne_zero).norm,
    ?_, ?_, hggrad, hgz, ?_⟩
  · intro w
    have hw : HasFDerivAt h (ψ (q w) • fderiv ℝ q w) w := by
      refine ((hd (q w)).comp_hasFDerivAt w (hq.differentiable one_ne_zero w).hasFDerivAt).congr_fderiv ?_
      ext u
      simp
    rw [hw.fderiv, norm_smul, Real.norm_of_nonneg (hψ01 _).1]
  · intro w
    by_cases hw : r w ∈ Icc lo hi
    · exact (hggrad w).trans ((reciprocal_grad_le hr hp hgrad w).trans (inv_pow_le_of_le hlo hw.1 2))
    · rw [hgz w hw]
      exact sq_nonneg _
  · refine (mul_le_mul_of_nonneg_left hgap (by norm_num)).trans (hdiff.trans ?_)
    rcases horder with ⟨hya, hbz⟩ | ⟨hza, hby⟩
    · exact (sub_le_sub (hmono hbz) (hmono hya)).trans (le_abs_self _)
    · rw [abs_sub_comm]
      exact (sub_le_sub (hmono hby) (hmono hza)).trans (le_abs_self _)

end

end LiebOxford.Blueprint.T2O.GEO
