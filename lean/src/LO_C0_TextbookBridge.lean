import LO1486_Quantum

/-!
# Marginal Density Bridge and Canonical `textbookCLO` Bound

Provides the minimal `MarginalDensity` and `textbookCLO` glue needed by `VerificationAudit_C0`
to connect `LO_C0_Final` to the canonical supremum definition of the Lieb–Oxford constant `C_LO`.
-/

open MeasureTheory
open scoped BigOperators ENNReal

namespace LiebOxford

/-- Equality of the sum of coordinate pushforwards with `volume.withDensity (ofReal ∘ ρ)` implies
`MarginalDensity N P ρ` for arbitrary integrable test products `ρ * f`. -/
theorem marginalDensity_of_map_sum {N : ℕ} {P : Measure (Fin N → R3)}
    [IsProbabilityMeasure P] {ρ : R3 → ℝ} (hρ : ∀ x, 0 ≤ ρ x)
    (h1 : Integrable ρ volume) (h43 : Integrable (fun x => ρ x ^ (4 / 3 : ℝ)) volume)
    (hm : (∑ i : Fin N, P.map (fun X => X i)) =
      volume.withDensity (fun x => ENNReal.ofReal (ρ x))) : MarginalDensity N P ρ := by
  classical
  refine ⟨inferInstance, hρ, h1, h43, ?_⟩
  intro f hf
  have hint : Integrable f (∑ i : Fin N, P.map (fun X => X i)) := by
    rw [hm, integrable_withDensity_iff_integrable_smul₀'
      h1.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simpa only [ENNReal.toReal_ofReal (hρ _), smul_eq_mul] using hf
  have hsum_int : ∀ (s : Finset (Fin N)) {g : Fin N → (Fin N → R3) → ℝ},
      (∀ i ∈ s, Integrable (g i) P) →
      Integrable (fun X => ∑ i ∈ s, g i X) P ∧
        (∫ X, (∑ i ∈ s, g i X) ∂P) = ∑ i ∈ s, ∫ X, g i X ∂P := by
    intro s g
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert a t hat ih =>
      intro hg
      obtain ⟨ht_i, ht_eq⟩ := ih fun i hi => hg i (Finset.mem_insert_of_mem hi)
      have ha_i := hg a (Finset.mem_insert_self a t)
      refine ⟨(ha_i.add ht_i).congr (ae_of_all _ fun X => (Finset.sum_insert hat).symm), ?_⟩
      rw [integral_congr_ae (ae_of_all _ fun X => Finset.sum_insert hat),
        integral_add ha_i ht_i, ht_eq, Finset.sum_insert hat]
  have hmeas_sum : ∀ (s : Finset (Fin N)),
      Integrable f (∑ i ∈ s, P.map (fun X => X i)) →
      (∀ i ∈ s, Integrable f (P.map (fun X => X i))) ∧
        (∫ x, f x ∂(∑ i ∈ s, P.map (fun X => X i))) =
          ∑ i ∈ s, ∫ x, f x ∂(P.map (fun X => X i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert a t hat ih =>
      intro hst
      rw [Finset.sum_insert hat] at hst ⊢
      have ha : Integrable f (P.map (fun X => X a)) := hst.left_of_add_measure
      have ht : Integrable f (∑ i ∈ t, P.map (fun X => X i)) := hst.right_of_add_measure
      obtain ⟨ht_all, ht_eq⟩ := ih ht
      refine ⟨fun i hi => ?_, ?_⟩
      · rcases Finset.mem_insert.mp hi with rfl | hit
        · exact ha
        · exact ht_all i hit
      · rw [integral_add_measure ha ht, ht_eq, Finset.sum_insert hat]
  obtain ⟨hi_mem, hmeas_eq⟩ := hmeas_sum Finset.univ hint
  have hi (i : Fin N) : Integrable f (P.map (fun X => X i)) := hi_mem i (Finset.mem_univ i)
  calc
    (∫ X : Fin N → R3, ∑ i : Fin N, f (X i) ∂P) = ∑ i : Fin N, ∫ X, f (X i) ∂P :=
      (hsum_int Finset.univ fun i _ => (hi i).comp_measurable (measurable_pi_apply i)).2
    _ = ∑ i : Fin N, ∫ x, f x ∂(P.map (fun X => X i)) :=
      Finset.sum_congr rfl fun i _ =>
        (integral_map (measurable_pi_apply i).aemeasurable (hi i).aestronglyMeasurable).symm
    _ = ∫ x, f x ∂(∑ i : Fin N, P.map (fun X => X i)) := hmeas_eq.symm
    _ = ∫ x, ρ x * f x := by
      rw [hm, integral_withDensity_ofReal h1.aestronglyMeasurable.aemeasurable (ae_of_all _ hρ)]

/-- Extended-real Hartree self-energy with singular kernel `(edist p.1 p.2)⁻¹`. -/
noncomputable def hartree (ρ : R3 → ℝ) : ℝ≥0∞ :=
  (1 / 2 : ℝ≥0∞) * ∫⁻ p : R3 × R3, ENNReal.ofReal (ρ p.1) * ENNReal.ofReal (ρ p.2) *
    (edist p.1 p.2)⁻¹ ∂(volume.prod volume)

theorem hartree_eq_ofReal {ρ : R3 → ℝ} (hρ : ∀ x, 0 ≤ ρ x) (h : CoulombIntegrable ρ) :
    hartree ρ = ENNReal.ofReal (DirectCoulomb ρ) := by
  rw [DirectCoulomb_eq_bilinear h]
  unfold hartree DirectCoulombBilinear
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ofReal_integral_eq_lintegral_ofReal h.2 (ae_of_all _ fun p =>
      mul_nonneg (mul_nonneg (hρ p.1) (hρ p.2)) (inv_nonneg.mpr (norm_nonneg _)))]
  have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ℝ≥0∞) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
    norm_num
  rw [hhalf]
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [ae_ne_of_prod_noAtoms (μ := volume) (ν := volume)] with p hp
  rw [edist_dist, dist_eq_norm, ← ENNReal.ofReal_inv_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hp)),
    ENNReal.ofReal_mul (mul_nonneg (hρ p.1) (hρ p.2)), ENNReal.ofReal_mul (hρ p.1)]

/-- Additive `ℝ≥0∞` rearrangement valid whether `∫ ρ^{4/3}` is finite or `⊤`. -/
theorem hartree_le_pair_add_local {C : ℝ} (hC : 0 < C) {ρ : R3 → ℝ}
    (hρ : ∀ x, 0 ≤ ρ x) (h1 : Integrable ρ volume) {V : ℝ≥0∞}
    (hbound : Integrable (fun x => ρ x ^ (4 / 3 : ℝ)) volume →
      ENNReal.ofReal (DirectCoulomb ρ - C * ∫ x, ρ x ^ (4 / 3 : ℝ)) ≤ V) :
    hartree ρ ≤ V + ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal (ρ x ^ (4 / 3 : ℝ)) := by
  have hnonneg (x : R3) : 0 ≤ ρ x ^ (4 / 3 : ℝ) := Real.rpow_nonneg (hρ x) _
  by_cases h43 : Integrable (fun x => ρ x ^ (4 / 3 : ℝ)) volume
  · rw [hartree_eq_ofReal hρ (coulombIntegrable_of_L1_L43 hρ h1 h43),
      ← ofReal_integral_eq_lintegral_ofReal h43 (ae_of_all _ hnonneg), ← ENNReal.ofReal_mul hC.le]
    let cost := C * ∫ x, ρ x ^ (4 / 3 : ℝ)
    calc
      ENNReal.ofReal (DirectCoulomb ρ) = ENNReal.ofReal ((DirectCoulomb ρ - cost) + cost) := by
        rw [sub_add_cancel]
      _ ≤ ENNReal.ofReal (DirectCoulomb ρ - cost) + ENNReal.ofReal cost := ENNReal.ofReal_add_le
      _ ≤ V + ENNReal.ofReal cost := add_le_add (hbound h43) le_rfl
  · have htop : (∫⁻ x, ENNReal.ofReal (ρ x ^ (4 / 3 : ℝ))) = ⊤ := by
      by_contra hfin
      apply h43
      exact ⟨(Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 4 / 3)).comp_aestronglyMeasurable
        h1.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hnonneg)).2
          (lt_top_iff_ne_top.mpr hfin)⟩
    simp [htop, ENNReal.ofReal_ne_zero_iff.mpr hC]

