import LO1486_Coulomb
import Mathlib.Basic.Complex.Basic

/-!
# Singular Pair Repulsion and Spinor-Wavefunction Lieb–Oxford Bounds

Formulates singular pairwise Coulomb repulsion in `ℝ≥0∞`, establishes automatic non-coincidence
and integrability promotion from finite singular expectation, and derives the `ℝ≥0∞` and real
Lieb–Oxford inequalities for normalized `N`-particle spinor wavefunctions with arbitrary finite
spin space.
-/

open MeasureTheory Set Filter
open scoped BigOperators ENNReal NNReal

namespace LiebOxford

/-! ### Singular `ℝ≥0∞` Pair Interaction and Unconditional Continuum Bound -/

/-- Singular pairwise Coulomb repulsion `∑_{i < j} (edist (X i) (X j))⁻¹` in `ℝ≥0∞`,
assigning `⊤` whenever two distinct particles coincide. -/
noncomputable def singularPairCoulomb {N : ℕ} (X : Fin N → R3) : ℝ≥0∞ :=
  ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, (edist (X i) (X j))⁻¹

/-- Real-valued pairwise Coulomb sum `∑_{i < j} ‖X i - X j‖⁻¹`. -/
noncomputable def realPairCoulomb {N : ℕ} (X : Fin N → R3) : ℝ :=
  ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, ‖X i - X j‖⁻¹

theorem singularPairCoulomb_measurable {N : ℕ} :
    Measurable (singularPairCoulomb (N := N)) := by
  unfold singularPairCoulomb
  refine Finset.measurable_sum Finset.univ fun i _ => ?_
  refine Finset.measurable_sum (Finset.Ioi i) fun j _ => ?_
  simp_rw [edist_dist, dist_eq_norm]
  exact (ENNReal.measurable_ofReal.comp
    (((continuous_apply i).sub (continuous_apply j)).norm.measurable)).inv

theorem realPairCoulomb_measurable {N : ℕ} :
    Measurable (realPairCoulomb (N := N)) := by
  unfold realPairCoulomb
  refine Finset.measurable_sum Finset.univ fun i _ => ?_
  refine Finset.measurable_sum (Finset.Ioi i) fun j _ => ?_
  exact (((continuous_apply i).sub (continuous_apply j)).norm.measurable).inv

theorem realPairCoulomb_nonneg {N : ℕ} (X : Fin N → R3) :
    0 ≤ realPairCoulomb X :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => inv_nonneg.mpr (norm_nonneg _)

/-- `singularPairCoulomb X = ⊤` if and only if at least two distinct particles coincide. -/
theorem singularPairCoulomb_eq_top_iff {N : ℕ} (X : Fin N → R3) :
    singularPairCoulomb X = ⊤ ↔ ∃ i j : Fin N, i < j ∧ X i = X j := by
  unfold singularPairCoulomb
  simp only [ENNReal.sum_eq_top, Finset.mem_univ, true_and, Finset.mem_Ioi,
    ENNReal.inv_eq_top, edist_eq_zero]

theorem singularPairCoulomb_eq_top_of_coincident {N : ℕ} {X : Fin N → R3}
    (h : ∃ i j : Fin N, i < j ∧ X i = X j) :
    singularPairCoulomb X = ⊤ :=
  (singularPairCoulomb_eq_top_iff X).mpr h

/-- When all particle positions `X i` (`i < j`) are distinct, `singularPairCoulomb X` agrees with
`ENNReal.ofReal` of the real Coulomb sum `∑_{i < j} ‖X i - X j‖⁻¹`. -/
theorem singularPairCoulomb_eq_ofReal {N : ℕ} {X : Fin N → R3}
    (hne : ∀ i j : Fin N, i < j → X i ≠ X j) :
    singularPairCoulomb X =
      ENNReal.ofReal (∑ i : Fin N, ∑ j ∈ Finset.Ioi i, ‖X i - X j‖⁻¹) := by
  unfold singularPairCoulomb
  rw [ENNReal.ofReal_sum_of_nonneg
    (fun i _ => Finset.sum_nonneg fun _ _ => inv_nonneg.mpr (norm_nonneg _))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => inv_nonneg.mpr (norm_nonneg _))]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hij : i < j := Finset.mem_Ioi.mp hj
  have hpos : 0 < ‖X i - X j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hne i j hij))
  rw [edist_dist, dist_eq_norm, ← ENNReal.ofReal_inv_of_pos hpos]

/-- Finiteness of the singular Coulomb expectation forces `P`-a.e. non-coincidence
`X i ≠ X j` for all `i ≠ j`. -/
theorem pair_ne_ae_of_lintegral_singularPairCoulomb_lt_top {N : ℕ}
    {P : Measure (Fin N → R3)}
    (hfin : (∫⁻ X : Fin N → R3, singularPairCoulomb X ∂P) < ⊤) :
    ∀ i j : Fin N, i ≠ j → ∀ᵐ X : Fin N → R3 ∂P, X i ≠ X j := by
  intro i j hij
  filter_upwards [ae_lt_top singularPairCoulomb_measurable hfin.ne] with X hlt hEq
  rcases lt_or_gt_of_ne hij with hlt_ij | hgt_ij
  · exact hlt.ne (singularPairCoulomb_eq_top_of_coincident ⟨i, j, hlt_ij, hEq⟩)
  · exact hlt.ne (singularPairCoulomb_eq_top_of_coincident ⟨j, i, hgt_ij, hEq.symm⟩)

/-- Finiteness of the singular Coulomb expectation yields Bochner `P`-integrability
of the real pairwise Coulomb sum and equates their expectations. -/
theorem integrable_and_ofReal_eq_of_lintegral_singularPairCoulomb_lt_top {N : ℕ}
    {P : Measure (Fin N → R3)}
    (hfin : (∫⁻ X : Fin N → R3, singularPairCoulomb X ∂P) < ⊤) :
    Integrable (fun X : Fin N → R3 => ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, ‖X i - X j‖⁻¹) P ∧
      ENNReal.ofReal
        (∫ X : Fin N → R3, (∑ i : Fin N, ∑ j ∈ Finset.Ioi i, ‖X i - X j‖⁻¹) ∂P) =
        ∫⁻ X : Fin N → R3, singularPairCoulomb X ∂P := by
  have hae_eq :
      (fun X : Fin N → R3 => ENNReal.ofReal (realPairCoulomb X)) =ᵐ[P] singularPairCoulomb := by
    filter_upwards [ae_lt_top singularPairCoulomb_measurable hfin.ne] with X hlt
    refine (singularPairCoulomb_eq_ofReal fun i j hij hEq => ?_).symm
    exact hlt.ne (singularPairCoulomb_eq_top_of_coincident ⟨i, j, hij, hEq⟩)
  have hint : Integrable realPairCoulomb P := by
    refine ⟨realPairCoulomb_measurable.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ realPairCoulomb_nonneg),
      lintegral_congr_ae hae_eq]
    exact hfin
  refine ⟨hint, ?_⟩
  change ENNReal.ofReal (∫ X, realPairCoulomb X ∂P) = _
  rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ realPairCoulomb_nonneg),
    lintegral_congr_ae hae_eq]

/-- `N`-particle probability measure `P` with one-body density `ρ ∈ L¹(ℝ³) ∩ L^{4/3}(ℝ³)`,
without assuming non-coincidence or pairwise Coulomb integrability. -/
structure MarginalDensity (N : ℕ) (P : Measure (Fin N → R3)) (ρ : R3 → ℝ) : Prop where
  prob : IsProbabilityMeasure P
  rho_nonneg : ∀ x, 0 ≤ ρ x
  rho_integrable : Integrable ρ volume
  rho_l43_integrable : Integrable (fun x => ρ x ^ (4 / 3 : ℝ)) volume
  marginal_sum : ∀ f : R3 → ℝ, Integrable (fun x => ρ x * f x) volume →
    (∫ X, (∑ i : Fin N, f (X i)) ∂P) = ∫ x, ρ x * f x

/-- Any `MarginalDensity N P ρ` with finite singular Coulomb expectation `< ⊤` is an
`NBodyState N P ρ`. -/
theorem MarginalDensity.toNBodyState_of_lintegral_lt_top {N : ℕ}
    {P : Measure (Fin N → R3)} {ρ : R3 → ℝ}
    (hM : MarginalDensity N P ρ)
    (hfin : (∫⁻ X : Fin N → R3, singularPairCoulomb X ∂P) < ⊤) :
    NBodyState N P ρ where
  prob := hM.prob
  rho_nonneg := hM.rho_nonneg
  rho_integrable := hM.rho_integrable
  rho_l43_integrable := hM.rho_l43_integrable
  pair_ne_ae := pair_ne_ae_of_lintegral_singularPairCoulomb_lt_top hfin
  coulomb_integrable :=
    (integrable_and_ofReal_eq_of_lintegral_singularPairCoulomb_lt_top hfin).1
  marginal_sum := hM.marginal_sum

/-- Unconditional `ℝ≥0∞` continuum Lieb–Oxford inequality under `MarginalDensity`. -/
theorem liebOxford_ennreal_unconditional {C : ℝ} (hLO : LiebOxfordUpperBound C)
    {N : ℕ} {P : Measure (Fin N → R3)} {ρ : R3 → ℝ} (hM : MarginalDensity N P ρ) :
    ENNReal.ofReal (DirectCoulomb ρ - C * ∫ x : R3, ρ x ^ (4 / 3 : ℝ)) ≤
      ∫⁻ X : Fin N → R3, singularPairCoulomb X ∂P := by
  by_cases htop : (∫⁻ X : Fin N → R3, singularPairCoulomb X ∂P) = ⊤
  · rw [htop]
    exact le_top
  · have hfin : (∫⁻ X : Fin N → R3, singularPairCoulomb X ∂P) < ⊤ :=
      lt_top_iff_ne_top.mpr htop
    have hState : NBodyState N P ρ := hM.toNBodyState_of_lintegral_lt_top hfin
    have hreal : DirectCoulomb ρ - C * (∫ x : R3, ρ x ^ (4 / 3 : ℝ)) ≤
        ∫ X : Fin N → R3, (∑ i : Fin N, ∑ j ∈ Finset.Ioi i, ‖X i - X j‖⁻¹) ∂P := by
      have hbound := hLO N ρ P hState
      unfold IndirectCoulomb at hbound
      linarith
    rw [← (integrable_and_ofReal_eq_of_lintegral_singularPairCoulomb_lt_top hfin).2]
    exact ENNReal.ofReal_le_ofReal hreal

/-- Bochner integral change-of-measure formula for `μ.withDensity (ENNReal.ofReal ∘ w)`. -/
theorem integral_withDensity_ofReal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {w : α → ℝ} (hw_meas : AEMeasurable w μ) (hw_nn : ∀ᵐ x ∂μ, 0 ≤ w x) (h : α → ℝ) :
    (∫ x, h x ∂(μ.withDensity (fun x => ENNReal.ofReal (w x)))) =
      ∫ x, w x * h x ∂μ := by
  simp only [ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul₀ hw_meas.real_toNNReal]
  refine integral_congr_ae ?_
  filter_upwards [hw_nn] with x hx
  rw [NNReal.smul_def, Real.coe_toNNReal _ hx, smul_eq_mul]

/-! ### Normalized `N`-Particle Spinor Wavefunctions -/

/-- Joint spatial probability density `∑_s ‖Ψ X s‖²` of an `N`-particle spinor wavefunction. -/
noncomputable def posProbDensity {N : ℕ} {σType : Type*} [Fintype σType]
    (Ψ : (Fin N → R3) → (Fin N → σType) → ℂ) (X : Fin N → R3) : ℝ :=
  ∑ s : Fin N → σType, ‖Ψ X s‖ ^ 2

/-- Normalized `N`-particle spinor wavefunction (`∫_{(ℝ³)^N} ∑_s ‖Ψ(X, s)‖² dX = 1`). -/
structure WavefunctionNorm1 {N : ℕ} {σType : Type*} [Fintype σType]
    (Ψ : (Fin N → R3) → (Fin N → σType) → ℂ) : Prop where
  aestronglyMeasurable : ∀ s : Fin N → σType, AEStronglyMeasurable (fun X => Ψ X s) volume
  sq_integrable : ∀ s : Fin N → σType, Integrable (fun X => ‖Ψ X s‖ ^ 2) volume
  norm_sq_eq_one : (∫ X : Fin N → R3, ∑ s : Fin N → σType, ‖Ψ X s‖ ^ 2) = 1

/-- Joint spatial probability measure `|Ψ(X)|² dX` on `(ℝ³)^N`. -/
noncomputable def wavefunctionMeasure {N : ℕ} {σType : Type*} [Fintype σType]
    (Ψ : (Fin N → R3) → (Fin N → σType) → ℂ) : Measure (Fin N → R3) :=
  volume.withDensity (fun X => ENNReal.ofReal (posProbDensity Ψ X))

/-- One-particle density `ρ_Ψ(x) = ∑_i ∫_{(ℝ³)^{N-1}} |Ψ(i.insertNth x Y)|² dY`. -/
noncomputable def wavefunctionDensity {N : ℕ} {σType : Type*} [Fintype σType]
    (Ψ : (Fin N → R3) → (Fin N → σType) → ℂ) (x : R3) : ℝ :=
  match N with
  | 0 => 0
  | n + 1 => ∑ i : Fin (n + 1), ∫ Y : Fin n → R3, posProbDensity Ψ (i.insertNth x Y)

theorem posProbDensity_nonneg {N : ℕ} {σType : Type*} [Fintype σType]
    (Ψ : (Fin N → R3) → (Fin N → σType) → ℂ) (X : Fin N → R3) :
    0 ≤ posProbDensity Ψ X :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem wavefunctionDensity_nonneg {N : ℕ} {σType : Type*} [Fintype σType]
    (Ψ : (Fin N → R3) → (Fin N → σType) → ℂ) (x : R3) :
    0 ≤ wavefunctionDensity Ψ x := by
  cases N with
  | zero => exact le_rfl
  | succ n =>
    exact Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => posProbDensity_nonneg Ψ _

theorem WavefunctionNorm1.posProbDensity_integrable {N : ℕ} {σType : Type*} [Fintype σType]
    {Ψ : (Fin N → R3) → (Fin N → σType) → ℂ} (hΨ : WavefunctionNorm1 Ψ) :
    Integrable (posProbDensity Ψ) volume := by
  unfold posProbDensity
  suffices ∀ t : Finset (Fin N → σType),
      Integrable (fun X : Fin N → R3 => ∑ s ∈ t, ‖Ψ X s‖ ^ 2) volume from this Finset.univ
  intro t
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert s t hs ih =>
    exact ((hΨ.sq_integrable s).add ih).congr
      (ae_of_all _ fun X => by simp [Finset.sum_insert hs])

theorem WavefunctionNorm1.isProbabilityMeasure {N : ℕ} {σType : Type*} [Fintype σType]
    {Ψ : (Fin N → R3) → (Fin N → σType) → ℂ} (hΨ : WavefunctionNorm1 Ψ) :
    IsProbabilityMeasure (wavefunctionMeasure Ψ) where
  measure_univ := by
    unfold wavefunctionMeasure
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hΨ.posProbDensity_integrable
        (ae_of_all _ (posProbDensity_nonneg Ψ))]
    unfold posProbDensity
    rw [hΨ.norm_sq_eq_one, ENNReal.ofReal_one]

/-- Coordinate-insertion measurable equivalence `ℝ³ × (ℝ³)^n ≃ᵐ (ℝ³)^{n+1}` at slot `i`. -/
noncomputable def insertNthEquiv {n : ℕ} (i : Fin (n + 1)) :
    R3 × (Fin n → R3) ≃ᵐ (Fin (n + 1) → R3) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => R3) i).symm

@[simp]
theorem insertNthEquiv_apply {n : ℕ} (i : Fin (n + 1)) (p : R3 × (Fin n → R3)) :
    insertNthEquiv i p = i.insertNth p.1 p.2 := rfl

theorem measurePreserving_insertNthEquiv {n : ℕ} (i : Fin (n + 1)) :
    MeasurePreserving (insertNthEquiv i) (volume.prod volume) volume :=
  (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => R3) i).symm

/-- Lebesgue nullity of every particle-coincidence hyperplane `{X | X i = X j}` (`i ≠ j`). -/
theorem volume_hyperplane_eq_zero {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    (volume : Measure (Fin N → R3)) {X : Fin N → R3 | X i = X j} = 0 := by
  cases N with
  | zero => exact Fin.elim0 i
  | succ n =>
    obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hij.symm
    have hmeas : MeasurableSet {X : Fin (n + 1) → R3 | X i = X (i.succAbove j')} :=
      measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply _)
    rw [← (measurePreserving_insertNthEquiv i).measure_preimage hmeas.nullMeasurableSet]
    have hpre : insertNthEquiv i ⁻¹' {X : Fin (n + 1) → R3 | X i = X (i.succAbove j')} =
        {p : R3 × (Fin n → R3) | p.1 = p.2 j'} := by
      ext ⟨x, Y⟩
      simp [insertNthEquiv]
    have hmeas_p : MeasurableSet {p : R3 × (Fin n → R3) | p.1 = p.2 j'} :=
      measurableSet_eq_fun measurable_fst ((measurable_pi_apply j').comp measurable_snd)
    rw [hpre, Measure.prod_apply_symm hmeas_p]
    simp

theorem WavefunctionNorm1.slot_prod_integrable {n : ℕ} {σType : Type*} [Fintype σType]
    {Ψ : (Fin (n + 1) → R3) → (Fin (n + 1) → σType) → ℂ} (hΨ : WavefunctionNorm1 Ψ)
    (i : Fin (n + 1)) :
    Integrable (fun p : R3 × (Fin n → R3) => posProbDensity Ψ (i.insertNth p.1 p.2))
      (volume.prod volume) :=
  ((measurePreserving_insertNthEquiv i).integrable_comp_emb
    (insertNthEquiv i).measurableEmbedding).mpr hΨ.posProbDensity_integrable

/-- `L¹(ℝ³)` integrability of the one-particle density `wavefunctionDensity Ψ`. -/
theorem WavefunctionNorm1.wavefunctionDensity_integrable {N : ℕ} {σType : Type*} [Fintype σType]
    {Ψ : (Fin N → R3) → (Fin N → σType) → ℂ} (hΨ : WavefunctionNorm1 Ψ) :
    Integrable (wavefunctionDensity Ψ) volume := by
  cases N with
  | zero => exact integrable_zero _ _ _
  | succ n =>
    unfold wavefunctionDensity
    suffices ∀ t : Finset (Fin (n + 1)),
        Integrable (fun x : R3 =>
          ∑ i ∈ t, ∫ Y : Fin n → R3, posProbDensity Ψ (i.insertNth x Y)) volume from
      this Finset.univ
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | insert i t hi ih =>
      exact (((hΨ.slot_prod_integrable i).integral_prod_left).add ih).congr
        (ae_of_all _ fun x => by simp [Finset.sum_insert hi])

private theorem WavefunctionNorm1.marginal_sum_of_measurable {N : ℕ} {σType : Type*} [Fintype σType]
    {Ψ : (Fin N → R3) → (Fin N → σType) → ℂ} (hΨ : WavefunctionNorm1 Ψ)
    {f₀ : R3 → ℝ} (hf₀_meas : Measurable f₀)
    (hf₀_int : Integrable (fun x : R3 => wavefunctionDensity Ψ x * f₀ x) volume) :
    (∫ X : Fin N → R3, (∑ i : Fin N, f₀ (X i)) ∂wavefunctionMeasure Ψ) =
      ∫ x : R3, wavefunctionDensity Ψ x * f₀ x := by
  cases N with
  | zero => simp [wavefunctionDensity]
  | succ n =>
    let ρSlot : Fin (n + 1) → R3 → ℝ :=
      fun i x => ∫ Y : Fin n → R3, posProbDensity Ψ (i.insertNth x Y)
    have hSlot_le : ∀ (i : Fin (n + 1)) (x : R3), ρSlot i x ≤ wavefunctionDensity Ψ x :=
      fun i x => Finset.single_le_sum (f := fun j => ρSlot j x)
        (fun _ _ => integral_nonneg fun _ => posProbDensity_nonneg Ψ _) (Finset.mem_univ i)
    have hSlot_prod_int : ∀ i : Fin (n + 1),
        Integrable (fun p : R3 × (Fin n → R3) => posProbDensity Ψ (i.insertNth p.1 p.2) * f₀ p.1)
          (volume.prod volume) := by
      intro i
      have hmeas_F : AEStronglyMeasurable
          (fun p : R3 × (Fin n → R3) => posProbDensity Ψ (i.insertNth p.1 p.2) * f₀ p.1)
          (volume.prod volume) :=
        (hΨ.slot_prod_integrable i).aestronglyMeasurable.mul
          (hf₀_meas.comp measurable_fst).aestronglyMeasurable
      refine ⟨hmeas_F, ?_⟩
      rw [hasFiniteIntegral_iff_norm,
        lintegral_prod _ hmeas_F.norm.aemeasurable.ennreal_ofReal]
      have hae_Y : ∀ᵐ x : R3 ∂volume,
          Integrable (fun Y : Fin n → R3 => posProbDensity Ψ (i.insertNth x Y)) volume :=
        ((integrable_prod_iff (hΨ.slot_prod_integrable i).aestronglyMeasurable).mp
          (hΨ.slot_prod_integrable i)).1
      have hinner_le : ∀ᵐ x : R3 ∂volume,
          (∫⁻ Y : Fin n → R3, ENNReal.ofReal ‖posProbDensity Ψ (i.insertNth x Y) * f₀ x‖) ≤
            ENNReal.ofReal ‖wavefunctionDensity Ψ x * f₀ x‖ := by
        filter_upwards [hae_Y] with x hxY
        have hnorm_pt : ∀ Y : Fin n → R3,
            ENNReal.ofReal ‖posProbDensity Ψ (i.insertNth x Y) * f₀ x‖ =
              ENNReal.ofReal |f₀ x| * ENNReal.ofReal (posProbDensity Ψ (i.insertNth x Y)) := by
          intro Y
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (posProbDensity_nonneg Ψ _),
            mul_comm, ENNReal.ofReal_mul (abs_nonneg _)]
        simp_rw [hnorm_pt]
        rw [lintegral_const_mul'' _ hxY.aestronglyMeasurable.aemeasurable.ennreal_ofReal,
          ← ofReal_integral_eq_lintegral_ofReal hxY
            (ae_of_all _ fun _ => posProbDensity_nonneg Ψ _),
          ← ENNReal.ofReal_mul (abs_nonneg _)]
        apply ENNReal.ofReal_le_ofReal
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (wavefunctionDensity_nonneg Ψ x),
          mul_comm |f₀ x|]
        exact mul_le_mul_of_nonneg_right (hSlot_le i x) (abs_nonneg _)
      calc
        (∫⁻ x : R3, ∫⁻ Y : Fin n → R3,
            ENNReal.ofReal ‖posProbDensity Ψ (i.insertNth x Y) * f₀ x‖)
          ≤ ∫⁻ x : R3, ENNReal.ofReal ‖wavefunctionDensity Ψ x * f₀ x‖ :=
            lintegral_mono_ae hinner_le
        _ < ⊤ := by
            rw [← hasFiniteIntegral_iff_norm]
            exact hf₀_int.hasFiniteIntegral
    have hX_int : ∀ i : Fin (n + 1),
        Integrable (fun X : Fin (n + 1) → R3 => posProbDensity Ψ X * f₀ (X i)) volume := by
      intro i
      have hcomp_eq : ((fun X : Fin (n + 1) → R3 => posProbDensity Ψ X * f₀ (X i)) ∘
          insertNthEquiv i) =
          fun p : R3 × (Fin n → R3) => posProbDensity Ψ (i.insertNth p.1 p.2) * f₀ p.1 := by
        ext ⟨x, Y⟩
        dsimp only [Function.comp_apply, insertNthEquiv_apply]
        rw [Fin.insertNth_apply_same]
      exact ((measurePreserving_insertNthEquiv i).integrable_comp_emb
        (insertNthEquiv i).measurableEmbedding).mp (hcomp_eq.symm ▸ hSlot_prod_int i)
    have hSlot_f₀_int : ∀ i : Fin (n + 1),
        Integrable (fun x : R3 => ρSlot i x * f₀ x) volume := by
      intro i
      refine hf₀_int.norm.mono'
        (((hΨ.slot_prod_integrable i).integral_prod_left).aestronglyMeasurable.mul
          hf₀_meas.aestronglyMeasurable)
        (ae_of_all _ fun x => ?_)
      change |ρSlot i x * f₀ x| ≤ |wavefunctionDensity Ψ x * f₀ x|
      rw [abs_mul, abs_mul,
        abs_of_nonneg (integral_nonneg fun _ => posProbDensity_nonneg Ψ _),
        abs_of_nonneg (wavefunctionDensity_nonneg Ψ x)]
      exact mul_le_mul_of_nonneg_right (hSlot_le i x) (abs_nonneg _)
    unfold wavefunctionMeasure
    rw [integral_withDensity_ofReal hΨ.posProbDensity_integrable.aestronglyMeasurable.aemeasurable
      (ae_of_all _ (posProbDensity_nonneg Ψ))]
    have hsum_int : ∀ {α ι : Type} [MeasurableSpace α] {μ : Measure α}
        (s : Finset ι) {g : ι → α → ℝ}, (∀ i ∈ s, Integrable (g i) μ) →
        Integrable (fun x => ∑ i ∈ s, g i x) μ ∧
          (∫ x, (∑ i ∈ s, g i x) ∂μ) = ∑ i ∈ s, ∫ x, g i x ∂μ := by
      intro α ι _ μ s g
      classical
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | insert a t hat ih =>
        intro hg
        obtain ⟨ht_i, ht_eq⟩ := ih fun i hi => hg i (Finset.mem_insert_of_mem hi)
        have ha_i := hg a (Finset.mem_insert_self a t)
        refine ⟨(ha_i.add ht_i).congr (ae_of_all _ fun x => (Finset.sum_insert hat).symm), ?_⟩
        rw [integral_congr_ae (ae_of_all _ fun x => Finset.sum_insert hat),
          integral_add ha_i ht_i, ht_eq, Finset.sum_insert hat]
    have hsum_rew : (fun X : Fin (n + 1) → R3 =>
        posProbDensity Ψ X * ∑ i : Fin (n + 1), f₀ (X i)) =
        fun X => ∑ i : Fin (n + 1), posProbDensity Ψ X * f₀ (X i) := by
      ext X
      exact Finset.mul_sum _ _ _
    rw [hsum_rew, (hsum_int Finset.univ fun i _ => hX_int i).2]
    have hterm_eq : ∀ i : Fin (n + 1),
        (∫ X : Fin (n + 1) → R3, posProbDensity Ψ X * f₀ (X i)) =
          ∫ x : R3, ρSlot i x * f₀ x := by
      intro i
      rw [← (measurePreserving_insertNthEquiv i).integral_comp
        (insertNthEquiv i).measurableEmbedding
        (fun X : Fin (n + 1) → R3 => posProbDensity Ψ X * f₀ (X i))]
      have hpt : (fun p : R3 × (Fin n → R3) =>
          posProbDensity Ψ (insertNthEquiv i p) * f₀ (insertNthEquiv i p i)) =
          fun p => posProbDensity Ψ (i.insertNth p.1 p.2) * f₀ p.1 := by
        ext ⟨x, Y⟩
        dsimp only [insertNthEquiv_apply]
        rw [Fin.insertNth_apply_same]
      rw [hpt, MeasureTheory.integral_prod _ (hSlot_prod_int i)]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only [ρSlot]
      exact integral_mul_const (f₀ x) _
    simp_rw [hterm_eq]
    rw [← (hsum_int Finset.univ fun i _ => hSlot_f₀_int i).2]
    exact integral_congr_ae (ae_of_all _ fun x => (Finset.sum_mul _ _ _).symm)

/-- Every normalized `N`-particle spinor wavefunction `Ψ` with `wavefunctionDensity Ψ ∈ L^{4/3}(ℝ³)`
satisfies `MarginalDensity N`. -/
theorem WavefunctionNorm1.marginalDensity {N : ℕ} {σType : Type*} [Fintype σType]
    {Ψ : (Fin N → R3) → (Fin N → σType) → ℂ} (hΨ : WavefunctionNorm1 Ψ)
    (hρ43 : Integrable (fun x : R3 => wavefunctionDensity Ψ x ^ (4 / 3 : ℝ)) volume) :
    MarginalDensity N (wavefunctionMeasure Ψ) (wavefunctionDensity Ψ) where
  prob := hΨ.isProbabilityMeasure
  rho_nonneg := wavefunctionDensity_nonneg Ψ
  rho_integrable := hΨ.wavefunctionDensity_integrable
  rho_l43_integrable := hρ43
  marginal_sum f hf := by
    have : IsProbabilityMeasure (wavefunctionMeasure Ψ) := hΨ.isProbabilityMeasure
    let ρ : R3 → ℝ := wavefunctionDensity Ψ
    let ρ_mk : R3 → ℝ := hΨ.wavefunctionDensity_integrable.aestronglyMeasurable.mk ρ
    have hρ_mk_meas : Measurable ρ_mk :=
      hΨ.wavefunctionDensity_integrable.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    let g_prod : R3 → ℝ := fun x => ρ x * f x
    let g_mk : R3 → ℝ := hf.aestronglyMeasurable.mk g_prod
    have hg_mk_meas : Measurable g_mk :=
      hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    let f_mk : R3 → ℝ := fun x => if 0 < ρ_mk x then g_mk x / ρ_mk x else 0
    have hf_mk_meas : Measurable f_mk :=
      Measurable.ite (measurableSet_lt measurable_const hρ_mk_meas)
        (hg_mk_meas.div hρ_mk_meas) measurable_const
    let N₀ : Set R3 := toMeasurable volume {x : R3 | ρ x ≠ ρ_mk x ∨ g_prod x ≠ g_mk x}
    have hN₀_meas : MeasurableSet N₀ := measurableSet_toMeasurable _ _
    have hN₀_zero : volume N₀ = 0 := by
      rw [measure_toMeasurable, Set.ofPred_or]
      exact measure_union_null
        (ae_iff.mp hΨ.wavefunctionDensity_integrable.aestronglyMeasurable.ae_eq_mk)
        (ae_iff.mp hf.aestronglyMeasurable.ae_eq_mk)
    let E : Set R3 := N₀ ∪ {x : R3 | ρ_mk x ≤ 0}
    have hE_meas : MeasurableSet E :=
      hN₀_meas.union (measurableSet_le hρ_mk_meas measurable_const)
    let indE : R3 → ℝ := Set.indicator E (fun _ => (1 : ℝ))
    have hindE_ae0 : (fun x : R3 => ρ x * indE x) =ᵐ[volume] 0 := by
      filter_upwards [compl_mem_ae_iff.mpr hN₀_zero] with x hxN₀
      by_cases hxE : x ∈ E
      · rcases hxE with hmem | hle
        · exact False.elim (hxN₀ hmem)
        · have hρ_eq : ρ x = ρ_mk x := by
            by_contra hne
            exact hxN₀ (subset_toMeasurable volume _ (Or.inl hne))
          have hρ0 : ρ x = 0 := le_antisymm (hρ_eq.trans_le hle) (wavefunctionDensity_nonneg Ψ x)
          simp [indE, hρ0]
      · simp [indE, hxE]
    have hindE_int : Integrable (fun x : R3 => ρ x * indE x) volume :=
      (integrable_zero _ _ _).congr hindE_ae0.symm
    have hsum_indE_int :
        Integrable (fun X : Fin N → R3 => ∑ i : Fin N, indE (X i)) (wavefunctionMeasure Ψ) := by
      have hi_int : ∀ i : Fin N,
          Integrable (fun X : Fin N → R3 => indE (X i)) (wavefunctionMeasure Ψ) := fun i => by
        have hm : Measurable (fun X : Fin N → R3 => indE (X i)) :=
          (measurable_const.indicator hE_meas).comp (measurable_pi_apply i)
        refine (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable (ae_of_all _ fun X => ?_)
        dsimp only [indE]
        by_cases hmem : X i ∈ E <;> simp [hmem]
      suffices ∀ t : Finset (Fin N),
          Integrable (fun X : Fin N → R3 => ∑ i ∈ t, indE (X i)) (wavefunctionMeasure Ψ) from
        this Finset.univ
      intro t
      induction t using Finset.induction_on with
      | empty => simp
      | insert i t hi ih =>
        exact ((hi_int i).add ih).congr (ae_of_all _ fun X => by simp [Finset.sum_insert hi])
    have hint_indE_zero :
        (∫ X : Fin N → R3, (∑ i : Fin N, indE (X i)) ∂wavefunctionMeasure Ψ) = 0 := by
      rw [hΨ.marginal_sum_of_measurable (measurable_const.indicator hE_meas) hindE_int,
        integral_congr_ae hindE_ae0]
      simp
    have hae_indE0 :
        (fun X : Fin N → R3 => ∑ i : Fin N, indE (X i)) =ᵐ[wavefunctionMeasure Ψ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (ae_of_all _ fun X => Finset.sum_nonneg fun _ _ =>
          Set.indicator_nonneg (fun _ _ => zero_le_one) _)
        hsum_indE_int).mp hint_indE_zero
    have hae_P_eq :
        (fun X : Fin N → R3 => ∑ i : Fin N, f (X i)) =ᵐ[wavefunctionMeasure Ψ]
          fun X => ∑ i : Fin N, f_mk (X i) := by
      filter_upwards [hae_indE0] with X hX0
      refine Finset.sum_congr rfl fun i _ => ?_
      have hnotE : X i ∉ E := by
        intro hi
        have hpos : (1 : ℝ) ≤ ∑ j : Fin N, indE (X j) := by
          calc
            (1 : ℝ) = indE (X i) := by simp [indE, hi]
            _ ≤ ∑ j : Fin N, indE (X j) :=
              Finset.single_le_sum (fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
                (Finset.mem_univ i)
        change (∑ j : Fin N, indE (X j)) = 0 at hX0
        linarith
      have hnotN₀ : X i ∉ N₀ := fun hm => hnotE (Or.inl hm)
      have hpos_mk : 0 < ρ_mk (X i) := lt_of_not_ge fun hle => hnotE (Or.inr hle)
      have hρ_eq : ρ (X i) = ρ_mk (X i) := by
        by_contra hne
        exact hnotN₀ (subset_toMeasurable volume _ (Or.inl hne))
      have hg_eq : g_prod (X i) = g_mk (X i) := by
        by_contra hne
        exact hnotN₀ (subset_toMeasurable volume _ (Or.inr hne))
      dsimp only [f_mk]
      rw [ite_eq_left hpos_mk, ← hg_eq, ← hρ_eq]
      dsimp only [g_prod]
      have hρ_ne : ρ (X i) ≠ 0 := (hρ_eq.symm ▸ hpos_mk).ne'
      field_simp [hρ_ne]
    have hrf_mk_ae : (fun x : R3 => ρ x * f_mk x) =ᵐ[volume] fun x => ρ x * f x := by
      filter_upwards [compl_mem_ae_iff.mpr hN₀_zero] with x hxN₀
      have hρ_eq : ρ x = ρ_mk x := by
        by_contra hne
        exact hxN₀ (subset_toMeasurable volume _ (Or.inl hne))
      have hg_eq : g_prod x = g_mk x := by
        by_contra hne
        exact hxN₀ (subset_toMeasurable volume _ (Or.inr hne))
      dsimp only [f_mk, g_prod] at hg_eq ⊢
      split_ifs with hpos
      · have hρ_ne : ρ x ≠ 0 := (hρ_eq.symm ▸ hpos).ne'
        rw [← hg_eq, ← hρ_eq]
        field_simp [hρ_ne]
      · have hρ0 : ρ x = 0 :=
          le_antisymm (hρ_eq.trans_le (le_of_not_gt hpos)) (wavefunctionDensity_nonneg Ψ x)
        simp [hρ0]
    rw [integral_congr_ae hae_P_eq,
      hΨ.marginal_sum_of_measurable hf_mk_meas (hf.congr hrf_mk_ae.symm),
      integral_congr_ae hrf_mk_ae]

/-- Unconditional `ℝ≥0∞` spinor-wavefunction Lieb–Oxford inequality. -/
theorem liebOxford_wavefunction_ennreal {C : ℝ} (hLO : LiebOxfordUpperBound C)
    {N : ℕ} {σType : Type*} [Fintype σType]
    {Ψ : (Fin N → R3) → (Fin N → σType) → ℂ} (hΨ : WavefunctionNorm1 Ψ)
    (hρ43 : Integrable (fun x : R3 => wavefunctionDensity Ψ x ^ (4 / 3 : ℝ)) volume) :
    ENNReal.ofReal (DirectCoulomb (wavefunctionDensity Ψ) -
        C * ∫ x : R3, wavefunctionDensity Ψ x ^ (4 / 3 : ℝ)) ≤
      ∫⁻ X : Fin N → R3, singularPairCoulomb X ∂wavefunctionMeasure Ψ ∧
    (∫⁻ X : Fin N → R3, singularPairCoulomb X ∂wavefunctionMeasure Ψ) =
      ∫⁻ X : Fin N → R3, ENNReal.ofReal
        ((∑ s : Fin N → σType, ‖Ψ X s‖ ^ 2) *
          ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, ‖X i - X j‖⁻¹) := by
  refine ⟨liebOxford_ennreal_unconditional hLO (hΨ.marginalDensity hρ43), ?_⟩
  unfold wavefunctionMeasure
  rw [lintegral_withDensity_eq_lintegral_mul₀
    hΨ.posProbDensity_integrable.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    singularPairCoulomb_measurable.aemeasurable]
  have hae_all_ne : ∀ᵐ X : Fin N → R3 ∂volume, ∀ i j : Fin N, i < j → X i ≠ X j := by
    rw [eventually_all]
    intro i
    rw [eventually_all]
    intro j
    by_cases hij : i < j
    · have hne : ∀ᵐ X : Fin N → R3 ∂volume, X i ≠ X j := by
        rw [ae_iff]
        simpa [Classical.not_not] using volume_hyperplane_eq_zero hij.ne
      exact hne.mono fun _ hX _ => hX
    · exact ae_of_all _ fun _ hlt => False.elim (hij hlt)
  refine lintegral_congr_ae ?_
  filter_upwards [hae_all_ne] with X hX
  simp only [Pi.mul_apply]
  rw [singularPairCoulomb_eq_ofReal hX, ← ENNReal.ofReal_mul (posProbDensity_nonneg Ψ X)]
  rfl

/-- Real-valued spinor-wavefunction Lieb–Oxford inequality under integrable pair repulsion. -/
theorem liebOxford_wavefunction {C : ℝ} (hLO : LiebOxfordUpperBound C)
    {N : ℕ} {σType : Type*} [Fintype σType]
    {Ψ : (Fin N → R3) → (Fin N → σType) → ℂ} (hΨ : WavefunctionNorm1 Ψ)
    (hρ43 : Integrable (fun x : R3 => wavefunctionDensity Ψ x ^ (4 / 3 : ℝ)) volume)
    (hcoul : Integrable (fun X : Fin N → R3 =>
      (∑ s : Fin N → σType, ‖Ψ X s‖ ^ 2) *
        ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, ‖X i - X j‖⁻¹) volume) :
    -C * (∫ x : R3, wavefunctionDensity Ψ x ^ (4 / 3 : ℝ)) ≤
      (∫ X : Fin N → R3, (∑ s : Fin N → σType, ‖Ψ X s‖ ^ 2) *
          ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, ‖X i - X j‖⁻¹) -
        DirectCoulomb (wavefunctionDensity Ψ) := by
  have hfin : (∫⁻ X : Fin N → R3, singularPairCoulomb X ∂wavefunctionMeasure Ψ) < ⊤ := by
    rw [(liebOxford_wavefunction_ennreal hLO hΨ hρ43).2,
      ← ofReal_integral_eq_lintegral_ofReal hcoul
        (ae_of_all _ fun X => mul_nonneg (posProbDensity_nonneg Ψ X) (realPairCoulomb_nonneg X))]
    exact ENNReal.ofReal_lt_top
  have hState : NBodyState N (wavefunctionMeasure Ψ) (wavefunctionDensity Ψ) :=
    (hΨ.marginalDensity hρ43).toNBodyState_of_lintegral_lt_top hfin
  have hbound := hLO N (wavefunctionDensity Ψ) (wavefunctionMeasure Ψ) hState
  unfold IndirectCoulomb at hbound
  have hexp_eq :
      (∫ X : Fin N → R3, (∑ i : Fin N, ∑ j ∈ Finset.Ioi i, ‖X i - X j‖⁻¹)
          ∂wavefunctionMeasure Ψ) =
        ∫ X : Fin N → R3, (∑ s : Fin N → σType, ‖Ψ X s‖ ^ 2) *
          ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, ‖X i - X j‖⁻¹ := by
    unfold wavefunctionMeasure
    exact integral_withDensity_ofReal
      hΨ.posProbDensity_integrable.aestronglyMeasurable.aemeasurable
      (ae_of_all _ (posProbDensity_nonneg Ψ)) _
  rwa [hexp_eq] at hbound

end LiebOxford
