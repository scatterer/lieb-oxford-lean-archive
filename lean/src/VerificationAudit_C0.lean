import LO_C0_Final
import LO_C0_TextbookBridge
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Verification Audit for Stock-Mathlib `C₀` and Two-Sided Challenge Theorems

Proves every theorem in `Challenge_C0` inside `namespace LiebOxfordChallengeC0` with identical
names, universe parameters, binder types, and statements from `LiebOxford.liebOxford_C0`,
`LiebOxford.liebOxford_1454984`, `LO1486_Quantum`, and `LO_C0_TextbookBridge`, and prints the axiom
dependencies of all exported theorems.
-/

section AuditHelpers

open MeasureTheory Set

private theorem ofReal_le_add_of_ofReal_sub_le {A B : ℝ} {V : ENNReal}
    (hB : 0 ≤ B) (h : ENNReal.ofReal (A - B) ≤ V) :
    ENNReal.ofReal A ≤ V + ENNReal.ofReal B := by
  by_cases hAB : A ≤ B
  · exact (ENNReal.ofReal_le_ofReal hAB).trans le_add_self
  · have hsub : 0 ≤ A - B := by linarith
    have heq : A = (A - B) + B := by ring
    rw [heq, ENNReal.ofReal_add hsub hB]
    gcongr

private theorem lintegral_singularPairCoulomb_wavefunctionMeasure
    {n : ℕ} {σ : Type*} [Fintype σ]
    {Ψ : (Fin (n + 1) → LiebOxford.R3) → (Fin (n + 1) → σ) → ℂ}
    (hΨ : LiebOxford.WavefunctionNorm1 Ψ) :
    (∫⁻ X : Fin (n + 1) → LiebOxford.R3,
        LiebOxford.singularPairCoulomb X ∂LiebOxford.wavefunctionMeasure Ψ) =
      ∫⁻ X : Fin (n + 1) → EuclideanSpace ℝ (Fin 3),
        ENNReal.ofReal (∑ s : Fin (n + 1) → σ, ‖Ψ X s‖ ^ 2) *
          ∑ i : Fin (n + 1), ∑ j ∈ Finset.Ioi i, (edist (X i) (X j))⁻¹ := by
  unfold LiebOxford.wavefunctionMeasure
  rw [lintegral_withDensity_eq_lintegral_mul₀
    hΨ.posProbDensity_integrable.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    LiebOxford.singularPairCoulomb_measurable.aemeasurable]
  rfl

/-! ### Uniform Unit-Ball Self-Energy and `L^{4/3}` Helpers for Witness Verification -/

private theorem uniformBall_nonneg {R : ℝ} (hR : 0 < R) (x : LiebOxford.R3) :
    0 ≤ LiebOxford.uniformBall R x := by
  unfold LiebOxford.uniformBall
  split_ifs
  · positivity
  · exact le_rfl

private theorem uniformBall_measurable (R : ℝ) : Measurable (LiebOxford.uniformBall R) := by
  unfold LiebOxford.uniformBall
  exact Measurable.ite (measurableSet_le continuous_norm.measurable measurable_const)
    measurable_const measurable_const

private theorem uniformBall_integrable {R : ℝ} (_hR : 0 < R) :
    Integrable (LiebOxford.uniformBall R) volume :=
  ((integrable_indicator_iff measurableSet_ball).mpr
    (integrableOn_const measure_ball_lt_top.ne)).congr
    (LiebOxford.uniformBall_ae_eq_indicator_ball R).symm

private theorem uniformBall_l43_integrable {R : ℝ} (hR : 0 < R) :
    Integrable (fun x : LiebOxford.R3 => LiebOxford.uniformBall R x ^ (4 / 3 : ℝ)) volume := by
  let c : ℝ := (((4 / 3 : ℝ) * Real.pi * R ^ 3)⁻¹) ^ (4 / 3 : ℝ)
  have hmaj : Integrable
      (Set.indicator (Metric.closedBall (0 : LiebOxford.R3) R) (fun _ : LiebOxford.R3 => c))
      volume :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const measure_closedBall_lt_top.ne)
  refine hmaj.mono'
    (((uniformBall_measurable R).pow_const (4 / 3 : ℝ)).aestronglyMeasurable)
    (ae_of_all _ fun x => ?_)
  unfold LiebOxford.uniformBall
  split_ifs with hle
  · have hmem : x ∈ Metric.closedBall (0 : LiebOxford.R3) R := by simpa using hle
    rw [Set.indicator_of_mem hmem, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  · have hnot : x ∉ Metric.closedBall (0 : LiebOxford.R3) R := by simpa using hle
    rw [Set.indicator_of_notMem hnot, Real.zero_rpow (by norm_num), norm_zero]

private theorem uniformBall_coulombIntegrable {R : ℝ} (hR : 0 < R) :
    LiebOxford.CoulombIntegrable (LiebOxford.uniformBall R) :=
  LiebOxford.coulombIntegrable_of_L1_L43 (uniformBall_nonneg hR)
    (uniformBall_integrable hR) (uniformBall_l43_integrable hR)

private theorem uniformBall_shift_coulombIntegrable {R : ℝ} (hR : 0 < R) (x₀ : LiebOxford.R3) :
    LiebOxford.CoulombIntegrable (fun x : LiebOxford.R3 => LiebOxford.uniformBall R (x - x₀)) := by
  have h1 : Integrable (fun x : LiebOxford.R3 => LiebOxford.uniformBall R (x - x₀)) volume :=
    (uniformBall_integrable hR).comp_sub_right x₀
  have h43 : Integrable
      (fun x : LiebOxford.R3 => LiebOxford.uniformBall R (x - x₀) ^ (4 / 3 : ℝ)) volume :=
    (uniformBall_l43_integrable hR).comp_sub_right x₀
  exact LiebOxford.coulombIntegrable_of_L1_L43 (fun x => uniformBall_nonneg hR (x - x₀)) h1 h43

private theorem uniformBall_selfEnergy_one :
    LiebOxford.DirectCoulomb (LiebOxford.uniformBall 1) = 3 / 5 := by
  rw [LiebOxford.DirectCoulomb_eq_bilinear (uniformBall_coulombIntegrable zero_lt_one)]
  unfold LiebOxford.DirectCoulombBilinear
  have hint := (uniformBall_coulombIntegrable zero_lt_one).2
  rw [MeasureTheory.integral_prod _ hint]
  have hae : (fun u : LiebOxford.R3 =>
        ∫ v : LiebOxford.R3,
          LiebOxford.uniformBall 1 u * LiebOxford.uniformBall 1 v * ‖u - v‖⁻¹) =ᵐ[volume]
      Set.indicator (Metric.ball (0 : LiebOxford.R3) 1)
        (fun u : LiebOxford.R3 => ((4 / 3 : ℝ) * Real.pi * (1 : ℝ) ^ 3)⁻¹ *
          (3 / (2 * (1 : ℝ)) - ‖u‖ ^ 2 / (2 * (1 : ℝ) ^ 3))) := by
    filter_upwards [LiebOxford.uniformBall_ae_eq_indicator_ball 1] with u hu
    have hmul : (fun v : LiebOxford.R3 =>
          LiebOxford.uniformBall 1 u * LiebOxford.uniformBall 1 v * ‖u - v‖⁻¹) =
        fun v : LiebOxford.R3 =>
          LiebOxford.uniformBall 1 u * (LiebOxford.uniformBall 1 v * ‖u - v‖⁻¹) := by
      ext v; ring
    rw [hmul, integral_const_mul, LiebOxford.newton_ball_potential zero_lt_one u]
    by_cases hmem : u ∈ Metric.ball (0 : LiebOxford.R3) 1
    · have hlt1 : ‖u‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hmem
      simp [hu, hmem, hlt1]
    · simp [hu, hmem]
  rw [integral_congr_ae hae, integral_indicator measurableSet_ball, integral_const_mul]
  have hpoly_cont : Continuous
      (fun u : LiebOxford.R3 => 3 / (2 * (1 : ℝ)) - ‖u‖ ^ 2 / (2 * (1 : ℝ) ^ 3)) := by
    fun_prop
  rw [LiebOxford.integral_ball_polar_R3 zero_le_one
    (LiebOxford.integrableOn_ball_of_continuous hpoly_cont 0 1)]
  have hpolar : (∫ r in (0 : ℝ)..1, r ^ 2 *
        ∫ ω : Metric.sphere (0 : LiebOxford.R3) 1,
          (3 / (2 * (1 : ℝ)) - ‖r • ω.1‖ ^ 2 / (2 * (1 : ℝ) ^ 3))
          ∂LiebOxford.unitSphereMeasure) =
      ∫ r in (0 : ℝ)..1, ((3 / 2 : ℝ) * r ^ 2 - (1 / 2 : ℝ) * r ^ 4) := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le zero_le_one]
    intro r _
    have hconst : (fun ω : Metric.sphere (0 : LiebOxford.R3) 1 =>
        3 / (2 * (1 : ℝ)) - ‖r • ω.1‖ ^ 2 / (2 * (1 : ℝ) ^ 3)) =
        fun _ => 3 / 2 - r ^ 2 / 2 := by
      ext ω
      simp [norm_smul, norm_eq_of_mem_sphere ω, sq_abs]
    dsimp only
    rw [hconst, integral_const, probReal_univ, one_smul]
    ring
  rw [hpolar, intervalIntegral.integral_sub
      (((continuous_pow 2).const_mul _).intervalIntegrable _ _)
      (((continuous_pow 4).const_mul _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_pow, integral_pow]
  field_simp [Real.pi_pos.ne']
  ring

private theorem uniformBall_shift_selfEnergy_one (x₀ : LiebOxford.R3) :
    (1 / 2 : ℝ) * (∫ p : LiebOxford.R3 × LiebOxford.R3,
      LiebOxford.uniformBall 1 (p.1 - x₀) * LiebOxford.uniformBall 1 (p.2 - x₀) * ‖p.1 - p.2‖⁻¹
      ∂(volume.prod volume)) = 3 / 5 := by
  rw [← uniformBall_selfEnergy_one,
    LiebOxford.DirectCoulomb_eq_bilinear (uniformBall_coulombIntegrable zero_lt_one)]
  unfold LiebOxford.DirectCoulombBilinear
  congr 1
  have hint_shift := (uniformBall_shift_coulombIntegrable zero_lt_one x₀).2
  have hint0 := (uniformBall_coulombIntegrable zero_lt_one).2
  rw [MeasureTheory.integral_prod _ hint_shift, MeasureTheory.integral_prod _ hint0]
  have hinner : ∀ u : LiebOxford.R3,
      (∫ v : LiebOxford.R3,
        LiebOxford.uniformBall 1 (u - x₀) * LiebOxford.uniformBall 1 (v - x₀) * ‖u - v‖⁻¹) =
        ∫ y : LiebOxford.R3,
          LiebOxford.uniformBall 1 (u - x₀) * LiebOxford.uniformBall 1 y * ‖(u - x₀) - y‖⁻¹ := by
    intro u
    have heq : (fun v : LiebOxford.R3 =>
          LiebOxford.uniformBall 1 (u - x₀) * LiebOxford.uniformBall 1 (v - x₀) * ‖u - v‖⁻¹) =
        fun v : LiebOxford.R3 =>
          LiebOxford.uniformBall 1 (u - x₀) *
            LiebOxford.uniformBall 1 (v - x₀) * ‖(u - x₀) - (v - x₀)‖⁻¹ := by
      ext v; congr 2; abel_nf
    rw [heq]
    exact integral_sub_right_eq_self
      (fun y : LiebOxford.R3 =>
        LiebOxford.uniformBall 1 (u - x₀) * LiebOxford.uniformBall 1 y * ‖(u - x₀) - y‖⁻¹) x₀
  simp_rw [hinner]
  exact integral_sub_right_eq_self
    (fun u : LiebOxford.R3 =>
      ∫ y : LiebOxford.R3, LiebOxford.uniformBall 1 u * LiebOxford.uniformBall 1 y * ‖u - y‖⁻¹) x₀

private theorem uniformBall_one_l43_cube :
    (∫ x : LiebOxford.R3, LiebOxford.uniformBall 1 x ^ (4 / 3 : ℝ)) ^ 3 =
      3 / (4 * Real.pi) := by
  let v : ℝ := (4 / 3 : ℝ) * Real.pi
  have hae : (fun x : LiebOxford.R3 => LiebOxford.uniformBall 1 x ^ (4 / 3 : ℝ)) =ᵐ[volume]
      Set.indicator (Metric.ball (0 : LiebOxford.R3) 1) (fun _ => (v⁻¹) ^ (4 / 3 : ℝ)) := by
    filter_upwards [LiebOxford.uniformBall_ae_eq_indicator_ball 1] with x hx
    by_cases hmem : x ∈ Metric.ball (0 : LiebOxford.R3) 1
    · rw [hx, Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]
      dsimp only [v]
      ring_nf
    · rw [hx, Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem,
        Real.zero_rpow (by norm_num)]
  have hvol : volume.real (Metric.ball (0 : LiebOxford.R3) 1) = v := by
    rw [MeasureTheory.measureReal_def, EuclideanSpace.volume_ball_fin_three]
    simp only [ENNReal.ofReal_one, one_pow, one_mul]
    rw [ENNReal.toReal_ofReal (by positivity)]
    dsimp only [v]
    ring
  rw [integral_congr_ae hae, integral_indicator measurableSet_ball, setIntegral_const,
    smul_eq_mul, hvol, mul_pow, ← Real.rpow_natCast ((v⁻¹) ^ _) 3,
    ← Real.rpow_mul (by positivity : 0 ≤ v⁻¹)]
  have hexp : (4 / 3 : ℝ) * (3 : ℕ) = (4 : ℕ) := by norm_num
  rw [hexp, Real.rpow_natCast]
  dsimp only [v]
  field_simp [Real.pi_pos.ne']

/-! ### Finite-Dimensional Product-Space Integration Helpers (`Fin 0`, `Fin 1`, `Fin 2`) -/

private theorem instProbFin0R3 :
    IsProbabilityMeasure (volume : Measure (Fin 0 → LiebOxford.R3)) := by
  have : ∀ i : Fin 0, IsProbabilityMeasure (volume : Measure LiebOxford.R3) :=
    fun i => Fin.elim0 i
  exact inferInstance

private theorem integrable_and_integral_fin1 {f : LiebOxford.R3 → ℝ}
    (hf : Integrable f volume) :
    Integrable (fun Y : Fin 1 → LiebOxford.R3 => f (Y 0)) volume ∧
      (∫ Y : Fin 1 → LiebOxford.R3, f (Y 0)) = ∫ x : LiebOxford.R3, f x := by
  have : IsProbabilityMeasure (volume : Measure (Fin 0 → LiebOxford.R3)) := instProbFin0R3
  let e := LiebOxford.insertNthEquiv (0 : Fin 1)
  have hmp := LiebOxford.measurePreserving_insertNthEquiv (0 : Fin 1)
  have hprod : Integrable (fun p : LiebOxford.R3 × (Fin 0 → LiebOxford.R3) =>
      f p.1 * (1 : ℝ)) (volume.prod volume) :=
    hf.mul_prod (integrable_const (1 : ℝ))
  have hcomp_eq : ((fun Y : Fin 1 → LiebOxford.R3 => f (Y 0)) ∘ e) =
      fun p : LiebOxford.R3 × (Fin 0 → LiebOxford.R3) => f p.1 * (1 : ℝ) := by
    ext ⟨x, Z⟩
    simp [e]
  have hint : Integrable (fun Y : Fin 1 → LiebOxford.R3 => f (Y 0)) volume :=
    (hmp.integrable_comp_emb e.measurableEmbedding).mp (hcomp_eq.symm ▸ hprod)
  refine ⟨hint, ?_⟩
  rw [← hmp.integral_comp e.measurableEmbedding (fun Y : Fin 1 → LiebOxford.R3 => f (Y 0))]
  have hpt : (fun p : LiebOxford.R3 × (Fin 0 → LiebOxford.R3) =>
      f (LiebOxford.insertNthEquiv (0 : Fin 1) p 0)) =
      fun p => f p.1 * (1 : ℝ) := by
    ext ⟨x, Z⟩
    simp
  rw [hpt, MeasureTheory.integral_prod_mul f (fun _ : Fin 0 → LiebOxford.R3 => (1 : ℝ))]
  simp [integral_const, probReal_univ]

private theorem integrable_and_integral_fin2_mul {f g : LiebOxford.R3 → ℝ}
    (hf : Integrable f volume) (hg : Integrable g volume) :
    Integrable (fun X : Fin 2 → LiebOxford.R3 => f (X 0) * g (X 1)) volume ∧
      (∫ X : Fin 2 → LiebOxford.R3, f (X 0) * g (X 1)) =
        (∫ x : LiebOxford.R3, f x) * (∫ y : LiebOxford.R3, g y) := by
  obtain ⟨hg1_int, hg1_val⟩ := integrable_and_integral_fin1 hg
  let e := LiebOxford.insertNthEquiv (0 : Fin 2)
  have hmp := LiebOxford.measurePreserving_insertNthEquiv (0 : Fin 2)
  have hprod : Integrable (fun p : LiebOxford.R3 × (Fin 1 → LiebOxford.R3) =>
      f p.1 * g (p.2 0)) (volume.prod volume) :=
    hf.mul_prod hg1_int
  have hpt : (fun p : LiebOxford.R3 × (Fin 1 → LiebOxford.R3) =>
      f (LiebOxford.insertNthEquiv (0 : Fin 2) p 0) *
        g (LiebOxford.insertNthEquiv (0 : Fin 2) p 1)) =
      fun p => f p.1 * g (p.2 0) := by
    ext ⟨x, Y⟩
    simp
  have hcomp_eq : ((fun X : Fin 2 → LiebOxford.R3 => f (X 0) * g (X 1)) ∘ e) =
      fun p : LiebOxford.R3 × (Fin 1 → LiebOxford.R3) => f p.1 * g (p.2 0) := hpt
  have hint : Integrable (fun X : Fin 2 → LiebOxford.R3 => f (X 0) * g (X 1)) volume :=
    (hmp.integrable_comp_emb e.measurableEmbedding).mp (hcomp_eq.symm ▸ hprod)
  refine ⟨hint, ?_⟩
  rw [← hmp.integral_comp e.measurableEmbedding
    (fun X : Fin 2 → LiebOxford.R3 => f (X 0) * g (X 1)),
    hpt, MeasureTheory.integral_prod_mul f (fun Y : Fin 1 → LiebOxford.R3 => g (Y 0)),
    hg1_val]

/-! ### Pauli-Antisymmetric Two-Electron Witness Constructions -/

private noncomputable def pauliSep : LiebOxford.R3 :=
  (4 : ℝ) • LiebOxford.e0R3

private theorem norm_pauliSep : ‖pauliSep‖ = 4 := by
  unfold pauliSep
  rw [norm_smul, LiebOxford.norm_e0R3]
  norm_num

private noncomputable def uBall0 (x : LiebOxford.R3) : ℝ :=
  LiebOxford.uniformBall 1 x

private noncomputable def uBall1 (x : LiebOxford.R3) : ℝ :=
  LiebOxford.uniformBall 1 (x - pauliSep)

private theorem sep_ge_two_of_balls {x y : LiebOxford.R3}
    (hx : ‖x‖ ≤ 1) (hy : ‖y - pauliSep‖ ≤ 1) :
    2 ≤ ‖x - y‖ := by
  have h1 : ‖pauliSep‖ ≤ ‖x - (y - pauliSep)‖ + ‖x - y‖ := by
    calc
      ‖pauliSep‖ = ‖(x - (y - pauliSep)) - (x - y)‖ := by congr 1; abel
      _ ≤ ‖x - (y - pauliSep)‖ + ‖x - y‖ := norm_sub_le _ _
  have h2 : ‖x - (y - pauliSep)‖ ≤ ‖x‖ + ‖y - pauliSep‖ := norm_sub_le _ _
  linarith [norm_pauliSep]

private theorem uBall0_mul_uBall1 (x : LiebOxford.R3) :
    uBall0 x * uBall1 x = 0 := by
  unfold uBall0 uBall1 LiebOxford.uniformBall
  split_ifs with h0 h1
  · exfalso
    have h2 := sep_ge_two_of_balls h0 h1
    simp at h2
    linarith
  · ring
  · ring
  · ring

private noncomputable def phiBall0 (x : LiebOxford.R3) : ℝ :=
  Real.sqrt (uBall0 x)

private noncomputable def phiBall1 (x : LiebOxford.R3) : ℝ :=
  Real.sqrt (uBall1 x)

private theorem phiBall0_mul_phiBall1 (x : LiebOxford.R3) :
    phiBall0 x * phiBall1 x = 0 := by
  unfold phiBall0 phiBall1
  have h0 : 0 ≤ uBall0 x := uniformBall_nonneg zero_lt_one x
  rw [← Real.sqrt_mul h0, uBall0_mul_uBall1 x, Real.sqrt_zero]

private def spinSinglet (s : Fin 2 → Fin 2) : ℝ :=
  if s 0 = 0 ∧ s 1 = 1 then 1 else if s 0 = 1 ∧ s 1 = 0 then -1 else 0

private theorem spinSinglet_rev (s : Fin 2 → Fin 2) :
    spinSinglet (fun i => s (Fin.rev i)) = -spinSinglet s := by
  unfold spinSinglet
  change (if s 1 = 0 ∧ s 0 = 1 then (1 : ℝ) else if s 1 = 1 ∧ s 0 = 0 then -1 else 0) = _
  generalize s 0 = a
  generalize s 1 = b
  fin_cases a <;> fin_cases b <;> norm_num

private theorem sum_spinSinglet_sq :
    (∑ s : Fin 2 → Fin 2, (spinSinglet s) ^ 2) = 2 := by
  let e : (Fin 2 × Fin 2) ≃ (Fin 2 → Fin 2) :=
    { toFun := fun p i => if i = 0 then p.1 else p.2
      invFun := fun s => (s 0, s 1)
      left_inv := fun ⟨a, b⟩ => by simp
      right_inv := fun s => by ext i; fin_cases i <;> simp }
  rw [← e.sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [Fin.sum_univ_two, e, Equiv.coe_fn_mk, spinSinglet]
  norm_num

private noncomputable def pauliSpatial (X : Fin 2 → LiebOxford.R3) : ℝ :=
  (1 / 2 : ℝ) * (phiBall0 (X 0) * phiBall1 (X 1) + phiBall1 (X 0) * phiBall0 (X 1))

private theorem pauliSpatial_rev (X : Fin 2 → LiebOxford.R3) :
    pauliSpatial (fun i => X (Fin.rev i)) = pauliSpatial X := by
  unfold pauliSpatial
  change (1 / 2 : ℝ) * (phiBall0 (X 1) * phiBall1 (X 0) + phiBall1 (X 1) * phiBall0 (X 0)) = _
  ring

private theorem pauliSpatial_sq (X : Fin 2 → LiebOxford.R3) :
    (pauliSpatial X) ^ 2 =
      (1 / 4 : ℝ) * (uBall0 (X 0) * uBall1 (X 1) + uBall1 (X 0) * uBall0 (X 1)) := by
  unfold pauliSpatial
  have hcross : (phiBall0 (X 0) * phiBall1 (X 1)) * (phiBall1 (X 0) * phiBall0 (X 1)) = 0 := by
    calc
      (phiBall0 (X 0) * phiBall1 (X 1)) * (phiBall1 (X 0) * phiBall0 (X 1))
        = (phiBall0 (X 0) * phiBall1 (X 0)) * (phiBall0 (X 1) * phiBall1 (X 1)) := by ring
      _ = 0 := by rw [phiBall0_mul_phiBall1 (X 0), zero_mul]
  have hsq00 : phiBall0 (X 0) ^ 2 = uBall0 (X 0) :=
    Real.sq_sqrt (uniformBall_nonneg zero_lt_one (X 0))
  have hsq11 : phiBall1 (X 1) ^ 2 = uBall1 (X 1) :=
    Real.sq_sqrt (uniformBall_nonneg zero_lt_one (X 1 - pauliSep))
  have hsq10 : phiBall1 (X 0) ^ 2 = uBall1 (X 0) :=
    Real.sq_sqrt (uniformBall_nonneg zero_lt_one (X 0 - pauliSep))
  have hsq01 : phiBall0 (X 1) ^ 2 = uBall0 (X 1) :=
    Real.sq_sqrt (uniformBall_nonneg zero_lt_one (X 1))
  calc
    ((1 / 2 : ℝ) * (phiBall0 (X 0) * phiBall1 (X 1) + phiBall1 (X 0) * phiBall0 (X 1))) ^ 2
      = (1 / 4 : ℝ) * (phiBall0 (X 0) ^ 2 * phiBall1 (X 1) ^ 2 +
          2 * ((phiBall0 (X 0) * phiBall1 (X 1)) * (phiBall1 (X 0) * phiBall0 (X 1))) +
          phiBall1 (X 0) ^ 2 * phiBall0 (X 1) ^ 2) := by ring
    _ = (1 / 4 : ℝ) * (uBall0 (X 0) * uBall1 (X 1) + uBall1 (X 0) * uBall0 (X 1)) := by
      rw [hcross, hsq00, hsq11, hsq10, hsq01]
      ring

private noncomputable def pauliPsi
    (X : Fin 2 → EuclideanSpace ℝ (Fin 3)) (s : Fin 2 → Fin 2) : ℂ :=
  ((spinSinglet s * pauliSpatial X : ℝ) : ℂ)

private theorem pauliPsi_norm_sq (X : Fin 2 → LiebOxford.R3) (s : Fin 2 → Fin 2) :
    ‖pauliPsi X s‖ ^ 2 =
      (spinSinglet s) ^ 2 *
        ((1 / 4 : ℝ) * (uBall0 (X 0) * uBall1 (X 1) + uBall1 (X 0) * uBall0 (X 1))) := by
  unfold pauliPsi
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, pauliSpatial_sq]

private theorem pauliPsi_sum_norm_sq (X : Fin 2 → LiebOxford.R3) :
    (∑ s : Fin 2 → Fin 2, ‖pauliPsi X s‖ ^ 2) =
      (1 / 2 : ℝ) * (uBall0 (X 0) * uBall1 (X 1) + uBall1 (X 0) * uBall0 (X 1)) := by
  simp_rw [pauliPsi_norm_sq, ← Finset.sum_mul, sum_spinSinglet_sq]
  ring

private theorem pauliPsi_measurable (s : Fin 2 → Fin 2) :
    Measurable (fun X : Fin 2 → LiebOxford.R3 => pauliPsi X s) := by
  unfold pauliPsi pauliSpatial phiBall0 phiBall1 uBall0 uBall1
  have hm0 : Measurable (fun x : LiebOxford.R3 => Real.sqrt (LiebOxford.uniformBall 1 x)) :=
    Real.continuous_sqrt.measurable.comp (uniformBall_measurable 1)
  have hm1 : Measurable (fun x : LiebOxford.R3 =>
      Real.sqrt (LiebOxford.uniformBall 1 (x - pauliSep))) :=
    Real.continuous_sqrt.measurable.comp
      ((uniformBall_measurable 1).comp (measurable_id.sub measurable_const))
  have hmSpat : Measurable (fun X : Fin 2 → LiebOxford.R3 =>
      (1 / 2 : ℝ) *
        (Real.sqrt (LiebOxford.uniformBall 1 (X 0)) *
          Real.sqrt (LiebOxford.uniformBall 1 (X 1 - pauliSep)) +
        Real.sqrt (LiebOxford.uniformBall 1 (X 0 - pauliSep)) *
          Real.sqrt (LiebOxford.uniformBall 1 (X 1)))) :=
    measurable_const.mul
      (((hm0.comp (measurable_pi_apply 0)).mul (hm1.comp (measurable_pi_apply 1))).add
        ((hm1.comp (measurable_pi_apply 0)).mul (hm0.comp (measurable_pi_apply 1))))
  exact Complex.continuous_ofReal.measurable.comp (measurable_const.mul hmSpat)

private theorem pair_sum_fin2 (X : Fin 2 → LiebOxford.R3) :
    (∑ i : Fin 2, ∑ j ∈ Finset.Ioi i, ‖X i - X j‖⁻¹) = ‖X 0 - X 1‖⁻¹ := by
  have hI0 : Finset.Ioi (0 : Fin 2) = {1} := by decide
  have hI1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
  rw [Fin.sum_univ_two, hI0, hI1, Finset.sum_singleton, Finset.sum_empty, add_zero]

private theorem uBall_pair_vee_le (x y : LiebOxford.R3) :
    uBall0 x * uBall1 y * ‖x - y‖⁻¹ ≤ (1 / 2 : ℝ) * (uBall0 x * uBall1 y) := by
  by_cases hz : uBall0 x * uBall1 y = 0
  · simp [hz]
  · have h0 : uBall0 x ≠ 0 := left_ne_zero_of_mul hz
    have h1 : uBall1 y ≠ 0 := right_ne_zero_of_mul hz
    have hx : ‖x‖ ≤ 1 := by unfold uBall0 LiebOxford.uniformBall at h0; split_ifs at h0 <;> tauto
    have hy : ‖y - pauliSep‖ ≤ 1 := by unfold uBall1 LiebOxford.uniformBall at h1; split_ifs at h1 <;> tauto
    have hinv : ‖x - y‖⁻¹ ≤ (1 / 2 : ℝ) := by
      simpa only [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 2) (sep_ge_two_of_balls hx hy)
    have hnn : 0 ≤ uBall0 x * uBall1 y :=
      mul_nonneg (uniformBall_nonneg zero_lt_one x) (uniformBall_nonneg zero_lt_one (y - pauliSep))
    linarith [mul_le_mul_of_nonneg_left hinv hnn]

private theorem pauli_vee_pointwise_le (X : Fin 2 → LiebOxford.R3) :
    (∑ s : Fin 2 → Fin 2, ‖pauliPsi X s‖ ^ 2) * ‖X 0 - X 1‖⁻¹ ≤
      (1 / 2 : ℝ) * (∑ s : Fin 2 → Fin 2, ‖pauliPsi X s‖ ^ 2) := by
  rw [pauliPsi_sum_norm_sq]
  have h0 := uBall_pair_vee_le (X 0) (X 1)
  have h1 := uBall_pair_vee_le (X 1) (X 0)
  rw [norm_sub_rev] at h1
  linarith


/-! ### Constant Positivity and Generic `ℝ≥0∞` Adapters -/

private theorem c0_const_pos :
    0 < 9 / (10 * ((3 / (4 * Real.pi)) ^ (1 / 3 : ℝ))) := by
  have hc : (0 : ℝ) < (3 / (4 * Real.pi)) ^ (1 / 3 : ℝ) := LiebOxford.Blueprint.C0.c_pos
  positivity

private theorem two_sided_const_pos :
    0 < 4513 / (5000 * ((3 / (4 * Real.pi)) ^ (1 / 3 : ℝ))) := by
  have hc : (0 : ℝ) < (3 / (4 * Real.pi)) ^ (1 / 3 : ℝ) := LiebOxford.Blueprint.C0.c_pos
  positivity

private theorem classical_of_bound {C : ℝ} (hC : 0 < C) (hLO : LiebOxford.LiebOxfordUpperBound C)
    {N : ℕ} (P : Measure (Fin N → LiebOxford.R3)) [IsProbabilityMeasure P]
    (ρ : LiebOxford.R3 → ℝ) (hρ : ∀ x, 0 ≤ ρ x) (h1 : Integrable ρ volume)
    (hm : (∑ i : Fin N, P.map (fun X => X i)) =
      volume.withDensity (fun x => ENNReal.ofReal (ρ x))) :
    LiebOxford.hartree ρ ≤ (∫⁻ X, LiebOxford.singularPairCoulomb X ∂P) +
      ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal (ρ x ^ (4 / 3 : ℝ)) := by
  apply LiebOxford.hartree_le_pair_add_local hC hρ h1
  intro h43
  exact LiebOxford.liebOxford_ennreal_unconditional hLO
    (LiebOxford.marginalDensity_of_map_sum hρ h1 h43 hm)

private theorem wavefunction_of_bound {C : ℝ} (hC : 0 < C) (hLO : LiebOxford.LiebOxfordUpperBound C)
    {N : ℕ} {σ : Type*} [Fintype σ]
    {Ψ : (Fin N → LiebOxford.R3) → (Fin N → σ) → ℂ} (hΨ : LiebOxford.WavefunctionNorm1 Ψ) :
    LiebOxford.hartree (LiebOxford.wavefunctionDensity Ψ) ≤
      (∫⁻ X, LiebOxford.singularPairCoulomb X ∂LiebOxford.wavefunctionMeasure Ψ) +
      ENNReal.ofReal C *
        ∫⁻ x, ENNReal.ofReal (LiebOxford.wavefunctionDensity Ψ x ^ (4 / 3 : ℝ)) := by
  apply LiebOxford.hartree_le_pair_add_local hC (LiebOxford.wavefunctionDensity_nonneg Ψ)
    hΨ.wavefunctionDensity_integrable
  intro h43
  exact (LiebOxford.liebOxford_wavefunction_ennreal hLO hΨ h43).1

end AuditHelpers

open MeasureTheory Set

namespace LiebOxfordChallengeC0

/-- **1a. Pure-`ℝ` Spinor-Wavefunction Lieb–Oxford Inequality (`C_LO ≤ C₀`)**
for arbitrary `N = n + 1 ≥ 1` particles and arbitrary finite spin type `σ`. -/
theorem liebOxford_stock_mathlib_C0
    {n : ℕ} {σ : Type*} [Fintype σ]
    (Ψ : (Fin (n + 1) → EuclideanSpace ℝ (Fin 3)) → (Fin (n + 1) → σ) → ℂ)
    (h_meas : ∀ s : Fin (n + 1) → σ, AEStronglyMeasurable (fun X => Ψ X s) volume)
    (h_L2 : ∀ s : Fin (n + 1) → σ, Integrable (fun X => ‖Ψ X s‖ ^ 2) volume)
    (h_norm : (∫ X : Fin (n + 1) → EuclideanSpace ℝ (Fin 3),
        ∑ s : Fin (n + 1) → σ, ‖Ψ X s‖ ^ 2) = 1)
    (h_rho43 : Integrable (fun x : EuclideanSpace ℝ (Fin 3) =>
      (∑ i : Fin (n + 1), ∫ Y : Fin n → EuclideanSpace ℝ (Fin 3),
        ∑ s : Fin (n + 1) → σ, ‖Ψ (i.insertNth x Y) s‖ ^ 2) ^ (4 / 3 : ℝ)) volume)
    (h_vee : Integrable (fun X : Fin (n + 1) → EuclideanSpace ℝ (Fin 3) =>
      (∑ s : Fin (n + 1) → σ, ‖Ψ X s‖ ^ 2) *
        ∑ i : Fin (n + 1), ∑ j ∈ Finset.Ioi i, ‖X i - X j‖⁻¹) volume) :
    let ρ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x =>
      ∑ i : Fin (n + 1), ∫ Y : Fin n → EuclideanSpace ℝ (Fin 3),
        ∑ s : Fin (n + 1) → σ, ‖Ψ (i.insertNth x Y) s‖ ^ 2
    (1 / 2 : ℝ) * (∫ x : EuclideanSpace ℝ (Fin 3),
        ∫ y : EuclideanSpace ℝ (Fin 3), ρ x * ρ y * ‖x - y‖⁻¹) -
      (∫ X : Fin (n + 1) → EuclideanSpace ℝ (Fin 3),
        (∑ s : Fin (n + 1) → σ, ‖Ψ X s‖ ^ 2) *
          ∑ i : Fin (n + 1), ∑ j ∈ Finset.Ioi i, ‖X i - X j‖⁻¹) ≤
      (9 / (10 * ((3 / (4 * Real.pi)) ^ (1 / 3 : ℝ)))) * ∫ x : EuclideanSpace ℝ (Fin 3), ρ x ^ (4 / 3 : ℝ) := by
  intro ρ
  have hΨ : LiebOxford.WavefunctionNorm1 Ψ := ⟨h_meas, h_L2, h_norm⟩
  have h := LiebOxford.liebOxford_wavefunction LiebOxford.liebOxford_C0 hΨ h_rho43 h_vee
  change -(9 / (10 * ((3 / (4 * Real.pi)) ^ (1 / 3 : ℝ)))) * (∫ x : EuclideanSpace ℝ (Fin 3), ρ x ^ (4 / 3 : ℝ)) ≤
    (∫ X : Fin (n + 1) → EuclideanSpace ℝ (Fin 3),
      (∑ s : Fin (n + 1) → σ, ‖Ψ X s‖ ^ 2) *
        ∑ i : Fin (n + 1), ∑ j ∈ Finset.Ioi i, ‖X i - X j‖⁻¹) -
      (1 / 2 : ℝ) * (∫ x : EuclideanSpace ℝ (Fin 3),
        ∫ y : EuclideanSpace ℝ (Fin 3), ρ x * ρ y * ‖x - y‖⁻¹) at h
  linarith

/-- **2a. Clamp-Free Additive `ℝ≥0∞` Spinor-Wavefunction Lieb–Oxford Inequality (`C_LO ≤ C₀`)**
for normalized finite-spin wavefunctions with `ρ ∈ L^{4/3}(ℝ³)` (no finite-Coulomb-energy
hypothesis and no subtraction inside `ENNReal.ofReal`). -/
theorem liebOxford_ennreal_additive_stock_mathlib_C0
    {n : ℕ} {σ : Type*} [Fintype σ]
    (Ψ : (Fin (n + 1) → EuclideanSpace ℝ (Fin 3)) → (Fin (n + 1) → σ) → ℂ)
    (h_meas : ∀ s : Fin (n + 1) → σ, AEStronglyMeasurable (fun X => Ψ X s) volume)
    (h_L2 : ∀ s : Fin (n + 1) → σ, Integrable (fun X => ‖Ψ X s‖ ^ 2) volume)
    (h_norm : (∫ X : Fin (n + 1) → EuclideanSpace ℝ (Fin 3),
        ∑ s : Fin (n + 1) → σ, ‖Ψ X s‖ ^ 2) = 1)
    (h_rho43 : Integrable (fun x : EuclideanSpace ℝ (Fin 3) =>
      (∑ i : Fin (n + 1), ∫ Y : Fin n → EuclideanSpace ℝ (Fin 3),
        ∑ s : Fin (n + 1) → σ, ‖Ψ (i.insertNth x Y) s‖ ^ 2) ^ (4 / 3 : ℝ)) volume) :
    let ρ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x =>
      ∑ i : Fin (n + 1), ∫ Y : Fin n → EuclideanSpace ℝ (Fin 3),
        ∑ s : Fin (n + 1) → σ, ‖Ψ (i.insertNth x Y) s‖ ^ 2
    ENNReal.ofReal ((1 / 2 : ℝ) * ∫ x : EuclideanSpace ℝ (Fin 3),
        ∫ y : EuclideanSpace ℝ (Fin 3), ρ x * ρ y * ‖x - y‖⁻¹) ≤
      (∫⁻ X : Fin (n + 1) → EuclideanSpace ℝ (Fin 3),
        ENNReal.ofReal (∑ s : Fin (n + 1) → σ, ‖Ψ X s‖ ^ 2) *
          ∑ i : Fin (n + 1), ∑ j ∈ Finset.Ioi i, (edist (X i) (X j))⁻¹) +
        ENNReal.ofReal ((9 / (10 * ((3 / (4 * Real.pi)) ^ (1 / 3 : ℝ)))) *
          ∫ x : EuclideanSpace ℝ (Fin 3), ρ x ^ (4 / 3 : ℝ)) := by
  intro ρ
  have hΨ : LiebOxford.WavefunctionNorm1 Ψ := ⟨h_meas, h_L2, h_norm⟩
  have hLO :=
    (LiebOxford.liebOxford_wavefunction_ennreal LiebOxford.liebOxford_C0 hΨ h_rho43).1
  rw [lintegral_singularPairCoulomb_wavefunctionMeasure hΨ] at hLO
  have hB_nn :
      0 ≤ (9 / (10 * ((3 / (4 * Real.pi)) ^ (1 / 3 : ℝ)))) * ∫ x : EuclideanSpace ℝ (Fin 3), ρ x ^ (4 / 3 : ℝ) :=
    mul_nonneg c0_const_pos.le (integral_nonneg fun x =>
      Real.rpow_nonneg (LiebOxford.wavefunctionDensity_nonneg Ψ x) _)
  exact ofReal_le_add_of_ofReal_sub_le hB_nn hLO

/-- **3a. Unconditional Clamp-Free Additive `ℝ≥0∞` Bound for Every Normalized Spinor Wavefunction (`C_LO ≤ C₀`)**
requiring only `L²` normalization (no `L^{4/3}` density hypothesis and no finite-Coulomb-energy
hypothesis). -/
theorem liebOxford_wavefunction_unconditional_stock_mathlib_C0
    {n : ℕ} {σ : Type*} [Fintype σ]
    (Ψ : (Fin (n + 1) → EuclideanSpace ℝ (Fin 3)) → (Fin (n + 1) → σ) → ℂ)
    (h_meas : ∀ s : Fin (n + 1) → σ, AEStronglyMeasurable (fun X => Ψ X s) volume)
    (h_L2 : ∀ s : Fin (n + 1) → σ, Integrable (fun X => ‖Ψ X s‖ ^ 2) volume)
    (h_norm : (∫ X : Fin (n + 1) → EuclideanSpace ℝ (Fin 3),
        ∑ s : Fin (n + 1) → σ, ‖Ψ X s‖ ^ 2) = 1) :
    let ρ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x =>
      ∑ i : Fin (n + 1), ∫ Y : Fin n → EuclideanSpace ℝ (Fin 3),
        ∑ s : Fin (n + 1) → σ, ‖Ψ (i.insertNth x Y) s‖ ^ 2
    (1 / 2 : ENNReal) * (∫⁻ p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
        ENNReal.ofReal (ρ p.1) * ENNReal.ofReal (ρ p.2) * (edist p.1 p.2)⁻¹
        ∂(volume.prod volume)) ≤
      (∫⁻ X : Fin (n + 1) → EuclideanSpace ℝ (Fin 3),
        ENNReal.ofReal (∑ s : Fin (n + 1) → σ, ‖Ψ X s‖ ^ 2) *
          ∑ i : Fin (n + 1), ∑ j ∈ Finset.Ioi i, (edist (X i) (X j))⁻¹) +
        ENNReal.ofReal (9 / (10 * ((3 / (4 * Real.pi)) ^ (1 / 3 : ℝ)))) *
          ∫⁻ x : EuclideanSpace ℝ (Fin 3), ENNReal.ofReal (ρ x ^ (4 / 3 : ℝ)) := by
  intro ρ
  have hΨ : LiebOxford.WavefunctionNorm1 Ψ := ⟨h_meas, h_L2, h_norm⟩
  have h := wavefunction_of_bound c0_const_pos LiebOxford.liebOxford_C0 hΨ
  rw [lintegral_singularPairCoulomb_wavefunctionMeasure hΨ] at h
  exact h

/-- **4a. Classical Continuum `ℝ≥0∞` Lieb–Oxford Bound (`C_LO ≤ C₀`)**
for arbitrary `N`-particle probability measures satisfying the one-body marginal identity
`∑_i P.map (X ↦ X i) = volume.withDensity (ofReal ∘ ρ)`. -/
theorem liebOxford_classical_stock_mathlib_C0
    {N : ℕ}
    (P : Measure (Fin N → EuclideanSpace ℝ (Fin 3))) [IsProbabilityMeasure P]
    (ρ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (h_nonneg : ∀ x : EuclideanSpace ℝ (Fin 3), 0 ≤ ρ x)
    (h_L1 : Integrable ρ volume)
    (h_marginal : (∑ i : Fin N, P.map (fun X => X i)) =
      volume.withDensity (fun x => ENNReal.ofReal (ρ x))) :
    (1 / 2 : ENNReal) * (∫⁻ p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
        ENNReal.ofReal (ρ p.1) * ENNReal.ofReal (ρ p.2) * (edist p.1 p.2)⁻¹
        ∂(volume.prod volume)) ≤
      (∫⁻ X : Fin N → EuclideanSpace ℝ (Fin 3),
        ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, (edist (X i) (X j))⁻¹ ∂P) +
        ENNReal.ofReal (9 / (10 * ((3 / (4 * Real.pi)) ^ (1 / 3 : ℝ)))) *
          ∫⁻ x : EuclideanSpace ℝ (Fin 3), ENNReal.ofReal (ρ x ^ (4 / 3 : ℝ)) := by
  exact classical_of_bound c0_const_pos LiebOxford.liebOxford_C0 P ρ h_nonneg h_L1 h_marginal

/-- **1b. Pure-`ℝ` Spinor-Wavefunction Lieb–Oxford Inequality (Two-Sided Bound)**
for arbitrary `N = n + 1 ≥ 1` particles and arbitrary finite spin type `σ`. -/
theorem liebOxford_stock_mathlib_two_sided
    {n : ℕ} {σ : Type*} [Fintype σ]
    (Ψ : (Fin (n + 1) → EuclideanSpace ℝ (Fin 3)) → (Fin (n + 1) → σ) → ℂ)
    (h_meas : ∀ s : Fin (n + 1) → σ, AEStronglyMeasurable (fun X => Ψ X s) volume)
    (h_L2 : ∀ s : Fin (n + 1) → σ, Integrable (fun X => ‖Ψ X s‖ ^ 2) volume)
    (h_norm : (∫ X : Fin (n + 1) → EuclideanSpace ℝ (Fin 3),
        ∑ s : Fin (n + 1) → σ, ‖Ψ X s‖ ^ 2) = 1)
    (h_rho43 : Integrable (fun x : EuclideanSpace ℝ (Fin 3) =>
      (∑ i : Fin (n + 1), ∫ Y : Fin n → EuclideanSpace ℝ (Fin 3),
        ∑ s : Fin (n + 1) → σ, ‖Ψ (i.insertNth x Y) s‖ ^ 2) ^ (4 / 3 : ℝ)) volume)
    (h_vee : Integrable (fun X : Fin (n + 1) → EuclideanSpace ℝ (Fin 3) =>
      (∑ s : Fin (n + 1) → σ, ‖Ψ X s‖ ^ 2) *
        ∑ i : Fin (n + 1), ∑ j ∈ Finset.Ioi i, ‖X i - X j‖⁻¹) volume) :
    let ρ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x =>
      ∑ i : Fin (n + 1), ∫ Y : Fin n → EuclideanSpace ℝ (Fin 3),
        ∑ s : Fin (n + 1) → σ, ‖Ψ (i.insertNth x Y) s‖ ^ 2
    (1 / 2 : ℝ) * (∫ x : EuclideanSpace ℝ (Fin 3),
        ∫ y : EuclideanSpace ℝ (Fin 3), ρ x * ρ y * ‖x - y‖⁻¹) -
      (∫ X : Fin (n + 1) → EuclideanSpace ℝ (Fin 3),
        (∑ s : Fin (n + 1) → σ, ‖Ψ X s‖ ^ 2) *
          ∑ i : Fin (n + 1), ∑ j ∈ Finset.Ioi i, ‖X i - X j‖⁻¹) ≤
      (4513 / (5000 * ((3 / (4 * Real.pi)) ^ (1 / 3 : ℝ)))) * ∫ x : EuclideanSpace ℝ (Fin 3), ρ x ^ (4 / 3 : ℝ) := by
  intro ρ
  have hΨ : LiebOxford.WavefunctionNorm1 Ψ := ⟨h_meas, h_L2, h_norm⟩
  have h := LiebOxford.liebOxford_wavefunction LiebOxford.liebOxford_1454984 hΨ h_rho43 h_vee
  change -(4513 / (5000 * ((3 / (4 * Real.pi)) ^ (1 / 3 : ℝ)))) * (∫ x : EuclideanSpace ℝ (Fin 3), ρ x ^ (4 / 3 : ℝ)) ≤
    (∫ X : Fin (n + 1) → EuclideanSpace ℝ (Fin 3),
      (∑ s : Fin (n + 1) → σ, ‖Ψ X s‖ ^ 2) *
        ∑ i : Fin (n + 1), ∑ j ∈ Finset.Ioi i, ‖X i - X j‖⁻¹) -
      (1 / 2 : ℝ) * (∫ x : EuclideanSpace ℝ (Fin 3),
        ∫ y : EuclideanSpace ℝ (Fin 3), ρ x * ρ y * ‖x - y‖⁻¹) at h
  linarith

/-- **2b. Clamp-Free Additive `ℝ≥0∞` Spinor-Wavefunction Lieb–Oxford Inequality (Two-Sided Bound)**
for normalized finite-spin wavefunctions with `ρ ∈ L^{4/3}(ℝ³)` (no finite-Coulomb-energy
hypothesis and no subtraction inside `ENNReal.ofReal`). -/
theorem liebOxford_ennreal_additive_stock_mathlib_two_sided
    {n : ℕ} {σ : Type*} [Fintype σ]
    (Ψ : (Fin (n + 1) → EuclideanSpace ℝ (Fin 3)) → (Fin (n + 1) → σ) → ℂ)
    (h_meas : ∀ s : Fin (n + 1) → σ, AEStronglyMeasurable (fun X => Ψ X s) volume)
    (h_L2 : ∀ s : Fin (n + 1) → σ, Integrable (fun X => ‖Ψ X s‖ ^ 2) volume)
    (h_norm : (∫ X : Fin (n + 1) → EuclideanSpace ℝ (Fin 3),
        ∑ s : Fin (n + 1) → σ, ‖Ψ X s‖ ^ 2) = 1)
    (h_rho43 : Integrable (fun x : EuclideanSpace ℝ (Fin 3) =>
      (∑ i : Fin (n + 1), ∫ Y : Fin n → EuclideanSpace ℝ (Fin 3),
        ∑ s : Fin (n + 1) → σ, ‖Ψ (i.insertNth x Y) s‖ ^ 2) ^ (4 / 3 : ℝ)) volume) :
    let ρ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x =>
      ∑ i : Fin (n + 1), ∫ Y : Fin n → EuclideanSpace ℝ (Fin 3),
        ∑ s : Fin (n + 1) → σ, ‖Ψ (i.insertNth x Y) s‖ ^ 2
    ENNReal.ofReal ((1 / 2 : ℝ) * ∫ x : EuclideanSpace ℝ (Fin 3),
        ∫ y : EuclideanSpace ℝ (Fin 3), ρ x * ρ y * ‖x - y‖⁻¹) ≤
      (∫⁻ X : Fin (n + 1) → EuclideanSpace ℝ (Fin 3),
        ENNReal.ofReal (∑ s : Fin (n + 1) → σ, ‖Ψ X s‖ ^ 2) *
          ∑ i : Fin (n + 1), ∑ j ∈ Finset.Ioi i, (edist (X i) (X j))⁻¹) +
        ENNReal.ofReal ((4513 / (5000 * ((3 / (4 * Real.pi)) ^ (1 / 3 : ℝ)))) *
          ∫ x : EuclideanSpace ℝ (Fin 3), ρ x ^ (4 / 3 : ℝ)) := by
  intro ρ
  have hΨ : LiebOxford.WavefunctionNorm1 Ψ := ⟨h_meas, h_L2, h_norm⟩
  have hLO :=
    (LiebOxford.liebOxford_wavefunction_ennreal LiebOxford.liebOxford_1454984 hΨ h_rho43).1
  rw [lintegral_singularPairCoulomb_wavefunctionMeasure hΨ] at hLO
  have hB_nn :
      0 ≤ (4513 / (5000 * ((3 / (4 * Real.pi)) ^ (1 / 3 : ℝ)))) * ∫ x : EuclideanSpace ℝ (Fin 3), ρ x ^ (4 / 3 : ℝ) :=
    mul_nonneg two_sided_const_pos.le (integral_nonneg fun x =>
      Real.rpow_nonneg (LiebOxford.wavefunctionDensity_nonneg Ψ x) _)
  exact ofReal_le_add_of_ofReal_sub_le hB_nn hLO

/-- **3b. Unconditional Clamp-Free Additive `ℝ≥0∞` Bound for Every Normalized Spinor Wavefunction (Two-Sided Bound)**
requiring only `L²` normalization (no `L^{4/3}` density hypothesis and no finite-Coulomb-energy
hypothesis). -/
theorem liebOxford_wavefunction_unconditional_stock_mathlib_two_sided
    {n : ℕ} {σ : Type*} [Fintype σ]
    (Ψ : (Fin (n + 1) → EuclideanSpace ℝ (Fin 3)) → (Fin (n + 1) → σ) → ℂ)
    (h_meas : ∀ s : Fin (n + 1) → σ, AEStronglyMeasurable (fun X => Ψ X s) volume)
    (h_L2 : ∀ s : Fin (n + 1) → σ, Integrable (fun X => ‖Ψ X s‖ ^ 2) volume)
    (h_norm : (∫ X : Fin (n + 1) → EuclideanSpace ℝ (Fin 3),
        ∑ s : Fin (n + 1) → σ, ‖Ψ X s‖ ^ 2) = 1) :
    let ρ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x =>
      ∑ i : Fin (n + 1), ∫ Y : Fin n → EuclideanSpace ℝ (Fin 3),
        ∑ s : Fin (n + 1) → σ, ‖Ψ (i.insertNth x Y) s‖ ^ 2
    (1 / 2 : ENNReal) * (∫⁻ p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
        ENNReal.ofReal (ρ p.1) * ENNReal.ofReal (ρ p.2) * (edist p.1 p.2)⁻¹
        ∂(volume.prod volume)) ≤
      (∫⁻ X : Fin (n + 1) → EuclideanSpace ℝ (Fin 3),
        ENNReal.ofReal (∑ s : Fin (n + 1) → σ, ‖Ψ X s‖ ^ 2) *
          ∑ i : Fin (n + 1), ∑ j ∈ Finset.Ioi i, (edist (X i) (X j))⁻¹) +
        ENNReal.ofReal (4513 / (5000 * ((3 / (4 * Real.pi)) ^ (1 / 3 : ℝ)))) *
          ∫⁻ x : EuclideanSpace ℝ (Fin 3), ENNReal.ofReal (ρ x ^ (4 / 3 : ℝ)) := by
  intro ρ
  have hΨ : LiebOxford.WavefunctionNorm1 Ψ := ⟨h_meas, h_L2, h_norm⟩
  have h := wavefunction_of_bound two_sided_const_pos LiebOxford.liebOxford_1454984 hΨ
  rw [lintegral_singularPairCoulomb_wavefunctionMeasure hΨ] at h
  exact h

/-- **4b. Classical Continuum `ℝ≥0∞` Lieb–Oxford Bound (Two-Sided Bound)**
for arbitrary `N`-particle probability measures satisfying the one-body marginal identity
`∑_i P.map (X ↦ X i) = volume.withDensity (ofReal ∘ ρ)`. -/
theorem liebOxford_classical_stock_mathlib_two_sided
    {N : ℕ}
    (P : Measure (Fin N → EuclideanSpace ℝ (Fin 3))) [IsProbabilityMeasure P]
    (ρ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (h_nonneg : ∀ x : EuclideanSpace ℝ (Fin 3), 0 ≤ ρ x)
    (h_L1 : Integrable ρ volume)
    (h_marginal : (∑ i : Fin N, P.map (fun X => X i)) =
      volume.withDensity (fun x => ENNReal.ofReal (ρ x))) :
    (1 / 2 : ENNReal) * (∫⁻ p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
        ENNReal.ofReal (ρ p.1) * ENNReal.ofReal (ρ p.2) * (edist p.1 p.2)⁻¹
        ∂(volume.prod volume)) ≤
      (∫⁻ X : Fin N → EuclideanSpace ℝ (Fin 3),
        ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, (edist (X i) (X j))⁻¹ ∂P) +
        ENNReal.ofReal (4513 / (5000 * ((3 / (4 * Real.pi)) ^ (1 / 3 : ℝ)))) *
          ∫⁻ x : EuclideanSpace ℝ (Fin 3), ENNReal.ofReal (ρ x ^ (4 / 3 : ℝ)) := by
  exact classical_of_bound two_sided_const_pos LiebOxford.liebOxford_1454984 P ρ h_nonneg h_L1 h_marginal

/-- **5. Pauli-Antisymmetric Fermionic Non-Vacuity Witness and Converse Bound**
establishing that all hypotheses of `liebOxford_stock_mathlib_C0` and
`liebOxford_stock_mathlib_two_sided` hold simultaneously for a Pauli-antisymmetric 2-electron
spin-1/2 wavefunction with indirect reduction `≥ 7 / 10`, and that replacing the constant by
`967 / 1000` is false. -/
theorem pauli_fermion_nonvacuity_and_converse_stock_mathlib :
    (∃ Ψ : (Fin 2 → EuclideanSpace ℝ (Fin 3)) → (Fin 2 → Fin 2) → ℂ,
      (∀ X s, Ψ (fun i => X (Fin.rev i)) (fun i => s (Fin.rev i)) = -Ψ X s) ∧
      (∀ s : Fin 2 → Fin 2, AEStronglyMeasurable (fun X => Ψ X s) volume) ∧
      (∀ s : Fin 2 → Fin 2, Integrable (fun X => ‖Ψ X s‖ ^ 2) volume) ∧
      (∫ X : Fin 2 → EuclideanSpace ℝ (Fin 3), ∑ s : Fin 2 → Fin 2, ‖Ψ X s‖ ^ 2) = 1 ∧
      Integrable (fun x : EuclideanSpace ℝ (Fin 3) =>
        (∑ i : Fin 2, ∫ Y : Fin 1 → EuclideanSpace ℝ (Fin 3),
          ∑ s : Fin 2 → Fin 2, ‖Ψ (i.insertNth x Y) s‖ ^ 2) ^ (4 / 3 : ℝ)) volume ∧
      Integrable (fun X : Fin 2 → EuclideanSpace ℝ (Fin 3) =>
        (∑ s : Fin 2 → Fin 2, ‖Ψ X s‖ ^ 2) *
          ∑ i : Fin 2, ∑ j ∈ Finset.Ioi i, ‖X i - X j‖⁻¹) volume ∧
      (7 / 10 : ℝ) ≤
        (let ρ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x =>
          ∑ i : Fin 2, ∫ Y : Fin 1 → EuclideanSpace ℝ (Fin 3),
            ∑ s : Fin 2 → Fin 2, ‖Ψ (i.insertNth x Y) s‖ ^ 2
        (1 / 2 : ℝ) * (∫ x : EuclideanSpace ℝ (Fin 3),
            ∫ y : EuclideanSpace ℝ (Fin 3), ρ x * ρ y * ‖x - y‖⁻¹) -
          (∫ X : Fin 2 → EuclideanSpace ℝ (Fin 3),
            (∑ s : Fin 2 → Fin 2, ‖Ψ X s‖ ^ 2) *
              ∑ i : Fin 2, ∑ j ∈ Finset.Ioi i, ‖X i - X j‖⁻¹))) ∧
    ¬ (∀ (n : ℕ) (Ψ : (Fin (n + 1) → EuclideanSpace ℝ (Fin 3)) → (Fin (n + 1) → Fin 2) → ℂ),
      (∀ s : Fin (n + 1) → Fin 2, AEStronglyMeasurable (fun X => Ψ X s) volume) →
      (∀ s : Fin (n + 1) → Fin 2, Integrable (fun X => ‖Ψ X s‖ ^ 2) volume) →
      (∫ X : Fin (n + 1) → EuclideanSpace ℝ (Fin 3),
        ∑ s : Fin (n + 1) → Fin 2, ‖Ψ X s‖ ^ 2) = 1 →
      Integrable (fun x : EuclideanSpace ℝ (Fin 3) =>
        (∑ i : Fin (n + 1), ∫ Y : Fin n → EuclideanSpace ℝ (Fin 3),
          ∑ s : Fin (n + 1) → Fin 2, ‖Ψ (i.insertNth x Y) s‖ ^ 2) ^ (4 / 3 : ℝ)) volume →
      Integrable (fun X : Fin (n + 1) → EuclideanSpace ℝ (Fin 3) =>
        (∑ s : Fin (n + 1) → Fin 2, ‖Ψ X s‖ ^ 2) *
          ∑ i : Fin (n + 1), ∑ j ∈ Finset.Ioi i, ‖X i - X j‖⁻¹) volume →
      let ρ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x =>
        ∑ i : Fin (n + 1), ∫ Y : Fin n → EuclideanSpace ℝ (Fin 3),
          ∑ s : Fin (n + 1) → Fin 2, ‖Ψ (i.insertNth x Y) s‖ ^ 2
      (1 / 2 : ℝ) * (∫ x : EuclideanSpace ℝ (Fin 3),
          ∫ y : EuclideanSpace ℝ (Fin 3), ρ x * ρ y * ‖x - y‖⁻¹) -
        (∫ X : Fin (n + 1) → EuclideanSpace ℝ (Fin 3),
          (∑ s : Fin (n + 1) → Fin 2, ‖Ψ X s‖ ^ 2) *
            ∑ i : Fin (n + 1), ∑ j ∈ Finset.Ioi i, ‖X i - X j‖⁻¹) ≤
        (967 / 1000 : ℝ) * ∫ x : EuclideanSpace ℝ (Fin 3), ρ x ^ (4 / 3 : ℝ)) := by
  constructor
  · have hu0_int : Integrable uBall0 volume := uniformBall_integrable zero_lt_one
    have hu1_int : Integrable uBall1 volume :=
      (uniformBall_integrable zero_lt_one).comp_sub_right pauliSep
    have hu0_val : (∫ x : LiebOxford.R3, uBall0 x) = 1 :=
      LiebOxford.uniformBall_integral zero_lt_one
    have hu1_val : (∫ x : LiebOxford.R3, uBall1 x) = 1 := by
      unfold uBall1
      rw [integral_sub_right_eq_self (LiebOxford.uniformBall 1) pauliSep]
      exact LiebOxford.uniformBall_integral zero_lt_one
    obtain ⟨h01_int, h01_val⟩ := integrable_and_integral_fin2_mul hu0_int hu1_int
    obtain ⟨h10_int, h10_val⟩ := integrable_and_integral_fin2_mul hu1_int hu0_int
    obtain ⟨hu0_f1_int, hu0_f1_val⟩ := integrable_and_integral_fin1 hu0_int
    obtain ⟨hu1_f1_int, hu1_f1_val⟩ := integrable_and_integral_fin1 hu1_int
    have hw_int : Integrable
        (fun X : Fin 2 → LiebOxford.R3 => ∑ s : Fin 2 → Fin 2, ‖pauliPsi X s‖ ^ 2) volume := by
      simp_rw [pauliPsi_sum_norm_sq]
      exact (h01_int.add h10_int).const_mul (1 / 2 : ℝ)
    have hw_val : (∫ X : Fin 2 → LiebOxford.R3, ∑ s : Fin 2 → Fin 2, ‖pauliPsi X s‖ ^ 2) = 1 := by
      simp_rw [pauliPsi_sum_norm_sq]
      rw [integral_const_mul, integral_add h01_int h10_int, h01_val, h10_val, hu0_val, hu1_val]
      norm_num
    have hρ_eq : ∀ x : LiebOxford.R3,
        (∑ i : Fin 2, ∫ Y : Fin 1 → EuclideanSpace ℝ (Fin 3),
          ∑ s : Fin 2 → Fin 2, ‖pauliPsi (i.insertNth x Y) s‖ ^ 2) = (uBall0 + uBall1) x := by
      intro x
      simp only [Pi.add_apply]
      rw [Fin.sum_univ_two]
      have hslot0 : (fun Y : Fin 1 → LiebOxford.R3 =>
          ∑ s : Fin 2 → Fin 2, ‖pauliPsi ((0 : Fin 2).insertNth x Y) s‖ ^ 2) =
          fun Y => (1 / 2 : ℝ) * (uBall0 x * uBall1 (Y 0) + uBall1 x * uBall0 (Y 0)) := by
        ext Y; rw [pauliPsi_sum_norm_sq]; simp
      have hslot1 : (fun Y : Fin 1 → LiebOxford.R3 =>
          ∑ s : Fin 2 → Fin 2, ‖pauliPsi ((1 : Fin 2).insertNth x Y) s‖ ^ 2) =
          fun Y => (1 / 2 : ℝ) * (uBall0 (Y 0) * uBall1 x + uBall1 (Y 0) * uBall0 x) := by
        ext Y; rw [pauliPsi_sum_norm_sq]; rfl
      rw [hslot0, hslot1, integral_const_mul, integral_const_mul,
        integral_add (hu1_f1_int.const_mul (uBall0 x)) (hu0_f1_int.const_mul (uBall1 x)),
        integral_add (hu0_f1_int.mul_const (uBall1 x)) (hu1_f1_int.mul_const (uBall0 x)),
        integral_const_mul, integral_const_mul, integral_mul_const, integral_mul_const,
        hu0_f1_val, hu1_f1_val, hu0_val, hu1_val]
      ring
    have hvee_int : Integrable (fun X : Fin 2 → LiebOxford.R3 =>
        (∑ s : Fin 2 → Fin 2, ‖pauliPsi X s‖ ^ 2) * ‖X 0 - X 1‖⁻¹) volume := by
      have hker_meas : Measurable (fun X : Fin 2 → LiebOxford.R3 => ‖X 0 - X 1‖⁻¹) :=
        (((continuous_apply 0).sub (continuous_apply 1)).norm.measurable).inv
      refine (hw_int.const_mul (1 / 2 : ℝ)).mono'
        (hw_int.aestronglyMeasurable.mul hker_meas.aestronglyMeasurable)
        (ae_of_all _ fun X => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (inv_nonneg.mpr (norm_nonneg _)))]
      exact pauli_vee_pointwise_le X
    refine ⟨pauliPsi, ?_, ?_, ?_, hw_val, ?_, ?_, ?_⟩
    · intro X s
      unfold pauliPsi
      rw [spinSinglet_rev, pauliSpatial_rev]
      push_cast; ring
    · exact fun s => (pauliPsi_measurable s).aestronglyMeasurable
    · intro s
      simp_rw [pauliPsi_norm_sq]
      exact ((h01_int.add h10_int).const_mul (1 / 4 : ℝ)).const_mul ((spinSinglet s) ^ 2)
    · have hpow_eq : (fun x : LiebOxford.R3 =>
          (∑ i : Fin 2, ∫ Y : Fin 1 → EuclideanSpace ℝ (Fin 3),
            ∑ s : Fin 2 → Fin 2, ‖pauliPsi (i.insertNth x Y) s‖ ^ 2) ^ (4 / 3 : ℝ)) =
          fun x => uBall0 x ^ (4 / 3 : ℝ) + uBall1 x ^ (4 / 3 : ℝ) := by
        ext x
        rw [hρ_eq x, Pi.add_apply]
        by_cases h0 : uBall0 x = 0
        · rw [h0, zero_add, Real.zero_rpow (by norm_num), zero_add]
        · have h1 : uBall1 x = 0 := (mul_eq_zero.mp (uBall0_mul_uBall1 x)).resolve_left h0
          rw [h1, add_zero, Real.zero_rpow (by norm_num), add_zero]
      rw [hpow_eq]
      exact (uniformBall_l43_integrable zero_lt_one).add
        ((uniformBall_l43_integrable zero_lt_one).comp_sub_right pauliSep)
    · simpa only [pair_sum_fin2] using hvee_int
    · have hu0_ci : LiebOxford.CoulombIntegrable uBall0 := uniformBall_coulombIntegrable zero_lt_one
      have hu1_ci : LiebOxford.CoulombIntegrable uBall1 := uniformBall_shift_coulombIntegrable zero_lt_one pauliSep
      have hρ_ci : LiebOxford.CoulombIntegrable (uBall0 + uBall1) := hu0_ci.add hu1_ci
      have hdir_ge : (6 / 5 : ℝ) ≤
          (1 / 2 : ℝ) * ∫ x : LiebOxford.R3,
            ∫ y : LiebOxford.R3, (uBall0 + uBall1) x * (uBall0 + uBall1) y * ‖x - y‖⁻¹ := by
        change (6 / 5 : ℝ) ≤ LiebOxford.DirectCoulomb (uBall0 + uBall1)
        rw [LiebOxford.DirectCoulomb_eq_bilinear hρ_ci]
        unfold LiebOxford.DirectCoulombBilinear
        have hmono : (∫ p : LiebOxford.R3 × LiebOxford.R3,
              (uBall0 p.1 * uBall0 p.2 * ‖p.1 - p.2‖⁻¹ +
                uBall1 p.1 * uBall1 p.2 * ‖p.1 - p.2‖⁻¹) ∂(volume.prod volume)) ≤
            ∫ p : LiebOxford.R3 × LiebOxford.R3,
              (uBall0 + uBall1) p.1 * (uBall0 + uBall1) p.2 * ‖p.1 - p.2‖⁻¹
              ∂(volume.prod volume) := by
          refine integral_mono (hu0_ci.2.add hu1_ci.2) hρ_ci.2 fun p => ?_
          simp only [Pi.add_apply]
          have h0p1 := uniformBall_nonneg zero_lt_one p.1
          have h0p2 := uniformBall_nonneg zero_lt_one p.2
          have h1p1 := uniformBall_nonneg zero_lt_one (p.1 - pauliSep)
          have h1p2 := uniformBall_nonneg zero_lt_one (p.2 - pauliSep)
          have hcross_nn : 0 ≤ (uBall0 p.1 * uBall1 p.2 + uBall1 p.1 * uBall0 p.2) * ‖p.1 - p.2‖⁻¹ := by
            unfold uBall0 uBall1; positivity
          linarith
        have hself0 : (1 / 2 : ℝ) * (∫ p : LiebOxford.R3 × LiebOxford.R3,
            uBall0 p.1 * uBall0 p.2 * ‖p.1 - p.2‖⁻¹ ∂(volume.prod volume)) = 3 / 5 := by
          have hs := uniformBall_selfEnergy_one
          change LiebOxford.DirectCoulomb uBall0 = 3 / 5 at hs
          rw [LiebOxford.DirectCoulomb_eq_bilinear hu0_ci] at hs
          exact hs
        have hself1 : (1 / 2 : ℝ) * (∫ p : LiebOxford.R3 × LiebOxford.R3,
            uBall1 p.1 * uBall1 p.2 * ‖p.1 - p.2‖⁻¹ ∂(volume.prod volume)) = 3 / 5 :=
          uniformBall_shift_selfEnergy_one pauliSep
        rw [integral_add hu0_ci.2 hu1_ci.2] at hmono
        linarith
      have hvee_le : (∫ X : Fin 2 → LiebOxford.R3,
          (∑ s : Fin 2 → Fin 2, ‖pauliPsi X s‖ ^ 2) *
            ∑ i : Fin 2, ∑ j ∈ Finset.Ioi i, ‖X i - X j‖⁻¹) ≤ 1 / 2 := by
        simp_rw [pair_sum_fin2]
        calc
          (∫ X : Fin 2 → LiebOxford.R3,
              (∑ s : Fin 2 → Fin 2, ‖pauliPsi X s‖ ^ 2) * ‖X 0 - X 1‖⁻¹)
            ≤ ∫ X : Fin 2 → LiebOxford.R3,
                (1 / 2 : ℝ) * (∑ s : Fin 2 → Fin 2, ‖pauliPsi X s‖ ^ 2) :=
              integral_mono hvee_int (hw_int.const_mul (1 / 2 : ℝ)) pauli_vee_pointwise_le
          _ = (1 / 2 : ℝ) * ∫ X : Fin 2 → LiebOxford.R3,
                ∑ s : Fin 2 → Fin 2, ‖pauliPsi X s‖ ^ 2 := integral_const_mul _ _
          _ = 1 / 2 := by rw [hw_val]; norm_num
      dsimp only
      simp_rw [hρ_eq]
      linarith
  · intro h_false
    let Ψ₁ : (Fin 1 → EuclideanSpace ℝ (Fin 3)) → (Fin 1 → Fin 2) → ℂ :=
      fun X s => if s 0 = 0 then ((Real.sqrt (LiebOxford.uniformBall 1 (X 0)) : ℝ) : ℂ) else 0
    have hsum_sq₁ : ∀ X : Fin 1 → LiebOxford.R3,
        (∑ s : Fin 1 → Fin 2, ‖Ψ₁ X s‖ ^ 2) = LiebOxford.uniformBall 1 (X 0) := by
      intro X
      let e : Fin 2 ≃ (Fin 1 → Fin 2) :=
        { toFun := fun a _ => a
          invFun := fun s => s 0
          left_inv := fun _ => rfl
          right_inv := fun s => by ext i; fin_cases i; rfl }
      rw [← e.sum_comp, Fin.sum_univ_two]
      have h10 : ((1 : Fin 2) = 0) ↔ False := by decide
      simp only [e, Equiv.coe_fn_mk, Ψ₁, ↓reduceIte, h10, norm_zero, sq, mul_zero, add_zero]
      rw [Complex.norm_real, Real.norm_eq_abs, ← sq, sq_abs]
      exact Real.sq_sqrt (uniformBall_nonneg zero_lt_one (X 0))
    obtain ⟨hub_f1_int, hub_f1_val⟩ :=
      integrable_and_integral_fin1 (uniformBall_integrable zero_lt_one)
    have h_meas₁ : ∀ s : Fin 1 → Fin 2, AEStronglyMeasurable (fun X => Ψ₁ X s) volume := by
      intro s
      dsimp only [Ψ₁]
      by_cases hs : s 0 = 0
      · simp only [hs, ↓reduceIte]
        exact (Complex.continuous_ofReal.measurable.comp
          (Real.continuous_sqrt.measurable.comp
            ((uniformBall_measurable 1).comp
              (measurable_pi_apply 0)))).aestronglyMeasurable
      · simp only [hs, ↓reduceIte]
        exact aestronglyMeasurable_const
    have h_L2₁ : ∀ s : Fin 1 → Fin 2, Integrable (fun X => ‖Ψ₁ X s‖ ^ 2) volume := by
      intro s
      dsimp only [Ψ₁]
      by_cases hs : s 0 = 0
      · simp only [hs, ↓reduceIte]
        refine hub_f1_int.congr (ae_of_all _ fun X => ?_)
        dsimp only
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
        exact (Real.sq_sqrt (uniformBall_nonneg zero_lt_one (X 0))).symm
      · simp only [hs, ↓reduceIte, norm_zero, sq, mul_zero]
        exact integrable_zero _ _ _
    have h_norm₁ : (∫ X : Fin 1 → EuclideanSpace ℝ (Fin 3),
        ∑ s : Fin 1 → Fin 2, ‖Ψ₁ X s‖ ^ 2) = 1 := by
      simp_rw [hsum_sq₁]
      rw [hub_f1_val]
      exact LiebOxford.uniformBall_integral zero_lt_one
    have hρ₁_eq : ∀ x : EuclideanSpace ℝ (Fin 3),
        (∑ i : Fin 1, ∫ Y : Fin 0 → EuclideanSpace ℝ (Fin 3),
          ∑ s : Fin 1 → Fin 2, ‖Ψ₁ (i.insertNth x Y) s‖ ^ 2) =
        LiebOxford.uniformBall 1 x := by
      have : IsProbabilityMeasure (volume : Measure (Fin 0 → LiebOxford.R3)) := instProbFin0R3
      intro x
      rw [Fin.sum_univ_one]
      simp_rw [hsum_sq₁, Fin.insertNth_apply_same]
      simp [integral_const, probReal_univ]
    have h_rho43₁ : Integrable (fun x : EuclideanSpace ℝ (Fin 3) =>
        (∑ i : Fin 1, ∫ Y : Fin 0 → EuclideanSpace ℝ (Fin 3),
          ∑ s : Fin 1 → Fin 2, ‖Ψ₁ (i.insertNth x Y) s‖ ^ 2) ^ (4 / 3 : ℝ)) volume := by
      simp_rw [hρ₁_eq]
      exact uniformBall_l43_integrable zero_lt_one
    have hI0 : Finset.Ioi (0 : Fin 1) = ∅ := by decide
    have hpair0 : ∀ X : Fin 1 → LiebOxford.R3,
        (∑ i : Fin 1, ∑ j ∈ Finset.Ioi i, ‖X i - X j‖⁻¹) = 0 := by
      intro X
      rw [Fin.sum_univ_one, hI0, Finset.sum_empty]
    have h_vee₁ : Integrable (fun X : Fin 1 → EuclideanSpace ℝ (Fin 3) =>
        (∑ s : Fin 1 → Fin 2, ‖Ψ₁ X s‖ ^ 2) *
          ∑ i : Fin 1, ∑ j ∈ Finset.Ioi i, ‖X i - X j‖⁻¹) volume := by
      simp_rw [hpair0, mul_zero]
      exact integrable_zero _ _ _
    have hbad := h_false 0 Ψ₁ h_meas₁ h_L2₁ h_norm₁ h_rho43₁ h_vee₁
    simp only [hρ₁_eq, hpair0, mul_zero, integral_zero, sub_zero] at hbad
    have hdir : (1 / 2 : ℝ) * (∫ x : LiebOxford.R3,
        ∫ y : LiebOxford.R3,
          LiebOxford.uniformBall 1 x * LiebOxford.uniformBall 1 y * ‖x - y‖⁻¹) = 3 / 5 :=
      uniformBall_selfEnergy_one
    rw [hdir] at hbad
    let J : ℝ := ∫ x : LiebOxford.R3, LiebOxford.uniformBall 1 x ^ (4 / 3 : ℝ)
    change (3 / 5 : ℝ) ≤ (967 / 1000 : ℝ) * J at hbad
    have hJ3 : J ^ 3 = 3 / (4 * Real.pi) := uniformBall_one_l43_cube
    have hcube_ge : (3 / 5 : ℝ) ^ 3 ≤ ((967 / 1000 : ℝ) * J) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) hbad 3
    have hcube_lt : ((967 / 1000 : ℝ) * J) ^ 3 < (3 / 5 : ℝ) ^ 3 := by
      have hpi : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
      have hdiv : 3 / (4 * Real.pi) < 3 / (4 * 3.141592) :=
        div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith)
      calc
        ((967 / 1000 : ℝ) * J) ^ 3
          = (967 / 1000 : ℝ) ^ 3 * J ^ 3 := mul_pow _ _ 3
        _ = (967 / 1000 : ℝ) ^ 3 * (3 / (4 * Real.pi)) := by rw [hJ3]
        _ < (967 / 1000 : ℝ) ^ 3 * (3 / (4 * 3.141592)) :=
          mul_lt_mul_of_pos_left hdiv (by norm_num)
        _ < (3 / 5 : ℝ) ^ 3 := by norm_num
    linarith

end LiebOxfordChallengeC0

#print axioms LiebOxfordChallengeC0.liebOxford_stock_mathlib_C0
#print axioms LiebOxfordChallengeC0.liebOxford_ennreal_additive_stock_mathlib_C0
#print axioms LiebOxfordChallengeC0.liebOxford_wavefunction_unconditional_stock_mathlib_C0
#print axioms LiebOxfordChallengeC0.liebOxford_classical_stock_mathlib_C0
#print axioms LiebOxfordChallengeC0.liebOxford_stock_mathlib_two_sided
#print axioms LiebOxfordChallengeC0.liebOxford_ennreal_additive_stock_mathlib_two_sided
#print axioms LiebOxfordChallengeC0.liebOxford_wavefunction_unconditional_stock_mathlib_two_sided
#print axioms LiebOxfordChallengeC0.liebOxford_classical_stock_mathlib_two_sided
#print axioms LiebOxfordChallengeC0.pauli_fermion_nonvacuity_and_converse_stock_mathlib
#print axioms LiebOxford.liebOxford_C0
#print axioms LiebOxford.liebOxford_1454984
#print axioms LiebOxford.liebOxford_wavefunction
#print axioms LiebOxford.liebOxford_wavefunction_ennreal
