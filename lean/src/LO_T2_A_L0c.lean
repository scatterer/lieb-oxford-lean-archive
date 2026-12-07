import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import LO_T2_A_L0a
import LO_T2_A_L0b

/-!
# Lemma 0c (`T2L0cStatement`)

Proves `l0c_of (h0a : T2L0aStatement) (h0b : T2L0bStatement) : T2L0cStatement` and instantiates
`l0c : T2L0cStatement := l0c_of l0a l0b`.

Jointly conditions all `N` coordinates onto growing balls and density sublevels
`conditioningSites h n`, extracts pointwise-monotone Borel Radon–Nikodym densities `f n ↑ h`,
verifies `RawState (P_n n) (h_n n)` via Lemma 0a, and proves convergence of `raw.energy`,
`raw.power`, and `pairEnergy` via dominated convergence and Lemma 0b's product-kernel identity.
-/

open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology
open LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)

namespace LiebOxford.Blueprint.T2.A

noncomputable section

local notation "ν" => Units.raw.space

private theorem measure_finset_sum_apply_0c {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

private theorem runningMax_def {α : Type*} (g : ℕ → α → ℝ) :
    ∃ f : ℕ → α → ℝ,
      (∀ x, f 0 x = g 0 x) ∧
      (∀ n x, f (n + 1) x = max (f n x) (g (n + 1) x)) :=
  ⟨Nat.rec (g 0) (fun n acc x => max (acc x) (g (n + 1) x)), fun _ => rfl, fun _ _ => rfl⟩

private theorem ae_le_of_setLIntegral_le {f g : R3 → ℝ≥0∞} {μ : Measure R3}
    (hf : Measurable f) (hg : Measurable g) (hg_fin : ∫⁻ x, g x ∂μ ≠ ⊤)
    (hle : ∀ s, MeasurableSet s → ∫⁻ x in s, f x ∂μ ≤ ∫⁻ x in s, g x ∂μ) :
    f ≤ᵐ[μ] g := by
  let E := {x | g x < f x}
  have hE : MeasurableSet E := measurableSet_lt hg hf
  have hE_fin : ∫⁻ x in E, g x ∂μ ≠ ⊤ :=
    ne_top_of_le_ne_top hg_fin (lintegral_mono' Measure.restrict_le_self le_rfl)
  have hsub : ∫⁻ x in E, (f x - g x) ∂μ = 0 := by
    rw [lintegral_sub hg hE_fin (ae_restrict_of_forall_mem hE fun _ hx => le_of_lt hx)]
    exact tsub_eq_zero_of_le (hle E hE)
  have hae0 : ∀ᵐ x ∂(Measure.restrict μ E), f x - g x = 0 :=
    (lintegral_eq_zero_iff (hf.sub hg)).mp hsub
  have haeF : ∀ᵐ x ∂(Measure.restrict μ E), False := by
    filter_upwards [hae0, ae_restrict_mem hE] with x h0 hx
    exact not_le_of_gt hx (tsub_eq_zero_iff_le.mp h0)
  have hμE : μ E = 0 := by
    have h1 : (Measure.restrict μ E) univ = 0 := by simpa [ae_iff] using haeF
    rwa [Measure.restrict_apply_univ] at h1
  rw [Filter.EventuallyLE, ae_iff]
  simpa [E, not_le] using hμE

/-- R1 wiring for Lemma 0c: derives `T2L0cStatement` from `T2L0aStatement` and `T2L0bStatement`. -/
theorem l0c_of (h0a : T2L0aStatement) (h0b : T2L0bStatement) : T2L0cStatement := by
  intro N P h hN hS hhM
  dsimp only
  have : IsProbabilityMeasure P := hS.prob
  have : IsFiniteMeasureOnCompacts ν := by
    change IsFiniteMeasureOnCompacts (ENNReal.ofReal (c ^ 3) • (volume : Measure R3))
    exact ⟨fun K hK => by rw [smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top⟩
  have : SigmaFinite ν := inferInstance
  obtain ⟨hhInt, hh43, hhNN, hMarg, _, _, _, _, _⟩ := h0a.1 hS
  let S := conditioningSites h
  let A := conditioningEvent N h
  let p := conditioningProb P h
  let P_n := conditionedLaw P h
  have hSiteMeas (n : ℕ) : MeasurableSet (S n) :=
    measurableSet_ball.inter (measurableSet_le hhM measurable_const)
  have hEvEq (n : ℕ) : A n = ⋂ i : Fin N, (fun X : Config N => X i) ⁻¹' S n := by
    ext X; simp [A, conditioningEvent, S]
  have hEvMeas (n : ℕ) : MeasurableSet (A n) := by
    rw [hEvEq n]
    exact MeasurableSet.iInter fun i => measurable_pi_apply i (hSiteMeas n)
  have hSiteMono : Monotone S := by
    intro m n hmn x hx
    have hle : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
    exact ⟨Metric.ball_subset_ball hle hx.1, hx.2.trans hle⟩
  have hEvMono : Monotone A := fun m n hmn X hX i => hSiteMono hmn (hX i)
  have hEvUnion : (⋃ n : ℕ, A n) = univ := by
    ext X
    simp only [mem_iUnion, mem_univ, iff_true]
    have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    let M : ℝ := Finset.univ.sup' hne (fun i => max ‖X i‖ (h (X i)))
    obtain ⟨n, hn⟩ := exists_nat_gt M
    refine ⟨n, fun i => ?_⟩
    have hle : max ‖X i‖ (h (X i)) ≤ M := Finset.le_sup' (fun j => max ‖X j‖ (h (X j))) (Finset.mem_univ i)
    have hnorm : ‖X i‖ < (n : ℝ) + 1 := lt_of_le_of_lt ((le_max_left _ _).trans hle) (by linarith)
    have hhle : h (X i) ≤ (n : ℝ) + 1 := ((le_max_right _ _).trans hle).trans (by linarith)
    exact ⟨by simpa [Metric.mem_ball, dist_zero_right] using hnorm, hhle⟩
  have hpMono : Monotone p := fun m n hmn => measure_mono (hEvMono hmn)
  have hpLe1 (n : ℕ) : p n ≤ 1 := (measure_mono (subset_univ _)).trans_eq measure_univ
  have hpLim : Tendsto p atTop (𝓝 1) := by
    have h1 := tendsto_measure_iUnion_atTop (μ := P) hEvMono
    rwa [hEvUnion, measure_univ] at h1
  -- Unnormalized restricted marginals μ n and their Radon–Nikodym densities.
  let μ : ℕ → Measure R3 := fun n =>
    ∑ i : Fin N, Measure.map (fun X : Config N => X i) (P.restrict (A n))
  let νn : ℕ → Measure R3 := fun n =>
    Measure.withDensity ν (fun x => ENNReal.ofReal ((S n).indicator h x))
  have hμ_apply (n : ℕ) {E : Set R3} (hE : MeasurableSet E) :
      μ n E = ∑ i : Fin N, P ((fun X : Config N => X i) ⁻¹' E ∩ A n) := by
    dsimp [μ]
    rw [measure_finset_sum_apply_0c]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Measure.map_apply (measurable_pi_apply i) hE,
      Measure.restrict_apply (measurable_pi_apply i hE)]
  have hμ_le_νn (n : ℕ) : μ n ≤ νn n := by
    refine Measure.le_iff.mpr fun E hE => ?_
    rw [hμ_apply n hE, withDensity_apply _ hE]
    have hsub (i : Fin N) :
        (fun X : Config N => X i) ⁻¹' E ∩ A n ⊆ (fun X : Config N => X i) ⁻¹' (E ∩ S n) :=
      fun X hX => ⟨hX.1, hX.2 i⟩
    have hstep1 : (∑ i : Fin N, P ((fun X : Config N => X i) ⁻¹' E ∩ A n)) ≤
        ∑ i : Fin N, P ((fun X : Config N => X i) ⁻¹' (E ∩ S n)) :=
      Finset.sum_le_sum fun i _ => measure_mono (hsub i)
    have hstep2 : (∑ i : Fin N, P ((fun X : Config N => X i) ⁻¹' (E ∩ S n))) =
        ∫⁻ x in E ∩ S n, ENNReal.ofReal (h x) ∂ν := by
      have h1 : (∑ i : Fin N, Measure.map (fun X : Config N => X i) P) (E ∩ S n) =
          (Measure.withDensity ν (fun x => ENNReal.ofReal (h x))) (E ∩ S n) :=
        congrArg (fun m : Measure R3 => m (E ∩ S n)) hMarg
      rw [measure_finset_sum_apply_0c, withDensity_apply _ (hE.inter (hSiteMeas n))] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact (Measure.map_apply (measurable_pi_apply i) (hE.inter (hSiteMeas n))).symm
    have hstep3 : (∫⁻ x in E ∩ S n, ENNReal.ofReal (h x) ∂ν) =
        ∫⁻ x in E, ENNReal.ofReal ((S n).indicator h x) ∂ν := by
      have hind : (fun x => ENNReal.ofReal ((S n).indicator h x)) =
          (S n).indicator (fun x => ENNReal.ofReal (h x)) := by
        funext x; by_cases hx : x ∈ S n <;> simp [hx]
      rw [hind, lintegral_indicator (hSiteMeas n), Measure.restrict_restrict (hSiteMeas n),
        inter_comm]
    exact hstep1.trans_eq (hstep2.trans hstep3)
  have hμ_mono : Monotone μ := by
    intro m n hmn
    refine Measure.le_iff.mpr fun E hE => ?_
    rw [hμ_apply m hE, hμ_apply n hE]
    exact Finset.sum_le_sum fun i _ => measure_mono (inter_subset_inter_right _ (hEvMono hmn))
  have hμ_fin (n : ℕ) : IsFiniteMeasure (μ n) := by
    constructor
    rw [hμ_apply n MeasurableSet.univ]
    refine lt_of_le_of_lt (Finset.sum_le_sum fun i _ =>
      (measure_mono (subset_univ _)).trans_eq (measure_univ (μ := P))) ?_
    simp
  have hμ_ac (n : ℕ) : μ n ≪ ν := by
    refine Measure.AbsolutelyContinuous.mk fun E hE hν0 => ?_
    have h1 := Measure.le_iff.mp (hμ_le_νn n) E hE
    have h2 : νn n E = 0 := by
      rw [withDensity_apply _ hE, Measure.restrict_eq_zero.mpr hν0, lintegral_zero_measure]
    exact le_antisymm (h1.trans_eq h2) zero_le
  have hrn_le_ind (n : ℕ) :
      (μ n).rnDeriv ν ≤ᵐ[ν] fun x => ENNReal.ofReal ((S n).indicator h x) := by
    refine ae_le_of_setLIntegral_le (Measure.measurable_rnDeriv (μ n) ν)
      ((hhM.indicator (hSiteMeas n)).ennreal_ofReal) ?_ fun s hs => ?_
    · have hle : ∫⁻ x, ENNReal.ofReal ((S n).indicator h x) ∂ν ≤ ∫⁻ x, ENNReal.ofReal (h x) ∂ν :=
        lintegral_mono fun x => ENNReal.ofReal_le_ofReal (indicator_le_self' (fun y _ => hhNN y) x)
      rw [← ofReal_integral_eq_lintegral_ofReal hhInt (ae_of_all _ hhNN)] at hle
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
    · rw [← withDensity_apply _ hs, Measure.withDensity_rnDeriv_eq (μ n) ν (hμ_ac n),
        ← withDensity_apply _ hs]
      exact Measure.le_iff.mp (hμ_le_νn n) s hs
  have hrn_mono (n : ℕ) : (μ n).rnDeriv ν ≤ᵐ[ν] (μ (n + 1)).rnDeriv ν := by
    refine ae_le_of_setLIntegral_le (Measure.measurable_rnDeriv (μ n) ν)
      (Measure.measurable_rnDeriv (μ (n + 1)) ν) ?_ fun s hs => ?_
    · have h1 : ∫⁻ x, (μ (n + 1)).rnDeriv ν x ∂ν = μ (n + 1) univ := by
        simpa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] using
          congrArg (fun m : Measure R3 => m univ) (Measure.withDensity_rnDeriv_eq (μ (n + 1)) ν (hμ_ac (n + 1)))
      rw [h1]
      exact measure_ne_top (μ (n + 1)) univ
    · rw [← withDensity_apply _ hs, Measure.withDensity_rnDeriv_eq (μ n) ν (hμ_ac n),
        ← withDensity_apply _ hs, Measure.withDensity_rnDeriv_eq (μ (n + 1)) ν (hμ_ac (n + 1))]
      exact Measure.le_iff.mp (hμ_mono (Nat.le_succ n)) s hs
  -- Clamped Borel densities g n and pointwise-monotone running maxima f n.
  let g : ℕ → R3 → ℝ := fun n x =>
    min (((μ n).rnDeriv ν x).toReal) ((S n).indicator h x)
  have hg_meas (n : ℕ) : Measurable (g n) :=
    (Measure.measurable_rnDeriv (μ n) ν).ennreal_toReal.min (hhM.indicator (hSiteMeas n))
  have hg_nn (n : ℕ) (x : R3) : 0 ≤ g n x :=
    le_min ENNReal.toReal_nonneg (indicator_nonneg (fun y _ => hhNN y) x)
  have hg_le_ind (n : ℕ) (x : R3) : g n x ≤ (S n).indicator h x := min_le_right _ _
  have hg_ae_rn (n : ℕ) : (fun x => ENNReal.ofReal (g n x)) =ᵐ[ν] (μ n).rnDeriv ν := by
    filter_upwards [hrn_le_ind n] with x hx
    have hfin : (μ n).rnDeriv ν x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hx
    have hle_real : ((μ n).rnDeriv ν x).toReal ≤ (S n).indicator h x := by
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hx
      rwa [ENNReal.toReal_ofReal (indicator_nonneg (fun y _ => hhNN y) x)] at h1
    dsimp [g]
    rw [min_eq_left hle_real, ENNReal.ofReal_toReal hfin]
  have hg_mono_ae (n : ℕ) : g n ≤ᵐ[ν] g (n + 1) := by
    filter_upwards [hg_ae_rn n, hg_ae_rn (n + 1), hrn_mono n] with x h1 h2 h3
    have h4 : ENNReal.ofReal (g n x) ≤ ENNReal.ofReal (g (n + 1) x) := by
      rw [h1, h2]; exact h3
    exact (ENNReal.ofReal_le_ofReal_iff (hg_nn (n + 1) x)).mp h4
  obtain ⟨f, hf0, hfsucc⟩ := runningMax_def g
  have hf_meas (n : ℕ) : Measurable (f n) := by
    induction n with
    | zero =>
      have : f 0 = g 0 := funext hf0
      rw [this]; exact hg_meas 0
    | succ n ih =>
      have : f (n + 1) = fun x => max (f n x) (g (n + 1) x) := funext (hfsucc n)
      rw [this]; exact ih.max (hg_meas (n + 1))
  have hf_nn (n : ℕ) (x : R3) : 0 ≤ f n x := by
    induction n with
    | zero => rw [hf0]; exact hg_nn 0 x
    | succ n ih => rw [hfsucc]; exact le_max_of_le_left ih
  have hf_le_ind (n : ℕ) (x : R3) : f n x ≤ (S n).indicator h x := by
    induction n with
    | zero => rw [hf0]; exact hg_le_ind 0 x
    | succ n ih =>
      rw [hfsucc]
      refine max_le (ih.trans ?_) (hg_le_ind (n + 1) x)
      exact indicator_le_indicator_of_subset (hSiteMono (Nat.le_succ n)) hhNN x
  have hf_le_h (n : ℕ) (x : R3) : f n x ≤ h x :=
    (hf_le_ind n x).trans (indicator_le_self' (fun y _ => hhNN y) x)
  have hf_zero_out (n : ℕ) (x : R3) (hx : x ∉ S n) : f n x = 0 :=
    le_antisymm ((hf_le_ind n x).trans_eq (indicator_of_notMem hx h)) (hf_nn n x)
  have hf_mono_step (n : ℕ) (x : R3) : f n x ≤ f (n + 1) x := by
    rw [hfsucc]; exact le_max_left _ _
  have hf_mono : Monotone f := monotone_nat_of_le_succ fun n x => hf_mono_step n x
  have hf_ae_g (n : ℕ) : f n =ᵐ[ν] g n := by
    induction n with
    | zero => exact ae_of_all _ (hf0)
    | succ n ih =>
      filter_upwards [ih, hg_mono_ae n] with x h1 h2
      rw [hfsucc, h1, max_eq_right h2]
  have hf_wd (n : ℕ) : Measure.withDensity ν (fun x => ENNReal.ofReal (f n x)) = μ n := by
    have hae : (fun x => ENNReal.ofReal (f n x)) =ᵐ[ν] (μ n).rnDeriv ν :=
      Filter.EventuallyEq.trans ((hf_ae_g n).mono fun x hx => congrArg ENNReal.ofReal hx) (hg_ae_rn n)
    rw [withDensity_congr_ae hae, Measure.withDensity_rnDeriv_eq (μ n) ν (hμ_ac n)]
  -- Pointwise a.e. limit f n x → h x.
  have hf_tendsto_ae : ∀ᵐ x ∂ν, Tendsto (fun n => f n x) atTop (𝓝 (h x)) := by
    let fLim : R3 → ℝ := fun x => ⨆ n : ℕ, f n x
    have hf_lim_pt (x : R3) : Tendsto (fun n => f n x) atTop (𝓝 (fLim x)) :=
      tendsto_atTop_ciSup (fun m n hmn => hf_mono hmn x) ⟨h x, fun _ ⟨n, hn⟩ => hn ▸ hf_le_h n x⟩
    have hfLim_meas : Measurable fLim :=
      measurable_of_tendsto_metrizable hf_meas (tendsto_pi_nhds.mpr hf_lim_pt)
    have hfLim_le (x : R3) : fLim x ≤ h x := ciSup_le fun n => hf_le_h n x
    have hfLim_nn (x : R3) : 0 ≤ fLim x :=
      (hf_nn 0 x).trans (le_ciSup (⟨h x, fun _ ⟨n, hn⟩ => hn ▸ hf_le_h n x⟩) 0)
    have hofReal_sup (x : R3) : (⨆ n : ℕ, ENNReal.ofReal (f n x)) = ENNReal.ofReal (fLim x) := by
      refine tendsto_nhds_unique (tendsto_atTop_iSup fun m n hmn =>
        ENNReal.ofReal_le_ofReal (hf_mono hmn x)) ?_
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hf_lim_pt x)
    have hμ_univ_lim : Tendsto (fun n => μ n univ) atTop (𝓝 (∫⁻ x, ENNReal.ofReal (h x) ∂ν)) := by
      have hμ_val (n : ℕ) : μ n univ = ∑ _i : Fin N, p n := by
        rw [hμ_apply n MeasurableSet.univ]
        refine Finset.sum_congr rfl fun i _ => by simp [p, conditioningProb, A]
      have hRHS_val : (∫⁻ x, ENNReal.ofReal (h x) ∂ν) = ∑ _i : Fin N, (1 : ℝ≥0∞) := by
        have h1 := congrArg (fun m : Measure R3 => m univ) hMarg
        rw [measure_finset_sum_apply_0c, withDensity_apply _ MeasurableSet.univ,
          Measure.restrict_univ] at h1
        rw [← h1]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Measure.map_apply (measurable_pi_apply i) MeasurableSet.univ, preimage_univ, measure_univ]
      simp_rw [hμ_val]
      rw [hRHS_val]
      exact tendsto_finsetSum _ fun _ _ => hpLim
    have hlin_eq : (∫⁻ x, ENNReal.ofReal (fLim x) ∂ν) = ∫⁻ x, ENNReal.ofReal (h x) ∂ν := by
      have h1 : (∫⁻ x, ENNReal.ofReal (fLim x) ∂ν) = ⨆ n : ℕ, ∫⁻ x, ENNReal.ofReal (f n x) ∂ν := by
        simp_rw [← hofReal_sup]
        exact lintegral_iSup (fun n => (hf_meas n).ennreal_ofReal)
          (fun m n hmn x => ENNReal.ofReal_le_ofReal (hf_mono hmn x))
      have h2 (n : ℕ) : (∫⁻ x, ENNReal.ofReal (f n x) ∂ν) = μ n univ := by
        have hw := congrArg (fun m : Measure R3 => m univ) (hf_wd n)
        simpa only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] using hw
      rw [h1]
      simp_rw [h2]
      exact tendsto_nhds_unique (tendsto_atTop_iSup fun m n hmn =>
        Measure.le_iff.mp (hμ_mono hmn) univ MeasurableSet.univ) hμ_univ_lim
    have hfLim_int : Integrable fLim ν :=
      hhInt.mono' hfLim_meas.aestronglyMeasurable
        (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (hfLim_nn x)]; exact hfLim_le x)
    have hdiff_zero : (∫ x, (h x - fLim x) ∂ν) = 0 := by
      rw [integral_sub hhInt hfLim_int]
      have h1 := ofReal_integral_eq_lintegral_ofReal hfLim_int (ae_of_all _ hfLim_nn)
      have h2 := ofReal_integral_eq_lintegral_ofReal hhInt (ae_of_all _ hhNN)
      rw [← h1, ← h2] at hlin_eq
      have heq := (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hfLim_nn)
        (integral_nonneg hhNN)).mp hlin_eq
      linarith
    have hae_eq : (fun x => h x - fLim x) =ᵐ[ν] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x => sub_nonneg.mpr (hfLim_le x))
        (hhInt.sub hfLim_int)).mp hdiff_zero
    filter_upwards [hae_eq] with x hx
    have hxeq : fLim x = h x := by change h x - fLim x = 0 at hx; linarith
    exact hxeq ▸ hf_lim_pt x
  -- Conditioned densities h_n and state properties for p n ≠ 0.
  let h_n : ℕ → R3 → ℝ := fun n => conditionedDensity (p n) (f n)
  have hCondProps (n : ℕ) (hp0 : p n ≠ 0) :
      0 < (p n).toReal ∧ RawState (P_n n) (h_n n) ∧
      P_n n (configBall N ((n : ℝ) + 1))ᶜ = 0 ∧
      (∀ x, h_n n x ∈ Icc 0 (((n : ℝ) + 1) / (p n).toReal)) ∧
      (∀ x, x ∉ Metric.closedBall (0 : R3) ((n : ℝ) + 1) → h_n n x = 0) ∧
      raw.mass (h_n n) = (N : ℝ) ∧ Integrable pairSum (P_n n) := by
    have hpTop : p n ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hpLe1 n)
    have hpReal : 0 < (p n).toReal := ENNReal.toReal_pos hp0 hpTop
    have hPn_eq : P_n n = (p n)⁻¹ • P.restrict (A n) := by
      change (if p n = 0 ∨ p n = ⊤ then 0 else (p n)⁻¹ • P.restrict (A n)) = _
      rw [ite_eq_right (not_or.mpr ⟨hp0, hpTop⟩)]
    have hhn_fun : h_n n = fun x => f n x / (p n).toReal := by
      dsimp only [h_n, conditionedDensity]
      exact ite_eq_right (not_or.mpr ⟨hp0, hpTop⟩)
    have hhn_eq (x : R3) : h_n n x = f n x / (p n).toReal := congrFun hhn_fun x
    have hProb_n : IsProbabilityMeasure (P_n n) := by
      constructor
      rw [hPn_eq, smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ,
        univ_inter]
      exact ENNReal.inv_mul_cancel hp0 hpTop
    have hhn_nn (x : R3) : 0 ≤ h_n n x := by
      rw [hhn_eq x]; exact div_nonneg (hf_nn n x) hpReal.le
    have hhn_cap (x : R3) : h_n n x ∈ Icc 0 (((n : ℝ) + 1) / (p n).toReal) := by
      refine ⟨hhn_nn x, ?_⟩
      rw [hhn_eq x]
      refine div_le_div_of_nonneg_right ?_ hpReal.le
      by_cases hx : x ∈ S n
      · exact (hf_le_h n x).trans hx.2
      · rw [hf_zero_out n x hx]; positivity
    have hhn_out (x : R3) (hx : x ∉ Metric.closedBall (0 : R3) ((n : ℝ) + 1)) : h_n n x = 0 := by
      rw [hhn_eq x, hf_zero_out n x (fun hmem => hx (Metric.ball_subset_closedBall hmem.1)), zero_div]
    have hhn_int : Integrable (h_n n) ν := by
      have hf_int : Integrable (f n) ν :=
        hhInt.mono' (hf_meas n).aestronglyMeasurable
          (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (hf_nn n x)]; exact hf_le_h n x)
      have heq : h_n n = fun x => f n x / (p n).toReal := funext hhn_eq
      rw [heq]
      exact hf_int.div_const _
    have hhn_43 : Integrable (fun x => h_n n x ^ (4 / 3 : ℝ)) ν := by
      have hf43 : Integrable (fun x => f n x ^ (4 / 3 : ℝ)) ν :=
        hh43.mono' ((hf_meas n).pow_const (4 / 3 : ℝ)).aestronglyMeasurable
          (ae_of_all _ fun x => by
            rw [Real.norm_of_nonneg (Real.rpow_nonneg (hf_nn n x) _)]
            exact Real.rpow_le_rpow (hf_nn n x) (hf_le_h n x) (by norm_num))
      have heq : (fun x => h_n n x ^ (4 / 3 : ℝ)) =
          fun x => ((p n).toReal ^ (4 / 3 : ℝ))⁻¹ * f n x ^ (4 / 3 : ℝ) := by
        funext x
        rw [hhn_eq x, Real.div_rpow (hf_nn n x) hpReal.le, div_eq_inv_mul]
      rw [heq]
      exact hf43.const_mul _
    have hPairNe_n : ∀ i j : Fin N, i ≠ j → ∀ᵐ X ∂P_n n, X i ≠ X j := by
      intro i j hij
      rw [hPn_eq]
      exact Measure.ae_smul_measure (ae_restrict_of_ae (hS.pair_ne_ae i j hij)) _
    have hPairInt_n : Integrable pairSum (P_n n) := by
      rw [hPn_eq]
      exact hS.coulomb_integrable.restrict.smul_measure (ENNReal.inv_ne_top.mpr hp0)
    have hMarg_n : RawMarginal (P_n n) (h_n n) := by
      unfold RawMarginal
      ext E hE
      rw [measure_finset_sum_apply_0c, withDensity_apply _ hE]
      have hLHS : (∑ i : Fin N, Measure.map (fun X : Config N => X i) (P_n n) E) =
          (p n)⁻¹ * μ n E := by
        rw [hμ_apply n hE, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hPn_eq, Measure.map_apply (measurable_pi_apply i) hE, smul_apply, smul_eq_mul,
          Measure.restrict_apply (measurable_pi_apply i hE)]
      have hRHS : (∫⁻ x in E, ENNReal.ofReal (h_n n x) ∂ν) = (p n)⁻¹ * μ n E := by
        have h1 : (fun x => ENNReal.ofReal (h_n n x)) =
            fun x => (p n)⁻¹ * ENNReal.ofReal (f n x) := by
          funext x
          rw [hhn_eq x, div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hpReal.le),
            ENNReal.ofReal_inv_of_pos hpReal, ENNReal.ofReal_toReal hpTop]
        rw [h1, lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hp0), ← withDensity_apply _ hE, hf_wd n]
      rw [hLHS, hRHS]
    have hRaw_n : RawState (P_n n) (h_n n) :=
      h0a.2.1 hProb_n hhn_nn hhn_int hhn_43 hPairNe_n hPairInt_n hMarg_n
    have hBall_null : P_n n (configBall N ((n : ℝ) + 1))ᶜ = 0 := by
      have hsub : A n ⊆ configBall N ((n : ℝ) + 1) :=
        fun X hX i => Metric.ball_subset_closedBall (hX i).1
      rw [hPn_eq, smul_apply, smul_eq_mul,
        Measure.restrict_apply' (hEvMeas n)]
      have hemp : (configBall N ((n : ℝ) + 1))ᶜ ∩ A n = ∅ := by
        ext X; simp only [mem_inter_iff, mem_compl_iff, mem_empty_iff_false, iff_false, not_and]
        intro hnot hmem; exact hnot (hsub hmem)
      rw [hemp, measure_empty, mul_zero]
    have hMass_n : raw.mass (h_n n) = (N : ℝ) := (h0a.1 hRaw_n).2.2.2.2.1.2
    exact ⟨hpReal, hRaw_n, hBall_null, hhn_cap, hhn_out, hMass_n, hPairInt_n⟩
  -- Eventually p n ≠ 0 and (p n).toReal → 1.
  have hp_ev_ne0 : ∀ᶠ n in atTop, p n ≠ 0 := by
    have hgt : ∀ᶠ n in atTop, (0 : ℝ≥0∞) < p n := hpLim.eventually (Ioi_mem_nhds zero_lt_one)
    exact hgt.mono fun _ h => h.ne'
  have hpReal_lim : Tendsto (fun n => (p n).toReal) atTop (𝓝 1) := by
    have h1 := (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp hpLim
    simpa only [Function.comp_def, ENNReal.toReal_one] using h1
  -- Limit 1: raw.power (h_n n) → raw.power h.
  have hPow_f : Tendsto (fun n => raw.power (f n)) atTop (𝓝 (raw.power h)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => h x ^ (4 / 3 : ℝ))
      (fun n => ((hf_meas n).pow_const (4 / 3 : ℝ)).aestronglyMeasurable) hh43
      (fun n => ae_of_all _ fun x => ?_) ?_
    · rw [Real.norm_of_nonneg (Real.rpow_nonneg (hf_nn n x) _)]
      exact Real.rpow_le_rpow (hf_nn n x) (hf_le_h n x) (by norm_num)
    · filter_upwards [hf_tendsto_ae] with x hx
      exact ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 4 / 3)).continuousAt.tendsto).comp hx
  have hPow_lim : Tendsto (fun n => raw.power (h_n n)) atTop (𝓝 (raw.power h)) := by
    have hscale : (fun n => raw.power (h_n n)) =ᶠ[atTop]
        fun n => ((p n).toReal ^ (4 / 3 : ℝ))⁻¹ * raw.power (f n) := by
      filter_upwards [hp_ev_ne0] with n hp0
      have hpTop : p n ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hpLe1 n)
      have hpReal : 0 < (p n).toReal := ENNReal.toReal_pos hp0 hpTop
      unfold Units.power
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp [h_n, conditionedDensity]
      rw [ite_eq_right (not_or.mpr ⟨hp0, hpTop⟩), Real.div_rpow (hf_nn n x) hpReal.le, div_eq_inv_mul]
    have hfac : Tendsto (fun n => ((p n).toReal ^ (4 / 3 : ℝ))⁻¹) atTop (𝓝 1) := by
      have h1 := ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 4 / 3)).continuousAt.tendsto).comp hpReal_lim
      rw [Real.one_rpow] at h1
      simpa only [Function.comp_def, inv_one] using h1.inv₀ one_ne_zero
    simpa only [one_mul] using (hfac.mul hPow_f).congr' hscale.symm
  -- Limit 2: raw.energy (h_n n) → raw.energy h via 0b's product-kernel identity.
  obtain ⟨_, _, hHartreeInt, hEnH_prod, _⟩ := h0b.2.2 hhNN hhInt hh43
  have hEn_f : Tendsto (fun n => raw.energy (f n)) atTop (𝓝 (raw.energy h)) := by
    have hfn_en (n : ℕ) : raw.energy (f n) = (1 / 2) * ∫ q, hartreeKernel (f n) (f n) q ∂(Measure.prod ν ν) := by
      have hf_int : Integrable (f n) ν :=
        hhInt.mono' (hf_meas n).aestronglyMeasurable
          (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (hf_nn n x)]; exact hf_le_h n x)
      have hf_43 : Integrable (fun x => f n x ^ (4 / 3 : ℝ)) ν :=
        hh43.mono' ((hf_meas n).pow_const (4 / 3 : ℝ)).aestronglyMeasurable
          (ae_of_all _ fun x => by
            rw [Real.norm_of_nonneg (Real.rpow_nonneg (hf_nn n x) _)]
            exact Real.rpow_le_rpow (hf_nn n x) (hf_le_h n x) (by norm_num))
      exact (h0b.2.2 (hf_nn n) hf_int hf_43).2.2.2.1
    simp_rw [hfn_en]
    rw [hEnH_prod]
    refine Tendsto.const_mul (1 / 2 : ℝ) ?_
    refine tendsto_integral_of_dominated_convergence (hartreeKernel h h)
      (fun n => (((hf_meas n).comp measurable_fst).mul ((hf_meas n).comp measurable_snd) |>.mul
        (measurable_fst.sub measurable_snd).norm.inv).aestronglyMeasurable)
      hHartreeInt (fun n => ae_of_all _ fun q => ?_) ?_
    · change ‖f n q.1 * f n q.2 * ‖q.1 - q.2‖⁻¹‖ ≤ h q.1 * h q.2 * ‖q.1 - q.2‖⁻¹
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hf_nn n q.1) (hf_nn n q.2))
        (inv_nonneg.mpr (norm_nonneg _)))]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (hf_le_h n q.1) (hf_le_h n q.2) (hf_nn n q.2) (hhNN q.1))
        (inv_nonneg.mpr (norm_nonneg _))
    · have hae1 : ∀ᵐ q : R3 × R3 ∂(Measure.prod ν ν), Tendsto (fun n => f n q.1) atTop (𝓝 (h q.1)) :=
        Measure.quasiMeasurePreserving_fst.ae hf_tendsto_ae
      have hae2 : ∀ᵐ q : R3 × R3 ∂(Measure.prod ν ν), Tendsto (fun n => f n q.2) atTop (𝓝 (h q.2)) :=
        Measure.quasiMeasurePreserving_snd.ae hf_tendsto_ae
      filter_upwards [hae1, hae2] with q hq1 hq2
      dsimp only [hartreeKernel]
      exact (hq1.mul hq2).mul_const (coulombKernel q.1 q.2)
  have hEn_lim : Tendsto (fun n => raw.energy (h_n n)) atTop (𝓝 (raw.energy h)) := by
    have hscale : (fun n => raw.energy (h_n n)) =ᶠ[atTop]
        fun n => ((p n).toReal ^ 2)⁻¹ * raw.energy (f n) := by
      filter_upwards [hp_ev_ne0] with n hp0
      have hpTop : p n ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hpLe1 n)
      have hhn_fun : h_n n = fun x => f n x / (p n).toReal := by
        dsimp only [h_n, conditionedDensity]
        exact ite_eq_right (not_or.mpr ⟨hp0, hpTop⟩)
      have hhn_eq (x : R3) : h_n n x = f n x / (p n).toReal := congrFun hhn_fun x
      obtain ⟨hhn_int, hhn_43, hhn_nn, _⟩ := h0a.1 (hCondProps n hp0).2.1
      have hhn_en := (h0b.2.2 hhn_nn hhn_int hhn_43).2.2.2.1
      have hfn_en_n : raw.energy (f n) = (1 / 2) * ∫ q, hartreeKernel (f n) (f n) q ∂(Measure.prod ν ν) := by
        have hf_int : Integrable (f n) ν :=
          hhInt.mono' (hf_meas n).aestronglyMeasurable
            (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (hf_nn n x)]; exact hf_le_h n x)
        have hf_43 : Integrable (fun x => f n x ^ (4 / 3 : ℝ)) ν :=
          hh43.mono' ((hf_meas n).pow_const (4 / 3 : ℝ)).aestronglyMeasurable
            (ae_of_all _ fun x => by
              rw [Real.norm_of_nonneg (Real.rpow_nonneg (hf_nn n x) _)]
              exact Real.rpow_le_rpow (hf_nn n x) (hf_le_h n x) (by norm_num))
        exact (h0b.2.2 (hf_nn n) hf_int hf_43).2.2.2.1
      rw [hhn_en, hfn_en_n, ← mul_assoc, mul_comm (((p n).toReal ^ 2)⁻¹) (1 / 2 : ℝ), mul_assoc]
      congr 1
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun q => ?_)
      dsimp only [hartreeKernel]
      rw [hhn_eq q.1, hhn_eq q.2]
      ring
    have hfac : Tendsto (fun n => ((p n).toReal ^ 2)⁻¹) atTop (𝓝 1) := by
      have h1 := hpReal_lim.pow 2
      rw [one_pow] at h1
      simpa only [inv_one] using h1.inv₀ one_ne_zero
    simpa only [one_mul] using (hfac.mul hEn_f).congr' hscale.symm
  -- Limit 3: pairEnergy (P_n n) → pairEnergy P.
  have hPair_nn (X : Config N) : 0 ≤ pairSum X :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => inv_nonneg.mpr (norm_nonneg _)
  have hPair_meas : Measurable (pairSum (N := N)) := by
    unfold pairSum coulombKernel
    exact Finset.measurable_sum _ fun i _ =>
      Finset.measurable_sum _ fun j _ =>
        ((measurable_pi_apply i).sub (measurable_pi_apply j)).norm.inv
  have hPair_num : Tendsto (fun n => ∫ X, (A n).indicator pairSum X ∂P) atTop (𝓝 (pairEnergy P)) := by
    refine tendsto_integral_of_dominated_convergence pairSum
      (fun n => (hPair_meas.indicator (hEvMeas n)).aestronglyMeasurable)
      hS.coulomb_integrable (fun n => ae_of_all _ fun X => ?_) (ae_of_all _ fun X => ?_)
    · rw [Real.norm_of_nonneg (indicator_nonneg (fun _ _ => hPair_nn _) X)]
      exact indicator_le_self' (fun _ _ => hPair_nn _) X
    · have hmem : X ∈ ⋃ n : ℕ, A n := by rw [hEvUnion]; trivial
      obtain ⟨n₀, hn₀⟩ := mem_iUnion.mp hmem
      refine tendsto_atTop_of_eventually_const (i₀ := n₀) fun n hn => ?_
      exact indicator_of_mem (hEvMono hn hn₀) _
  have hPair_lim : Tendsto (fun n => pairEnergy (P_n n)) atTop (𝓝 (pairEnergy P)) := by
    have hscale : (fun n => pairEnergy (P_n n)) =ᶠ[atTop]
        fun n => (p n).toReal⁻¹ * ∫ X, (A n).indicator pairSum X ∂P := by
      filter_upwards [hp_ev_ne0] with n hp0
      have hpTop : p n ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hpLe1 n)
      dsimp only [pairEnergy, P_n, conditionedLaw]
      change (∫ X, pairSum X ∂(if p n = 0 ∨ p n = ⊤ then 0 else (p n)⁻¹ • P.restrict (A n))) = _
      rw [ite_eq_right (not_or.mpr ⟨hp0, hpTop⟩), integral_smul_measure, ENNReal.toReal_inv,
        smul_eq_mul, integral_indicator (hEvMeas n)]
    have hfac : Tendsto (fun n => (p n).toReal⁻¹) atTop (𝓝 1) := by
      simpa only [inv_one] using hpReal_lim.inv₀ one_ne_zero
    simpa only [one_mul] using (hfac.mul hPair_num).congr' hscale.symm
  exact ⟨fun n => ⟨hSiteMeas n, hEvMeas n⟩, hEvMono, hEvUnion, hpMono, hpLe1, hpLim,
    f, fun n => ⟨hf_meas n, hf_nn n, hf_le_h n, hf_zero_out n⟩,
    hf_mono_step, hf_tendsto_ae, hCondProps, hEn_lim, hPow_lim, hPair_lim⟩

/-- Target hand-off `l0c`: Lemma 0c (`T2L0cStatement`). -/
theorem l0c : T2L0cStatement := l0c_of l0a l0b

end

end LiebOxford.Blueprint.T2.A
