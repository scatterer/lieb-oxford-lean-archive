import LO_T2_B_Helpers
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Convolution

/-!
# Weak and Line Gradients of Locally Lipschitz Functions (Lemma 3, Part 1)

Proves existence, uniqueness a.e., and equivalence of line and weak gradients for locally
Lipschitz functions on open subsets of `ℝ³`, a.e. equality of weak gradients on tie sets,
and weak/line gradients of finite maxima and minima.
-/

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology Gradient BigOperators Convolution
open LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)

namespace LiebOxford.Blueprint.T2.B

noncomputable section

local notation "ν" => Units.raw.space

/-! ### Coordinate vectors and measure-preserving coordinate splitting -/

lemma norm_coordVector (j : Fin 3) : ‖coordVector j‖ = 1 := by
  have hsq : ‖coordVector j‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    fin_cases j <;> simp [coordVector]
  nlinarith [norm_nonneg (coordVector j)]

lemma inner_coordVector (v : R3) (j : Fin 3) : inner ℝ v (coordVector j) = v.ofLp j := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  fin_cases j <;> simp [coordVector]

lemma continuous_coord (j : Fin 3) : Continuous (fun v : R3 => v.ofLp j) := by
  have heq : (fun v : R3 => v.ofLp j) = fun v : R3 => inner ℝ v (coordVector j) := by
    funext v; exact (inner_coordVector v j).symm
  rw [heq]
  exact continuous_id.inner continuous_const

private lemma tendsto_r3_of_coord {u : ℕ → R3} {L : R3}
    (h : ∀ j : Fin 3, Tendsto (fun k => (u k).ofLp j) atTop (𝓝 (L.ofLp j))) :
    Tendsto u atTop (𝓝 L) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun k => ‖u k - L‖ ^ 2) atTop (𝓝 0) := by
    have hsum : Tendsto (fun k => ∑ j : Fin 3, ((u k).ofLp j - L.ofLp j) ^ 2) atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ∑ _j : Fin 3, ((0 : ℝ) ^ 2) := by simp
      rw [h0]
      refine tendsto_finsetSum _ fun j _ => ?_
      have hj : Tendsto (fun k => (u k).ofLp j - L.ofLp j) atTop (𝓝 0) := by
        simpa only [sub_self] using (h j).sub (tendsto_const_nhds (x := L.ofLp j))
      exact hj.pow 2
    refine hsum.congr fun k => ?_
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Real.norm_eq_abs, sq_abs]
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at hsqrt
  refine hsqrt.congr fun k => ?_
  exact Real.sqrt_sq (norm_nonneg _)

private lemma ae_raw_restrict_iff {Ω : Set R3} {p : R3 → Prop} :
    (∀ᵐ y ∂(Measure.restrict ν Ω), p y) ↔ ∀ᵐ y ∂(volume.restrict Ω), p y := by
  rw [ae_iff, ae_iff, Units.space, Measure.restrict_smul, smul_apply, smul_eq_mul,
    mul_eq_zero, or_iff_right (ENNReal.ofReal_ne_zero_iff.mpr (pow_pos c_pos 3))]

lemma hasDerivAt_line_of_differentiableAt {f : R3 → ℝ} {y : R3}
    (hf : DifferentiableAt ℝ f y) (j : Fin 3) :
    HasDerivAt (fun t : ℝ => f (y + t • coordVector j)) ((∇ f y).ofLp j) 0 := by
  have hγ : HasDerivAt (fun t : ℝ => y + t • coordVector j) (coordVector j) 0 :=
    (((hasDerivAt_const (0 : ℝ) y).add
      ((hasDerivAt_id (0 : ℝ)).smul_const (coordVector j))).congr_of_eventuallyEq
      (.of_forall fun _ => rfl)).congr_deriv (by simp)
  have hfy : HasFDerivAt f (fderiv ℝ f y) (y + (0 : ℝ) • coordVector j) := by
    simpa only [zero_smul, add_zero] using hf.hasFDerivAt
  have hd := hfy.comp_hasDerivAt 0 hγ
  refine hd.congr_deriv ?_
  rw [← inner_gradient_left, inner_coordVector]

/-- Measure-preserving coordinate split separating coordinate `j : Fin 3` from the remaining two. -/
private def coordSplit (j : Fin 3) : ℝ × (Fin 2 → ℝ) ≃ᵐ R3 :=
  ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) j)).symm

private lemma measurePreserving_coordSplit (j : Fin 3) :
    MeasurePreserving (coordSplit j) (volume.prod volume) volume := by
  unfold coordSplit
  refine MeasurePreserving.symm _ ?_
  exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).trans
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) j)

private lemma coordSplit_apply (j : Fin 3) (s : ℝ) (u : Fin 2 → ℝ) (i : Fin 3) :
    (coordSplit j (s, u)).ofLp i = Fin.insertNth (α := fun _ : Fin 3 => ℝ) j s u i := by
  rfl

private lemma coordSplit_add_fst (j : Fin 3) (s t : ℝ) (u : Fin 2 → ℝ) :
    coordSplit j (s + t, u) = coordSplit j (s, u) + t • coordVector j := by
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, coordSplit_apply, coordVector]
  by_cases hij : i = j
  · subst hij
    simp [Fin.insertNth_apply_same]
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij
    simp [Fin.insertNth_apply_succAbove, hij]

private lemma norm_sub_coordSplit_sq (j : Fin 3) (s : ℝ) (u : Fin 2 → ℝ) (x : R3) :
    ‖coordSplit j (s, u) - x‖ ^ 2 =
      (s - x.ofLp j) ^ 2 + ∑ k : Fin 2, (u k - x.ofLp (j.succAbove k)) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, coordSplit_apply]
  rw [Fin.sum_univ_succAbove _ j]
  simp [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

/-! ### 1D Lipschitz differentiability and measurability of directional differentiability -/

private lemma ae_differentiableAt_of_lipschitzOn_Icc {f : ℝ → ℝ} {K : ℝ≥0} {a b : ℝ}
    (hf : LipschitzOnWith K f (Icc a b)) :
    ∀ᵐ t ∂(volume.restrict (Ioo a b)), DifferentiableAt ℝ f t := by
  by_cases hab : a < b
  · let clamp : ℝ → ℝ := fun t => max a (min t b)
    have hclamp_mem (t : ℝ) : clamp t ∈ Icc a b :=
      ⟨le_max_left _ _, max_le hab.le (min_le_right _ _)⟩
    have hclamp_mono : Monotone clamp :=
      fun _ _ hst => max_le_max le_rfl (min_le_min hst le_rfl)
    let φ : ℝ → ℝ := fun t => f (clamp t) + (K : ℝ) * clamp t
    have hφ_mono : Monotone φ := by
      intro s t hst
      have hle : clamp s ≤ clamp t := hclamp_mono hst
      have hlip := hf.dist_le_mul (clamp s) (hclamp_mem s) (clamp t) (hclamp_mem t)
      rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle)] at hlip
      have hsub : f (clamp s) - f (clamp t) ≤ (K : ℝ) * (clamp t - clamp s) := by
        linarith [le_abs_self (f (clamp s) - f (clamp t))]
      dsimp only [φ]
      linarith
    have hae := ae_restrict_of_ae hφ_mono.ae_differentiableAt (s := Ioo a b)
    filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with t ht hmem
    have hev : φ =ᶠ[𝓝 t] fun s => f s + (K : ℝ) * s := by
      filter_upwards [Ioo_mem_nhds hmem.1 hmem.2] with s hs
      dsimp only [φ, clamp]
      rw [min_eq_left hs.2.le, max_eq_right hs.1.le]
    have hsum : DifferentiableAt ℝ (fun s => f s + (K : ℝ) * s) t :=
      ht.congr_of_eventuallyEq hev.symm
    have hlin : DifferentiableAt ℝ (fun s : ℝ => (K : ℝ) * s) t :=
      (differentiableAt_id).const_mul (K : ℝ)
    exact (hsum.sub hlin).congr_of_eventuallyEq (Eventually.of_forall fun s => by simp only [Pi.sub_apply]; ring)
  · simp [Ioo_eq_empty hab]

private lemma measurable_indicator_of_continuousOn_isOpen {U : Set R3} (hU : IsOpen U)
    {f : R3 → ℝ} (hf : ContinuousOn f U) : Measurable (U.indicator f) := by
  classical
  refine measurable_of_isOpen fun V hV => ?_
  have hpre : U.indicator f ⁻¹' V = (U ∩ f ⁻¹' V) ∪ if (0 : ℝ) ∈ V then Uᶜ else ∅ := by
    ext x
    by_cases hx : x ∈ U <;> simp [hx]
  rw [hpre]
  have hopen : IsOpen (U ∩ f ⁻¹' V) := hf.isOpen_inter_preimage hU hV
  refine hopen.measurableSet.union ?_
  split_ifs
  · exact hU.measurableSet.compl
  · exact MeasurableSet.empty

private lemma continuousOn_of_localLipschitzOn {Ω : Set R3} {g : R3 → ℝ}
    (hg : LocalLipschitzOn g Ω) : ContinuousOn g Ω := by
  intro y hy
  obtain ⟨U, K, hU, hyU, _, hLip⟩ := hg y hy
  exact (hLip.continuousOn.continuousAt (hU.mem_nhds hyU)).continuousWithinAt

private lemma measurableSet_lineDiff_ball {g : R3 → ℝ} {x : R3} {r : ℝ} (hr : 0 < r)
    (hg : ContinuousOn g (Metric.ball x r)) (j : Fin 3) :
    MeasurableSet {y ∈ Metric.ball x (r / 2) |
      DifferentiableAt ℝ (fun t : ℝ => g (y + t • coordVector j)) 0} := by
  let B := Metric.ball x r
  let B' := Metric.ball x (r / 2)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 / r)
  have hN₀_lt : ((N₀ : ℝ) + 1)⁻¹ < r / 2 := by
    have hpos : (0 : ℝ) < (N₀ : ℝ) + 1 := by positivity
    rw [inv_lt_comm₀ hpos (half_pos hr)]
    have : (r / 2)⁻¹ = 2 / r := by field_simp [hr.ne']
    linarith
  let Q : R3 → ℝ → ℝ := fun y t => (g (y + t • coordVector j) - g y) / t
  have hmemB : ∀ {y : R3} {t : ℝ}, y ∈ B' → |t| < r / 2 → y + t • coordVector j ∈ B := by
    intro y t hy ht
    rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
    calc
      ‖y + t • coordVector j - x‖ = ‖(y - x) + t • coordVector j‖ := by abel_nf
      _ ≤ ‖y - x‖ + ‖t • coordVector j‖ := norm_add_le _ _
      _ = ‖y - x‖ + |t| := by rw [norm_smul, norm_coordVector, mul_one, Real.norm_eq_abs]
      _ < r / 2 + r / 2 := add_lt_add hy ht
      _ = r := add_halves r
  let S : Set R3 :=
    B' ∩ ⋂ m : ℕ, ⋃ n : ℕ, ⋃ (_ : N₀ ≤ n),
      ⋂ q₁ : ℚ, ⋂ (_ : q₁ ≠ 0), ⋂ (_ : |(q₁ : ℝ)| < ((n : ℝ) + 1)⁻¹),
      ⋂ q₂ : ℚ, ⋂ (_ : q₂ ≠ 0), ⋂ (_ : |(q₂ : ℝ)| < ((n : ℝ) + 1)⁻¹),
        {y : R3 | |Q y q₁ - Q y q₂| ≤ ((m : ℝ) + 1)⁻¹}
  have hS_eq : {y ∈ B' | DifferentiableAt ℝ (fun t : ℝ => g (y + t • coordVector j)) 0} = S := by
    ext y
    simp only [S, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_iUnion]
    constructor
    · rintro ⟨hy, hd⟩
      refine ⟨hy, fun m => ?_⟩
      have hslope : Tendsto (Q y) (𝓝[≠] (0 : ℝ)) (𝓝 (deriv (fun t : ℝ => g (y + t • coordVector j)) 0)) := by
        have h1 := hasDerivAt_iff_tendsto_slope_zero.mp hd.hasDerivAt
        refine h1.congr' (eventually_nhdsWithin_of_forall fun t _ => ?_)
        simp only [Q, smul_eq_mul, zero_add, zero_smul, add_zero, div_eq_inv_mul]
      rw [Metric.tendsto_nhds] at hslope
      have heps : (0 : ℝ) < (2 * ((m : ℝ) + 1))⁻¹ := by positivity
      have hev := hslope _ heps
      obtain ⟨δ, hδ, hδ_spec⟩ := Metric.mem_nhdsWithin_iff.mp hev
      obtain ⟨n, hn⟩ := exists_nat_gt (max (N₀ : ℝ) δ⁻¹)
      have hnN : N₀ ≤ n := by
        have : (N₀ : ℝ) < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hn
        exact_mod_cast this.le
      have hnδ : ((n : ℝ) + 1)⁻¹ < δ := by
        have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        rw [inv_lt_comm₀ hpos hδ]
        have : δ⁻¹ < (n : ℝ) := lt_of_le_of_lt (le_max_right _ _) hn
        linarith
      refine ⟨n, hnN, fun q₁ hq₁ hq₁n q₂ hq₂ hq₂n => ?_⟩
      have h1 : dist (Q y q₁) (deriv (fun t : ℝ => g (y + t • coordVector j)) 0) < (2 * ((m : ℝ) + 1))⁻¹ :=
        hδ_spec ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact hq₁n.trans hnδ,
          Set.mem_compl_singleton_iff.mpr (by exact_mod_cast hq₁)⟩
      have h2 : dist (Q y q₂) (deriv (fun t : ℝ => g (y + t • coordVector j)) 0) < (2 * ((m : ℝ) + 1))⁻¹ :=
        hδ_spec ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact hq₂n.trans hnδ,
          Set.mem_compl_singleton_iff.mpr (by exact_mod_cast hq₂)⟩
      rw [Real.dist_eq] at h1 h2
      have htri : |Q y q₁ - Q y q₂| ≤
          |Q y q₁ - deriv (fun t : ℝ => g (y + t • coordVector j)) 0| +
          |Q y q₂ - deriv (fun t : ℝ => g (y + t • coordVector j)) 0| := by
        have := abs_sub_le (Q y q₁) (deriv (fun t : ℝ => g (y + t • coordVector j)) 0) (Q y q₂)
        rwa [abs_sub_comm (deriv (fun t : ℝ => g (y + t • coordVector j)) 0) (Q y q₂)] at this
      have hsum : (2 * ((m : ℝ) + 1))⁻¹ + (2 * ((m : ℝ) + 1))⁻¹ = ((m : ℝ) + 1)⁻¹ := by
        field_simp; ring
      linarith
    · rintro ⟨hy, hC⟩
      refine ⟨hy, ?_⟩
      have hQcont : ContinuousOn (Q y) ({t : ℝ | t ≠ 0 ∧ |t| < r / 2}) := by
        intro t ht
        have h1 : ContinuousAt (fun s : ℝ => g (y + s • coordVector j)) t := by
          have hlin : ContinuousAt (fun s : ℝ => y + s • coordVector j) t :=
            continuousAt_const.add (continuousAt_id.smul continuousAt_const)
          exact ContinuousAt.comp (g := g) (f := fun s : ℝ => y + s • coordVector j)
            (hg.continuousAt (Metric.isOpen_ball.mem_nhds (hmemB hy ht.2))) hlin
        exact ((h1.sub continuousAt_const).div continuousAt_id ht.1).continuousWithinAt
      have hCauchy : Cauchy (Filter.map (Q y) (𝓝[≠] (0 : ℝ))) := by
        rw [cauchy_iff]
        refine ⟨inferInstance, fun U hU => ?_⟩
        obtain ⟨ε, hε, hεU⟩ := Metric.mem_uniformity_dist.mp hU
        obtain ⟨m, hm⟩ := exists_nat_gt (2 / ε)
        have hmε : ((m : ℝ) + 1)⁻¹ < ε := by
          have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
          rw [inv_lt_comm₀ hpos hε]
          have : ε⁻¹ < 2 / ε := by
            rw [inv_eq_one_div]
            exact div_lt_div_of_pos_right one_lt_two hε
          linarith
        obtain ⟨n, hnN, hnq⟩ := hC m
        have hn_lt : ((n : ℝ) + 1)⁻¹ < r / 2 := by
          refine lt_of_le_of_lt ?_ hN₀_lt
          exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hnN 1)
        have hmem_nhds : {t : ℝ | t ≠ 0 ∧ |t| < ((n : ℝ) + 1)⁻¹} ∈ 𝓝[≠] (0 : ℝ) := by
          have hopen : IsOpen {t : ℝ | |t| < ((n : ℝ) + 1)⁻¹} :=
            isOpen_lt continuous_abs continuous_const
          have hmem : (0 : ℝ) ∈ {t : ℝ | |t| < ((n : ℝ) + 1)⁻¹} := by simp; positivity
          filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hmem), self_mem_nhdsWithin] with t ht1 ht2
          exact ⟨ht2, ht1⟩
        refine ⟨Q y '' {t : ℝ | t ≠ 0 ∧ |t| < ((n : ℝ) + 1)⁻¹}, Filter.image_mem_map hmem_nhds, ?_⟩
        rintro ⟨a, b⟩ ⟨⟨t₁, ht₁, rfl⟩, ⟨t₂, ht₂, rfl⟩⟩
        refine hεU ?_
        rw [Real.dist_eq]
        have hle : |Q y t₁ - Q y t₂| ≤ ((m : ℝ) + 1)⁻¹ := by
          have hseq (t : ℝ) (ht : t ≠ 0 ∧ |t| < ((n : ℝ) + 1)⁻¹) :
              ∃ q : ℕ → ℚ, Tendsto (fun k => (q k : ℝ)) atTop (𝓝 t) ∧
                ∀ᶠ k in atTop, q k ≠ 0 ∧ |(q k : ℝ)| < ((n : ℝ) + 1)⁻¹ := by
            have hrat_k (k : ℕ) : ∃ q : ℚ, t < (q : ℝ) ∧ (q : ℝ) < t + ((k : ℝ) + 1)⁻¹ :=
              exists_rat_btwn (by linarith [inv_pos.mpr (show (0 : ℝ) < (k : ℝ) + 1 by positivity)])
            choose q hq1 hq2 using hrat_k
            have hq : Tendsto (fun k => (q k : ℝ)) atTop (𝓝 t) := by
              refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
                (fun k => (hq1 k).le) (fun k => (hq2 k).le)
              simpa only [add_zero, one_div] using
                (tendsto_const_nhds (x := t)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
            refine ⟨q, hq, ?_⟩
            have hne : ∀ᶠ k in atTop, (q k : ℝ) ≠ 0 :=
              hq.eventually (isOpen_ne.mem_nhds ht.1)
            have hlt : ∀ᶠ k in atTop, |(q k : ℝ)| < ((n : ℝ) + 1)⁻¹ :=
              hq.abs.eventually (Iio_mem_nhds ht.2)
            filter_upwards [hne, hlt] with k hk1 hk2
            exact ⟨by exact_mod_cast hk1, hk2⟩
          obtain ⟨q₁, hq₁_lim, hq₁_ev⟩ := hseq t₁ ht₁
          obtain ⟨q₂, hq₂_lim, hq₂_ev⟩ := hseq t₂ ht₂
          have hcont1 : ContinuousAt (Q y) t₁ :=
            hQcont.continuousAt ((isOpen_ne.inter (isOpen_lt continuous_abs continuous_const)).mem_nhds
              ⟨ht₁.1, ht₁.2.trans hn_lt⟩)
          have hcont2 : ContinuousAt (Q y) t₂ :=
            hQcont.continuousAt ((isOpen_ne.inter (isOpen_lt continuous_abs continuous_const)).mem_nhds
              ⟨ht₂.1, ht₂.2.trans hn_lt⟩)
          have hlim : Tendsto (fun k => |Q y (q₁ k) - Q y (q₂ k)|) atTop (𝓝 |Q y t₁ - Q y t₂|) :=
            ((hcont1.tendsto.comp hq₁_lim).sub (hcont2.tendsto.comp hq₂_lim)).abs
          refine le_of_tendsto hlim ?_
          filter_upwards [hq₁_ev, hq₂_ev] with k hk1 hk2
          exact hnq (q₁ k) hk1.1 hk1.2 (q₂ k) hk2.1 hk2.2
        exact lt_of_le_of_lt hle hmε
      obtain ⟨L, hL⟩ := CompleteSpace.complete hCauchy
      have hderiv : HasDerivAt (fun t : ℝ => g (y + t • coordVector j)) L 0 := by
        rw [hasDerivAt_iff_tendsto_slope_zero]
        refine (show Tendsto (Q y) (𝓝[≠] (0 : ℝ)) (𝓝 L) from hL).congr'
          (eventually_nhdsWithin_of_forall fun t _ => ?_)
        simp only [Q, smul_eq_mul, zero_add, zero_smul, add_zero, div_eq_inv_mul]
      exact hderiv.differentiableAt
  rw [hS_eq]
  have hS_rew : S =
      B' ∩ ⋂ m : ℕ, ⋃ n : ℕ, ⋃ (_ : N₀ ≤ n),
        ⋂ q₁ : ℚ, ⋂ (_ : q₁ ≠ 0), ⋂ (_ : |(q₁ : ℝ)| < ((n : ℝ) + 1)⁻¹),
        ⋂ q₂ : ℚ, ⋂ (_ : q₂ ≠ 0), ⋂ (_ : |(q₂ : ℝ)| < ((n : ℝ) + 1)⁻¹),
          (B' ∩ {y : R3 | |Q y q₁ - Q y q₂| ≤ ((m : ℝ) + 1)⁻¹}) := by
    ext y
    simp only [S, mem_inter_iff, mem_iInter, mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨hy, h⟩
      refine ⟨hy, fun m => ?_⟩
      obtain ⟨n, hn, hq⟩ := h m
      exact ⟨n, hn, fun q₁ h1 h2 q₂ h3 h4 => ⟨hy, hq q₁ h1 h2 q₂ h3 h4⟩⟩
    · rintro ⟨hy, h⟩
      refine ⟨hy, fun m => ?_⟩
      obtain ⟨n, hn, hq⟩ := h m
      exact ⟨n, hn, fun q₁ h1 h2 q₂ h3 h4 => (hq q₁ h1 h2 q₂ h3 h4).2⟩
  rw [hS_rew]
  refine Metric.isOpen_ball.measurableSet.inter (MeasurableSet.iInter fun m =>
    MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun hnN =>
    MeasurableSet.iInter fun q₁ => MeasurableSet.iInter fun hq₁ => MeasurableSet.iInter fun hq₁n =>
    MeasurableSet.iInter fun q₂ => MeasurableSet.iInter fun hq₂ => MeasurableSet.iInter fun hq₂n => ?_)
  have hn_lt : ((n : ℝ) + 1)⁻¹ < r / 2 :=
    lt_of_le_of_lt (inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hnN 1)) hN₀_lt
  have hcont_diff : ContinuousOn (fun y => |Q y q₁ - Q y q₂|) B' := by
    have hcontQ (q : ℚ) (hqn : |(q : ℝ)| < r / 2) : ContinuousOn (fun y => Q y q) B' := by
      have hshift : ContinuousOn (fun y : R3 => g (y + (q : ℝ) • coordVector j)) B' :=
        hg.comp (continuous_id.add continuous_const).continuousOn (fun y hy => hmemB hy hqn)
      exact (hshift.sub (hg.mono (Metric.ball_subset_ball (by linarith)))).div_const _
    exact ((hcontQ q₁ (hq₁n.trans hn_lt)).sub (hcontQ q₂ (hq₂n.trans hn_lt))).abs
  have hmeas_ind : Measurable (B'.indicator (fun y => |Q y q₁ - Q y q₂|)) :=
    measurable_indicator_of_continuousOn_isOpen Metric.isOpen_ball hcont_diff
  have heq : B' ∩ {y : R3 | |Q y q₁ - Q y q₂| ≤ ((m : ℝ) + 1)⁻¹} =
      B' ∩ {y : R3 | B'.indicator (fun y => |Q y q₁ - Q y q₂|) y ≤ ((m : ℝ) + 1)⁻¹} := by
    ext y
    by_cases hy : y ∈ B' <;> simp [hy]
  rw [heq]
  exact Metric.isOpen_ball.measurableSet.inter (measurableSet_le hmeas_ind measurable_const)

private lemma ae_lineDiff_of_lipschitzOn_ball {g : R3 → ℝ} {x : R3} {r : ℝ} {K : ℝ≥0}
    (hr : 0 < r) (hg : LipschitzOnWith K g (Metric.ball x r)) (j : Fin 3) :
    ∀ᵐ y ∂(volume.restrict (Metric.ball x (r / 2))),
      DifferentiableAt ℝ (fun t : ℝ => g (y + t • coordVector j)) 0 := by
  let B' := Metric.ball x (r / 2)
  let bad : Set R3 := {y ∈ B' | ¬ DifferentiableAt ℝ (fun t : ℝ => g (y + t • coordVector j)) 0}
  have hbad_meas : MeasurableSet bad := by
    have hgood := measurableSet_lineDiff_ball hr hg.continuousOn j
    have heq : bad = B' \ {y ∈ B' | DifferentiableAt ℝ (fun t : ℝ => g (y + t • coordVector j)) 0} := by
      ext y; simp [bad]
    rw [heq]
    exact Metric.isOpen_ball.measurableSet.diff hgood
  rw [ae_restrict_iff' Metric.isOpen_ball.measurableSet, ae_iff]
  have hsub : {y : R3 | ¬ (y ∈ B' → DifferentiableAt ℝ (fun t : ℝ => g (y + t • coordVector j)) 0)} = bad := by
    ext y; simp [bad]
  rw [hsub]
  have hmp := measurePreserving_coordSplit j
  rw [← hmp.measure_preimage hbad_meas.nullMeasurableSet,
    Measure.prod_apply_symm (hbad_meas.preimage (coordSplit j).measurable)]
  suffices hzero : ∀ u : Fin 2 → ℝ, volume {s : ℝ | coordSplit j (s, u) ∈ bad} = 0 by
    exact (lintegral_congr fun u => hzero u).trans lintegral_zero
  intro u
  let c_u : ℝ := ∑ k : Fin 2, (u k - x.ofLp (j.succAbove k)) ^ 2
  by_cases hcu : c_u < (r / 2) ^ 2
  · let ρ : ℝ := Real.sqrt ((r / 2) ^ 2 - c_u)
    have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr (sub_pos.mpr hcu)
    have hρ_sq : ρ ^ 2 = (r / 2) ^ 2 - c_u := Real.sq_sqrt (sub_pos.mpr hcu).le
    let a : ℝ := x.ofLp j - ρ
    let b : ℝ := x.ofLp j + ρ
    have hmem_Icc (s : ℝ) (hs : s ∈ Icc a b) : coordSplit j (s, u) ∈ Metric.ball x r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsq : ‖coordSplit j (s, u) - x‖ ^ 2 ≤ (r / 2) ^ 2 := by
        rw [norm_sub_coordSplit_sq]
        have habs : |s - x.ofLp j| ≤ ρ := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
        have hsq1 : (s - x.ofLp j) ^ 2 ≤ ρ ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) habs 2
        dsimp only [c_u] at hρ_sq ⊢
        linarith
      have hle : ‖coordSplit j (s, u) - x‖ ≤ r / 2 := by
        nlinarith [norm_nonneg (coordSplit j (s, u) - x), half_pos hr]
      linarith
    have hlip1d : LipschitzOnWith K (fun s : ℝ => g (coordSplit j (s, u))) (Icc a b) := by
      intro s₁ hs₁ s₂ hs₂
      have h := hg (hmem_Icc s₁ hs₁) (hmem_Icc s₂ hs₂)
      have hed : edist (coordSplit j (s₁, u)) (coordSplit j (s₂, u)) = edist s₁ s₂ := by
        rw [edist_dist, edist_dist, dist_eq_norm, Real.dist_eq]
        congr 1
        have hsub' : coordSplit j (s₁, u) - coordSplit j (s₂, u) = (s₁ - s₂) • coordVector j := by
          have := coordSplit_add_fst j s₂ (s₁ - s₂) u
          rw [add_sub_cancel] at this
          rw [this, add_sub_cancel_left]
        rw [hsub', norm_smul, norm_coordVector, mul_one, Real.norm_eq_abs]
      rwa [hed] at h
    have hae1d := ae_differentiableAt_of_lipschitzOn_Icc hlip1d
    rw [ae_restrict_iff' measurableSet_Ioo, ae_iff] at hae1d
    refine measure_mono_null ?_ hae1d
    intro s hs
    simp only [mem_ofPred_eq, Classical.not_imp]
    have hB' : coordSplit j (s, u) ∈ B' := hs.1
    have hs_Ioo : s ∈ Ioo a b := by
      rw [Metric.mem_ball, dist_eq_norm] at hB'
      have hsq : ‖coordSplit j (s, u) - x‖ ^ 2 < (r / 2) ^ 2 :=
        pow_lt_pow_left₀ hB' (norm_nonneg _) (by norm_num)
      rw [norm_sub_coordSplit_sq] at hsq
      have hsq1 : (s - x.ofLp j) ^ 2 < ρ ^ 2 := by dsimp only [c_u] at hρ_sq ⊢; linarith
      have habs : |s - x.ofLp j| < ρ := by
        rw [← sq_abs] at hsq1
        nlinarith [abs_nonneg (s - x.ofLp j), hρ_pos]
      rw [abs_lt] at habs
      exact ⟨by linarith [habs.1], by linarith [habs.2]⟩
    refine ⟨hs_Ioo, fun hd => hs.2 ?_⟩
    let σ : ℝ → ℝ := fun t => s + t
    have hσ : DifferentiableAt ℝ σ 0 := (differentiableAt_const s).add differentiableAt_id
    have hd0 : DifferentiableAt ℝ (fun r : ℝ => g (coordSplit j (r, u))) (σ 0) := by
      simpa only [σ, add_zero] using hd
    have hcomp := hd0.comp (0 : ℝ) hσ
    simpa only [Function.comp_def, σ, coordSplit_add_fst] using hcomp
  · have hemp : {s : ℝ | coordSplit j (s, u) ∈ bad} = ∅ := by
      ext s
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro hs
      have hB' : ‖coordSplit j (s, u) - x‖ < r / 2 := by
        simpa [B', Metric.mem_ball, dist_eq_norm] using hs.1
      have hsq : ‖coordSplit j (s, u) - x‖ ^ 2 < (r / 2) ^ 2 :=
        pow_lt_pow_left₀ hB' (norm_nonneg _) (by norm_num)
      rw [norm_sub_coordSplit_sq] at hsq
      dsimp only [c_u] at hcu
      nlinarith [sq_nonneg (s - x.ofLp j)]
    rw [hemp, measure_empty]

/-- Canonical line-derivative vector field of a function on `ℝ³`. -/
private def lineGrad (g : R3 → ℝ) (y : R3) : R3 :=
  WithLp.toLp 2 (fun j : Fin 3 => deriv (fun t : ℝ => g (y + t • coordVector j)) 0)

/-- Countable open-ball cover of an open set where a locally Lipschitz function is Lipschitz on
doubled balls. -/
private lemma exists_countable_lipschitz_balls {Ω : Set R3} (_hΩ : IsOpen Ω) {g : R3 → ℝ}
    (hg : LocalLipschitzOn g Ω) :
    ∃ (T : Set R3) (r : R3 → ℝ) (K : R3 → ℝ≥0),
      T.Countable ∧ T ⊆ Ω ∧
      (∀ x ∈ T, 0 < r x ∧ Metric.ball x (r x) ⊆ Ω ∧ LipschitzOnWith (K x) g (Metric.ball x (r x))) ∧
      Ω = ⋃ x ∈ T, Metric.ball x (r x / 2) := by
  classical
  have hloc (x : Ω) : ∃ (rx : ℝ) (Kx : ℝ≥0),
      0 < rx ∧ Metric.ball x.1 rx ⊆ Ω ∧ LipschitzOnWith Kx g (Metric.ball x.1 rx) := by
    obtain ⟨U, K, hU, hxU, hUΩ, hLip⟩ := hg x.1 x.2
    obtain ⟨rx, hrx, hball⟩ := Metric.isOpen_iff.mp hU x.1 hxU
    exact ⟨rx, K, hrx, hball.trans hUΩ, hLip.mono hball⟩
  choose r0 K0 hr0 hball0 hlip0 using hloc
  let r : R3 → ℝ := fun x => if hx : x ∈ Ω then r0 ⟨x, hx⟩ else 1
  let K : R3 → ℝ≥0 := fun x => if hx : x ∈ Ω then K0 ⟨x, hx⟩ else 0
  have hcov : (⋃ x : Ω, Metric.ball x.1 (r x.1 / 2)) = Ω := by
    ext y
    simp only [mem_iUnion]
    constructor
    · rintro ⟨⟨x, hx⟩, hy⟩
      have hrx : r x = r0 ⟨x, hx⟩ := by dsimp only [r]; exact dite_eq_left hx
      rw [hrx] at hy
      exact hball0 ⟨x, hx⟩ (Metric.ball_subset_ball (by linarith [hr0 ⟨x, hx⟩]) hy)
    · intro hy
      refine ⟨⟨y, hy⟩, ?_⟩
      have hry : r y = r0 ⟨y, hy⟩ := by dsimp only [r]; exact dite_eq_left hy
      rw [hry]
      exact Metric.mem_ball_self (half_pos (hr0 ⟨y, hy⟩))
  obtain ⟨S, hSc, hScov⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun x : Ω => Metric.ball x.1 (r x.1 / 2)) (fun _ => Metric.isOpen_ball)
  let T : Set R3 := Subtype.val '' S
  refine ⟨T, r, K, hSc.image _, ?_, ?_, ?_⟩
  · rintro _ ⟨⟨x, hx⟩, _, rfl⟩
    exact hx
  · rintro _ ⟨⟨x, hx⟩, _, rfl⟩
    dsimp only [r, K]
    rw [dite_eq_left hx, dite_eq_left hx]
    exact ⟨hr0 ⟨x, hx⟩, hball0 ⟨x, hx⟩, hlip0 ⟨x, hx⟩⟩
  · rw [← hcov, ← hScov]
    ext y
    simp [T]

/-- Existence of an a.e. strongly measurable line gradient for any locally Lipschitz function on
an open set. -/
private lemma exists_lineGrad_of_localLipschitzOn {Ω : Set R3} (hΩ : IsOpen Ω) {g : R3 → ℝ}
    (hg : LocalLipschitzOn g Ω) :
    AEStronglyMeasurable (lineGrad g) (Measure.restrict ν Ω) ∧ LineGradientOn g (lineGrad g) Ω := by
  obtain ⟨T, r, K, hTc, _, hTprop, hTcov⟩ := exists_countable_lipschitz_balls hΩ hg
  have hball_ae (x : R3) (hx : x ∈ T) :
      ∀ᵐ y ∂(volume.restrict (Metric.ball x (r x / 2))),
        ∀ j : Fin 3, DifferentiableAt ℝ (fun t : ℝ => g (y + t • coordVector j)) 0 := by
    rw [ae_all_iff]
    intro j
    exact ae_lineDiff_of_lipschitzOn_ball (hTprop x hx).1 (hTprop x hx).2.2 j
  have hline_vol : ∀ᵐ y ∂(volume.restrict Ω),
      ∀ j : Fin 3, DifferentiableAt ℝ (fun t : ℝ => g (y + t • coordVector j)) 0 := by
    rw [ae_restrict_iff' hΩ.measurableSet, hTcov]
    have hall : ∀ᵐ y ∂volume, ∀ x ∈ T, y ∈ Metric.ball x (r x / 2) →
        ∀ j : Fin 3, DifferentiableAt ℝ (fun t : ℝ => g (y + t • coordVector j)) 0 := by
      rw [ae_ball_iff hTc]
      intro x hx
      have := hball_ae x hx
      rwa [ae_restrict_iff' Metric.isOpen_ball.measurableSet] at this
    filter_upwards [hall] with y hy hyU
    rw [mem_iUnion₂] at hyU
    obtain ⟨x, hx, hyx⟩ := hyU
    exact hy x hx hyx
  have hline_nu : LineGradientOn g (lineGrad g) Ω := by
    unfold LineGradientOn
    rw [ae_raw_restrict_iff]
    filter_upwards [hline_vol] with y hy j
    simpa only [lineGrad] using (hy j).hasDerivAt
  have haesm_ball (x : R3) (hx : x ∈ T) :
      AEStronglyMeasurable (lineGrad g) (volume.restrict (Metric.ball x (r x / 2))) := by
    let B' := Metric.ball x (r x / 2)
    have hrx : 0 < r x := (hTprop x hx).1
    have hcont : ContinuousOn g (Metric.ball x (r x)) := (hTprop x hx).2.2.continuousOn
    let hseq : ℕ → ℝ := fun k => (r x / 2) / ((k : ℝ) + 2)
    have hh_pos (k : ℕ) : 0 < hseq k := by dsimp [hseq]; positivity
    have hh_lt (k : ℕ) : hseq k < r x / 2 := by
      dsimp [hseq]
      exact div_lt_self (half_pos hrx) (by linarith)
    have hh_lim : Tendsto hseq atTop (𝓝 0) := by
      dsimp [hseq]
      have h1 : Tendsto (fun k : ℕ => ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [div_eq_mul_inv] using h1.const_mul (r x / 2)
    let approx (k : ℕ) (y : R3) : R3 :=
      WithLp.toLp 2 (fun j : Fin 3 =>
        B'.indicator (fun z => (g (z + hseq k • coordVector j) - g z) / hseq k) y)
    have happrox_meas (k : ℕ) : Measurable (approx k) := by
      refine (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurable.comp ?_
      refine Measurable.of_eval fun j => ?_
      refine measurable_indicator_of_continuousOn_isOpen Metric.isOpen_ball ?_
      have hshift : ContinuousOn (fun z : R3 => g (z + hseq k • coordVector j)) B' := by
        refine hcont.comp (continuous_id.add continuous_const).continuousOn fun z hz => ?_
        rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
        calc
          ‖z + hseq k • coordVector j - x‖ = ‖(z - x) + hseq k • coordVector j‖ := by abel_nf
          _ ≤ ‖z - x‖ + ‖hseq k • coordVector j‖ := norm_add_le _ _
          _ = ‖z - x‖ + hseq k := by
            rw [norm_smul, norm_coordVector, mul_one, Real.norm_of_nonneg (hh_pos k).le]
          _ < r x / 2 + r x / 2 := add_lt_add hz (hh_lt k)
          _ = r x := add_halves (r x)
      exact (hshift.sub (hcont.mono (Metric.ball_subset_ball (by linarith)))).div_const _
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun k => (happrox_meas k).aestronglyMeasurable) ?_
    filter_upwards [hball_ae x hx, ae_restrict_mem Metric.isOpen_ball.measurableSet] with y hy hyB'
    refine tendsto_r3_of_coord fun j => ?_
    have hslope := hasDerivAt_iff_tendsto_slope_zero.mp (hy j).hasDerivAt
    have hlim_j : Tendsto (fun k => (g (y + hseq k • coordVector j) - g y) / hseq k) atTop
        (𝓝 (deriv (fun t : ℝ => g (y + t • coordVector j)) 0)) := by
      have hnhds : Tendsto hseq atTop (𝓝[≠] (0 : ℝ)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hh_lim
          (Eventually.of_forall fun k => (hh_pos k).ne')
      refine (hslope.comp hnhds).congr fun k => ?_
      simp [smul_eq_mul, div_eq_inv_mul]
    refine hlim_j.congr fun k => ?_
    change (g (y + hseq k • coordVector j) - g y) / hseq k =
      B'.indicator (fun z => (g (z + hseq k • coordVector j) - g z) / hseq k) y
    exact (indicator_of_mem hyB' (fun z => (g (z + hseq k • coordVector j) - g z) / hseq k)).symm
  have haesm_vol : AEStronglyMeasurable (lineGrad g) (volume.restrict Ω) := by
    by_cases hTne : T.Nonempty
    · obtain ⟨u, hu_range⟩ := hTc.exists_eq_range hTne
      have hu_mem (n : ℕ) : u n ∈ T := by rw [hu_range]; exact mem_range_self n
      let B : ℕ → Set R3 := fun n => Metric.ball (u n) (r (u n) / 2)
      let E : ℕ → Set R3 := fun n => B n \ ⋃ m < n, B m
      have hB_meas (n : ℕ) : MeasurableSet (B n) := Metric.isOpen_ball.measurableSet
      have hE_meas (n : ℕ) : MeasurableSet (E n) :=
        (hB_meas n).diff (MeasurableSet.biUnion (to_countable _) fun m _ => hB_meas m)
      have hΩ_E : Ω = ⋃ n : ℕ, E n := by
        rw [hTcov, hu_range]
        ext y
        simp only [mem_iUnion, mem_range]
        constructor
        · rintro ⟨_, ⟨n, rfl⟩, hy⟩
          classical
          let m := Nat.find (⟨n, hy⟩ : ∃ k, y ∈ B k)
          refine ⟨m, Nat.find_spec (⟨n, hy⟩ : ∃ k, y ∈ B k), ?_⟩
          simp only [mem_iUnion, not_exists]
          exact fun k hk => Nat.find_min (⟨n, hy⟩ : ∃ k, y ∈ B k) hk
        · rintro ⟨n, hyn, _⟩
          exact ⟨u n, ⟨n, rfl⟩, hyn⟩
      have hE_disj : Pairwise fun n m => Disjoint (E n) (E m) := by
        intro n m hnm
        rw [Set.disjoint_left]
        intro y hyn hym
        rcases lt_or_gt_of_ne hnm with hlt | hgt
        · exact hym.2 (mem_iUnion₂.mpr ⟨n, hlt, hyn.1⟩)
        · exact hyn.2 (mem_iUnion₂.mpr ⟨m, hgt, hym.1⟩)
      let φ : ℕ → R3 → R3 := fun n => (haesm_ball (u n) (hu_mem n)).mk (lineGrad g)
      have hφ_sm (n : ℕ) : StronglyMeasurable (φ n) :=
        (haesm_ball (u n) (hu_mem n)).stronglyMeasurable_mk
      have hφ_ae (n : ℕ) : ∀ᵐ y ∂volume, y ∈ B n → lineGrad g y = φ n y := by
        have h := (haesm_ball (u n) (hu_mem n)).ae_eq_mk
        rwa [Filter.EventuallyEq, ae_restrict_iff' (hB_meas n)] at h
      let S : ℕ → R3 → R3 := fun N y => ∑ n ∈ Finset.range N, (E n).indicator (φ n) y
      have hS_sm (N : ℕ) : StronglyMeasurable (S N) := by
        have h := Finset.stronglyMeasurable_sum (Finset.range N) fun n _ =>
          (hφ_sm n).indicator (hE_meas n)
        have heq : (∑ n ∈ Finset.range N, (E n).indicator (φ n)) = S N := by
          ext y j
          simp [S, Finset.sum_apply]
        rwa [heq] at h
      refine aestronglyMeasurable_of_tendsto_ae atTop (fun N => (hS_sm N).aestronglyMeasurable) ?_
      rw [hΩ_E, ae_restrict_iff' (MeasurableSet.iUnion hE_meas)]
      have hall : ∀ᵐ y ∂volume, ∀ n : ℕ, y ∈ B n → lineGrad g y = φ n y := ae_all_iff.mpr hφ_ae
      filter_upwards [hall] with y hy hyU
      obtain ⟨n₀, hyn₀⟩ := mem_iUnion.mp hyU
      have hconst : ∀ N, n₀ < N → S N y = lineGrad g y := by
        intro N hN
        dsimp only [S]
        rw [Finset.sum_eq_single n₀]
        · rw [indicator_of_mem hyn₀, hy n₀ hyn₀.1]
        · intro k _ hkn
          have hnot : y ∉ E k := fun hyk => Set.disjoint_left.mp (hE_disj hkn) hyk hyn₀
          exact indicator_of_notMem hnot _
        · intro hnot
          exact absurd (Finset.mem_range.mpr hN) hnot
      exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨n₀ + 1, fun N hN => (hconst N hN).symm⟩)
    · have hT_empty : T = ∅ := Set.not_nonempty_iff_eq_empty.mp hTne
      have hΩ_empty : Ω = ∅ := by rw [hTcov, hT_empty]; simp
      rw [hΩ_empty, Measure.restrict_empty]
      exact aestronglyMeasurable_zero_measure _
  have haesm_nu : AEStronglyMeasurable (lineGrad g) (Measure.restrict ν Ω) := by
    rw [Units.space, Measure.restrict_smul]
    exact haesm_vol.smul_measure _
  exact ⟨haesm_nu, hline_nu⟩

/-! ### Line gradient implies weak gradient (3D difference-quotient shift) -/

/-- For a locally Lipschitz function on an open set `Ω`, any a.e. strongly measurable line
gradient is a weak gradient on `Ω`. -/
theorem weakGradientOn_of_lineGradientOn {Ω : Set R3} (hΩ : IsOpen Ω) {g : R3 → ℝ} {G : R3 → R3}
    (hg : LocalLipschitzOn g Ω) (hGm : AEStronglyMeasurable G (Measure.restrict ν Ω))
    (hG : LineGradientOn g G Ω) : WeakGradientOn g G Ω := by
  refine ⟨hGm, fun f hf hcs htsupp j => ?_⟩
  let e := coordVector j
  have he_norm : ‖e‖ = 1 := norm_coordVector j
  have hg_cont : ContinuousOn g Ω := continuousOn_of_localLipschitzOn hg
  -- Finite open-ball cover of `tsupport f` with Lipschitz control on doubled balls.
  have hcover_pt (y : R3) (hy : y ∈ tsupport f) :
      ∃ (ry : ℝ) (Ky : ℝ≥0), 0 < ry ∧ Metric.ball y (2 * ry) ⊆ Ω ∧
        LipschitzOnWith Ky g (Metric.ball y (2 * ry)) := by
    obtain ⟨U, K, hU, hyU, hUΩ, hLip⟩ := hg y (htsupp hy)
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU y hyU
    refine ⟨δ / 2, K, half_pos hδ, ?_, hLip.mono ?_⟩
    · rw [mul_div_cancel₀ _ two_ne_zero]; exact hball.trans hUΩ
    · rw [mul_div_cancel₀ _ two_ne_zero]; exact hball
  choose r0 K0 hr0 hball0 hlip0 using fun y : tsupport f => hcover_pt y.1 y.2
  have hcov_f : tsupport f ⊆ ⋃ y : tsupport f, Metric.ball y.1 (r0 y) :=
    fun y hy => mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (hr0 ⟨y, hy⟩)⟩
  obtain ⟨F, hFcov⟩ := hcs.elim_finite_subcover (fun y : tsupport f => Metric.ball y.1 (r0 y))
    (fun _ => Metric.isOpen_ball) hcov_f
  by_cases hFempty : F.Nonempty
  · let r_min : ℝ := F.inf' hFempty r0
    have hr_min_pos : 0 < r_min := (Finset.lt_inf'_iff hFempty).mpr fun y _ => hr0 y
    let K_max : ℝ := F.sup' hFempty (fun y => (K0 y : ℝ))
    have hK_max_nn : 0 ≤ K_max := by
      obtain ⟨y₀, hy₀⟩ := hFempty
      exact le_trans (NNReal.coe_nonneg (K0 y₀)) (Finset.le_sup' (fun y => (K0 y : ℝ)) hy₀)
    let K_thick : Set R3 := ⋃ y ∈ F, Metric.closedBall y.1 ((3 / 2 : ℝ) * r0 y)
    have hK_thick_compact : IsCompact K_thick :=
      F.isCompact_biUnion fun y _ => isCompact_closedBall _ _
    have hK_thick_sub : K_thick ⊆ Ω := by
      intro z hz
      simp only [K_thick, mem_iUnion] at hz
      obtain ⟨y, _, hyz⟩ := hz
      refine hball0 y ?_
      rw [Metric.mem_closedBall] at hyz
      rw [Metric.mem_ball]
      linarith [hr0 y]
    have htsupp_sub_K : tsupport f ⊆ K_thick := by
      intro z hz
      have hzu := hFcov hz
      simp only [mem_iUnion] at hzu
      obtain ⟨y, hyF, hyz⟩ := hzu
      simp only [K_thick, mem_iUnion]
      refine ⟨y, hyF, ?_⟩
      rw [Metric.mem_ball] at hyz
      rw [Metric.mem_closedBall]
      linarith [hr0 y]
    -- Uniform bounds on `g` (on `K_thick`), `f`, and `∇ f`.
    obtain ⟨M_g, hMg_bound⟩ := hK_thick_compact.exists_bound_of_continuousOn
      (hg_cont.mono hK_thick_sub)
    have hMg_nn : 0 ≤ M_g := by
      obtain ⟨y₀, hy₀⟩ := hFempty
      have hy0_mem : y₀.1 ∈ K_thick := by
        simp only [K_thick, mem_iUnion]
        exact ⟨y₀, hy₀, Metric.mem_closedBall_self (by linarith [hr0 y₀])⟩
      exact (norm_nonneg _).trans (hMg_bound y₀.1 hy0_mem)
    obtain ⟨M_f, hMf_bound⟩ := hf.continuous.bounded_above_of_compact_support hcs
    have hMf_nn : 0 ≤ M_f := (norm_nonneg _).trans (hMf_bound 0)
    have hgradf_cont : Continuous (∇ f) := OneSided.S.gradient_continuous hf
    have hgradf_supp : HasCompactSupport (∇ f) := OneSided.S.gradient_compact hcs
    obtain ⟨M_df, hMdf_bound⟩ := hgradf_cont.bounded_above_of_compact_support hgradf_supp
    have hMdf_nn : 0 ≤ M_df := (norm_nonneg _).trans (hMdf_bound 0)
    -- Uniform directional Lipschitz bound on `tsupport f` for `|t| < r_min`.
    have hlip_tsupp : ∀ z ∈ tsupport f, ∀ t : ℝ, |t| < r_min →
        |g (z + t • e) - g z| ≤ K_max * |t| := by
      intro z hz t ht
      have hzu := hFcov hz
      simp only [mem_iUnion] at hzu
      obtain ⟨y, hyF, hyz⟩ := hzu
      have hr_le : r_min ≤ r0 y := Finset.inf'_le r0 hyF
      have hK_le : (K0 y : ℝ) ≤ K_max := Finset.le_sup' (fun y => (K0 y : ℝ)) hyF
      have hz1 : z ∈ Metric.ball y.1 (2 * r0 y) :=
        Metric.ball_subset_ball (by linarith [hr0 y]) hyz
      have hz2 : z + t • e ∈ Metric.ball y.1 (2 * r0 y) := by
        rw [Metric.mem_ball, dist_eq_norm] at hyz ⊢
        calc
          ‖z + t • e - y.1‖ = ‖(z - y.1) + t • e‖ := by abel_nf
          _ ≤ ‖z - y.1‖ + ‖t • e‖ := norm_add_le _ _
          _ = ‖z - y.1‖ + |t| := by rw [norm_smul, he_norm, mul_one, Real.norm_eq_abs]
          _ < r0 y + r0 y := add_lt_add hyz (lt_of_lt_of_le ht hr_le)
          _ = 2 * r0 y := by ring
      have hlip := (hlip0 y).dist_le_mul (z + t • e) hz2 z hz1
      rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul, he_norm, mul_one,
        Real.norm_eq_abs] at hlip
      exact hlip.trans (mul_le_mul_of_nonneg_right hK_le (abs_nonneg t))
    -- Sequence of step sizes `h_n = r_min / (2 * (n + 2))`.
    let hstep : ℕ → ℝ := fun n => r_min / (2 * ((n : ℝ) + 2))
    have hh_pos (n : ℕ) : 0 < hstep n := by dsimp [hstep]; positivity
    have hh_lt_half (n : ℕ) : hstep n < r_min / 2 := by
      dsimp [hstep]
      rw [← div_div]
      exact div_lt_self (half_pos hr_min_pos) (by linarith)
    have hh_lim : Tendsto hstep atTop (𝓝 0) := by
      dsimp [hstep]
      have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h1.const_mul (r_min / 2)
    have hg_ind_meas : Measurable (Ω.indicator g) :=
      measurable_indicator_of_continuousOn_isOpen hΩ hg_cont
    have hg_K_meas : Measurable (K_thick.indicator g) := by
      have heq : K_thick.indicator g = K_thick.indicator (Ω.indicator g) := by
        ext z
        by_cases hz : z ∈ K_thick
        · simp [hz, hK_thick_sub hz]
        · simp [hz]
      rw [heq]
      exact hg_ind_meas.indicator hK_thick_compact.isClosed.measurableSet
    -- Integrability of `g * (∇ f)_j` on `Ω`.
    have hRhsLim_int : Integrable (fun y => g y * (∇ f y).ofLp j) (Measure.restrict ν Ω) := by
      have hdom : Integrable (K_thick.indicator (fun _ : R3 => M_g * M_df)) (Measure.restrict ν Ω) :=
        ((integrable_indicator_iff hK_thick_compact.isClosed.measurableSet).mpr
          (integrableOn_const (by
            rw [Units.space, smul_apply, smul_eq_mul]
            exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK_thick_compact.measure_lt_top).ne))).integrableOn
      have hmeas : AEStronglyMeasurable (fun y => g y * (∇ f y).ofLp j) (Measure.restrict ν Ω) := by
        have hgm : AEStronglyMeasurable g (Measure.restrict ν Ω) :=
          hg_ind_meas.aestronglyMeasurable.restrict.congr
            (ae_restrict_of_forall_mem hΩ.measurableSet fun y hy => indicator_of_mem hy g)
        exact hgm.mul ((continuous_coord j).comp hgradf_cont).aestronglyMeasurable
      refine hdom.mono' hmeas ?_
      filter_upwards [ae_restrict_mem hΩ.measurableSet] with y _
      by_cases hy : y ∈ K_thick
      · rw [indicator_of_mem hy, Real.norm_eq_abs, abs_mul]
        have h1 : |g y| ≤ M_g := by simpa [Real.norm_eq_abs] using hMg_bound y hy
        have h2 : |(∇ f y).ofLp j| ≤ M_df := by
          have hle : |(∇ f y).ofLp j| ≤ ‖∇ f y‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (∇ f y) j
          exact hle.trans (hMdf_bound y)
        exact mul_le_mul h1 h2 (abs_nonneg _) hMg_nn
      · have h0 : ∇ f y = 0 := by
          have : y ∉ tsupport f := fun h => hy (htsupp_sub_K h)
          have hfev : f =ᶠ[𝓝 y] fun _ => (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.mp this
          rw [hfev.gradient_eq, gradient_fun_const]
        simp [hy, h0]
    -- Integrability of `G_j * f` on `Ω`.
    have hLhsLim_int : Integrable (fun y => (G y).ofLp j * f y) (Measure.restrict ν Ω) := by
      have hdom : Integrable ((tsupport f).indicator (fun _ : R3 => K_max * M_f)) (Measure.restrict ν Ω) :=
        ((integrable_indicator_iff (isClosed_tsupport f).measurableSet).mpr
          (integrableOn_const (by
            rw [Units.space, smul_apply, smul_eq_mul]
            exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hcs.measure_lt_top).ne))).integrableOn
      have hmeas : AEStronglyMeasurable (fun y => (G y).ofLp j * f y) (Measure.restrict ν Ω) :=
        (((continuous_coord j).comp_aestronglyMeasurable hGm).mul
          hf.continuous.aestronglyMeasurable)
      refine hdom.mono' hmeas ?_
      filter_upwards [hG, ae_restrict_mem hΩ.measurableSet] with y hyG _
      by_cases hy : y ∈ tsupport f
      · rw [indicator_of_mem hy, Real.norm_eq_abs, abs_mul]
        have h1 : |(G y).ofLp j| ≤ K_max := by
          have hslope := hasDerivAt_iff_tendsto_slope_zero.mp (hyG j)
          have hlim : Tendsto (fun n => |(g (y + hstep n • e) - g y) / hstep n|) atTop
              (𝓝 |(G y).ofLp j|) := by
            have hnhds : Tendsto hstep atTop (𝓝[≠] (0 : ℝ)) :=
              tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hh_lim
                (Eventually.of_forall fun n => (hh_pos n).ne')
            refine (hslope.comp hnhds).abs.congr fun n => ?_
            simp [e, smul_eq_mul, div_eq_inv_mul]
          refine le_of_tendsto hlim (Eventually.of_forall fun n => ?_)
          rw [abs_div, abs_of_pos (hh_pos n)]
          have hlt : |hstep n| < r_min := by
            rw [abs_of_pos (hh_pos n)]
            linarith [hh_lt_half n, hr_min_pos]
          have hbd := hlip_tsupp y hy (hstep n) hlt
          rw [abs_of_pos (hh_pos n)] at hbd
          exact (div_le_iff₀ (hh_pos n)).mpr hbd
        have h2 : |f y| ≤ M_f := by simpa [Real.norm_eq_abs] using hMf_bound y
        exact mul_le_mul h1 h2 (abs_nonneg _) hK_max_nn
      · have h0 : f y = 0 := image_eq_zero_of_notMem_tsupport hy
        simp [hy, h0]
    -- Finite-step shift identity for each `n`.
    have hshift_eq (n : ℕ) :
        (∫ y in Ω, ((g (y + hstep n • e) - g y) / hstep n) * f y ∂ν) =
          -(∫ y in Ω, g y * ((f y - f (y - hstep n • e)) / hstep n) ∂ν) := by
      have hmemK_of_f (y : R3) (hy : f y ≠ 0) : y ∈ K_thick :=
        htsupp_sub_K (subset_tsupport f hy)
      have hmemK_of_fshift (y : R3) (hy : f (y - hstep n • e) ≠ 0) : y ∈ K_thick := by
        have hts : y - hstep n • e ∈ tsupport f := subset_tsupport f hy
        have hzu := hFcov hts
        simp only [mem_iUnion] at hzu
        obtain ⟨y₀, hy₀F, hyz⟩ := hzu
        simp only [K_thick, mem_iUnion]
        refine ⟨y₀, hy₀F, ?_⟩
        rw [Metric.mem_ball, dist_eq_norm] at hyz
        rw [Metric.mem_closedBall, dist_eq_norm]
        have hr_le : r_min ≤ r0 y₀ := Finset.inf'_le r0 hy₀F
        calc
          ‖y - y₀.1‖ = ‖(y - hstep n • e - y₀.1) + hstep n • e‖ := by abel_nf
          _ ≤ ‖y - hstep n • e - y₀.1‖ + ‖hstep n • e‖ := norm_add_le _ _
          _ = ‖y - hstep n • e - y₀.1‖ + hstep n := by
            rw [norm_smul, he_norm, mul_one, Real.norm_of_nonneg (hh_pos n).le]
          _ ≤ (3 / 2 : ℝ) * r0 y₀ := by linarith [hh_lt_half n]
      have hmemK_of_fadd (y : R3) (hy : f y ≠ 0) : y + hstep n • e ∈ K_thick :=
        hmemK_of_fshift (y + hstep n • e) (by simpa using hy)
      have hInt_term (v : R3 → ℝ) (hv_cont : Continuous v) (hv_bdd : ∀ y, |v y| ≤ M_f)
          (hv_supp : ∀ y, v y ≠ 0 → y ∈ K_thick) :
          Integrable (fun y => g y * v y) ν := by
        have heq : (fun y => g y * v y) = fun y => K_thick.indicator g y * v y := by
          funext y
          by_cases hy : v y = 0
          · simp [hy]
          · simp [hv_supp y hy]
        rw [heq]
        have hdom : Integrable (K_thick.indicator (fun _ : R3 => M_g * M_f)) ν :=
          (integrable_indicator_iff hK_thick_compact.isClosed.measurableSet).mpr
            (integrableOn_const (by
              rw [Units.space, smul_apply, smul_eq_mul]
              exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK_thick_compact.measure_lt_top).ne))
        refine hdom.mono' (hg_K_meas.mul hv_cont.measurable).aestronglyMeasurable (ae_of_all _ fun y => ?_)
        by_cases hy : y ∈ K_thick
        · rw [indicator_of_mem hy, indicator_of_mem hy, Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (by simpa [Real.norm_eq_abs] using hMg_bound y hy) (hv_bdd y)
            (abs_nonneg _) hMg_nn
        · simp [hy]
      have hInt_gf : Integrable (fun y => g y * f y) ν :=
        hInt_term f hf.continuous (fun y => by simpa [Real.norm_eq_abs] using hMf_bound y) hmemK_of_f
      have hInt_gfshift : Integrable (fun y => g y * f (y - hstep n • e)) ν :=
        hInt_term (fun y => f (y - hstep n • e)) (hf.continuous.comp (continuous_id.sub continuous_const))
          (fun y => by simpa [Real.norm_eq_abs] using hMf_bound _) hmemK_of_fshift
      have hInt_gshiftf : Integrable (fun y => g (y + hstep n • e) * f y) ν := by
        have htr : Integrable (fun y => g (y + hstep n • e) * f ((y + hstep n • e) - hstep n • e)) ν := by
          rw [C0.Z.integrable_raw_iff]
          exact (C0.Z.integrable_raw_iff.mp hInt_gfshift).comp_add_right (hstep n • e)
        simpa only [add_sub_cancel_right] using htr
      have hL_full : (∫ y in Ω, ((g (y + hstep n • e) - g y) / hstep n) * f y ∂ν) =
          ∫ y, ((g (y + hstep n • e) - g y) / hstep n) * f y ∂ν := by
        rw [← integral_indicator hΩ.measurableSet]
        congr 1; funext y
        by_cases hy : y ∈ Ω
        · simp [hy]
        · have hfy : f y = 0 := image_eq_zero_of_notMem_tsupport (fun h => hy (htsupp h))
          simp [hy, hfy]
      have hR_full : (∫ y in Ω, g y * ((f y - f (y - hstep n • e)) / hstep n) ∂ν) =
          ∫ y, g y * ((f y - f (y - hstep n • e)) / hstep n) ∂ν := by
        rw [← integral_indicator hΩ.measurableSet]
        congr 1; funext y
        by_cases hy : y ∈ Ω
        · simp [hy]
        · have hnotK : y ∉ K_thick := fun h => hy (hK_thick_sub h)
          have h1 : f y = 0 := by by_contra hc; exact hnotK (hmemK_of_f y hc)
          have h2 : f (y - hstep n • e) = 0 := by by_contra hc; exact hnotK (hmemK_of_fshift y hc)
          simp [hy, h1, h2]
      have hshift_raw : (∫ y, g (y + hstep n • e) * f y ∂ν) =
          ∫ y, g y * f (y - hstep n • e) ∂ν := by
        rw [C0.Z.raw_integral, C0.Z.raw_integral]
        congr 1
        have h := integral_add_right_eq_self (μ := volume)
          (fun z : R3 => g z * f (z - hstep n • e)) (hstep n • e)
        simpa only [add_sub_cancel_right] using h
      rw [hL_full, hR_full]
      have hL_eq : (fun y => ((g (y + hstep n • e) - g y) / hstep n) * f y) =
          fun y => (hstep n)⁻¹ * (g (y + hstep n • e) * f y - g y * f y) := by
        funext y; ring
      have hR_eq : (fun y => g y * ((f y - f (y - hstep n • e)) / hstep n)) =
          fun y => (hstep n)⁻¹ * (g y * f y - g y * f (y - hstep n • e)) := by
        funext y; ring
      rw [hL_eq, hR_eq, integral_const_mul, integral_const_mul,
        integral_sub hInt_gshiftf hInt_gf, integral_sub hInt_gf hInt_gfshift, hshift_raw]
      ring
    -- Pass to the limit on both sides by dominated convergence.
    have hL_tendsto :
        Tendsto (fun n => ∫ y in Ω, ((g (y + hstep n • e) - g y) / hstep n) * f y ∂ν) atTop
          (𝓝 (∫ y in Ω, (G y).ofLp j * f y ∂ν)) := by
      have hdom : Integrable ((tsupport f).indicator (fun _ : R3 => K_max * M_f)) (Measure.restrict ν Ω) :=
        ((integrable_indicator_iff (isClosed_tsupport f).measurableSet).mpr
          (integrableOn_const (by
            rw [Units.space, smul_apply, smul_eq_mul]
            exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hcs.measure_lt_top).ne))).integrableOn
      refine tendsto_integral_of_dominated_convergence
        ((tsupport f).indicator (fun _ : R3 => K_max * M_f)) (fun n => ?_) hdom (fun n => ?_) ?_
      · have heq : (fun y => ((g (y + hstep n • e) - g y) / hstep n) * f y) =
            fun y => ((K_thick.indicator g (y + hstep n • e) - K_thick.indicator g y) / hstep n) * f y := by
          funext y
          by_cases hy : f y = 0
          · simp [hy]
          · have h1 : y ∈ K_thick := htsupp_sub_K (subset_tsupport f hy)
            have h2 : y + hstep n • e ∈ K_thick := by
              have hzu := hFcov (subset_tsupport f hy)
              simp only [mem_iUnion] at hzu
              obtain ⟨y₀, hy₀F, hyz⟩ := hzu
              simp only [K_thick, mem_iUnion]
              refine ⟨y₀, hy₀F, ?_⟩
              rw [Metric.mem_ball, dist_eq_norm] at hyz
              rw [Metric.mem_closedBall, dist_eq_norm]
              have hr_le : r_min ≤ r0 y₀ := Finset.inf'_le r0 hy₀F
              calc
                ‖y + hstep n • e - y₀.1‖ = ‖(y - y₀.1) + hstep n • e‖ := by abel_nf
                _ ≤ ‖y - y₀.1‖ + ‖hstep n • e‖ := norm_add_le _ _
                _ = ‖y - y₀.1‖ + hstep n := by
                  rw [norm_smul, he_norm, mul_one, Real.norm_of_nonneg (hh_pos n).le]
                _ ≤ (3 / 2 : ℝ) * r0 y₀ := by linarith [hh_lt_half n]
            simp [h1, h2]
        rw [heq]
        exact (((hg_K_meas.comp (measurable_id.add measurable_const)).sub hg_K_meas).div_const _ |>.mul
          hf.continuous.measurable).aestronglyMeasurable
      · refine ae_of_all _ fun y => ?_
        by_cases hy : y ∈ tsupport f
        · rw [indicator_of_mem hy, Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (hh_pos n)]
          have hlt : |hstep n| < r_min := by
            rw [abs_of_pos (hh_pos n)]; linarith [hh_lt_half n, hr_min_pos]
          have hbd := hlip_tsupp y hy (hstep n) hlt
          rw [abs_of_pos (hh_pos n)] at hbd
          exact mul_le_mul ((div_le_iff₀ (hh_pos n)).mpr hbd)
            (by simpa [Real.norm_eq_abs] using hMf_bound y) (abs_nonneg _) hK_max_nn
        · have h0 : f y = 0 := image_eq_zero_of_notMem_tsupport hy
          simp [hy, h0]
      · filter_upwards [hG] with y hyG
        have hslope := hasDerivAt_iff_tendsto_slope_zero.mp (hyG j)
        have hnhds : Tendsto hstep atTop (𝓝[≠] (0 : ℝ)) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hh_lim
            (Eventually.of_forall fun n => (hh_pos n).ne')
        have hlim : Tendsto (fun n => (g (y + hstep n • e) - g y) / hstep n) atTop
            (𝓝 ((G y).ofLp j)) := by
          refine (hslope.comp hnhds).congr fun n => ?_
          simp [e, smul_eq_mul, div_eq_inv_mul]
        exact hlim.mul tendsto_const_nhds
    have hR_tendsto :
        Tendsto (fun n => ∫ y in Ω, g y * ((f y - f (y - hstep n • e)) / hstep n) ∂ν) atTop
          (𝓝 (∫ y in Ω, g y * (∇ f y).ofLp j ∂ν)) := by
      have hdom : Integrable (K_thick.indicator (fun _ : R3 => M_g * M_df)) (Measure.restrict ν Ω) :=
        ((integrable_indicator_iff hK_thick_compact.isClosed.measurableSet).mpr
          (integrableOn_const (by
            rw [Units.space, smul_apply, smul_eq_mul]
            exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK_thick_compact.measure_lt_top).ne))).integrableOn
      refine tendsto_integral_of_dominated_convergence
        (K_thick.indicator (fun _ : R3 => M_g * M_df)) (fun n => ?_) hdom (fun n => ?_) ?_
      · have hgm : AEStronglyMeasurable g (Measure.restrict ν Ω) :=
          hg_ind_meas.aestronglyMeasurable.restrict.congr
            (ae_restrict_of_forall_mem hΩ.measurableSet fun y hy => indicator_of_mem hy g)
        exact hgm.mul (((hf.continuous.sub (hf.continuous.comp
          (continuous_id.sub continuous_const))).div_const _).aestronglyMeasurable)
      · refine ae_of_all _ fun y => ?_
        by_cases hy : y ∈ K_thick
        · rw [indicator_of_mem hy, Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (hh_pos n)]
          have h1 : |g y| ≤ M_g := by simpa [Real.norm_eq_abs] using hMg_bound y hy
          let φ : ℝ → ℝ := fun t => f (y - t • e)
          have hφd (t : ℝ) : HasDerivAt φ (-((∇ f (y - t • e)).ofLp j)) t := by
            have hγ : HasDerivAt (fun s : ℝ => y - s • e) (-e) t :=
              (((hasDerivAt_const t y).sub
                ((hasDerivAt_id t).smul_const e)).congr_of_eventuallyEq
                (.of_forall fun _ => rfl)).congr_deriv (by simp)
            have hd := (hf.differentiable one_ne_zero (y - t • e)).hasFDerivAt.comp_hasDerivAt t hγ
            refine hd.congr_deriv ?_
            rw [map_neg, ← inner_gradient_left, inner_coordVector]
          have hmvt := (convex_Icc 0 (hstep n)).norm_image_sub_le_of_norm_deriv_le
            (fun t _ => (hφd t).differentiableAt)
            (fun t _ => by
              rw [(hφd t).deriv, norm_neg, Real.norm_eq_abs]
              have hle : |(∇ f (y - t • e)).ofLp j| ≤ ‖∇ f (y - t • e)‖ := by
                simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (∇ f (y - t • e)) j
              exact hle.trans (hMdf_bound _))
            (right_mem_Icc.mpr (hh_pos n).le) (left_mem_Icc.mpr (hh_pos n).le)
          simp only [φ, zero_smul, sub_zero, zero_sub, Real.norm_eq_abs, abs_neg,
            abs_of_pos (hh_pos n)] at hmvt
          exact mul_le_mul h1 ((div_le_iff₀ (hh_pos n)).mpr (by linarith)) (by positivity) hMg_nn
        · have h1 : f y = 0 := by
            by_contra hc; exact hy (htsupp_sub_K (subset_tsupport f hc))
          have h2 : f (y - hstep n • e) = 0 := by
            by_contra hc
            have hzu := hFcov (subset_tsupport f hc)
            simp only [mem_iUnion] at hzu
            obtain ⟨y₀, hy₀F, hyz⟩ := hzu
            apply hy
            simp only [K_thick, mem_iUnion]
            refine ⟨y₀, hy₀F, ?_⟩
            rw [Metric.mem_ball, dist_eq_norm] at hyz
            rw [Metric.mem_closedBall, dist_eq_norm]
            have hr_le : r_min ≤ r0 y₀ := Finset.inf'_le r0 hy₀F
            calc
              ‖y - y₀.1‖ = ‖(y - hstep n • e - y₀.1) + hstep n • e‖ := by abel_nf
              _ ≤ ‖y - hstep n • e - y₀.1‖ + ‖hstep n • e‖ := norm_add_le _ _
              _ = ‖y - hstep n • e - y₀.1‖ + hstep n := by
                rw [norm_smul, he_norm, mul_one, Real.norm_of_nonneg (hh_pos n).le]
              _ ≤ (3 / 2 : ℝ) * r0 y₀ := by linarith [hh_lt_half n]
          simp [hy, h1, h2]
      · refine ae_of_all _ fun y => ?_
        have hd := hasDerivAt_line_of_differentiableAt (hf.differentiable one_ne_zero y) j
        have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hd
        have hneg : Tendsto (fun n => -hstep n) atTop (𝓝[≠] (0 : ℝ)) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (by simpa using hh_lim.neg) (Eventually.of_forall fun n => neg_ne_zero.mpr (hh_pos n).ne')
        have hlim : Tendsto (fun n => (f y - f (y - hstep n • e)) / hstep n) atTop
            (𝓝 ((∇ f y).ofLp j)) := by
          refine (hslope.comp hneg).congr fun n => ?_
          simp only [Function.comp_def, smul_eq_mul, zero_add, neg_smul, zero_smul,
            add_zero, ← sub_eq_add_neg, e]
          field_simp [(hh_pos n).ne']
          ring
        exact tendsto_const_nhds.mul hlim
    refine ⟨hRhsLim_int, hLhsLim_int, ?_⟩
    exact tendsto_nhds_unique (hL_tendsto.congr hshift_eq) hR_tendsto.neg
  · -- Empty cover: `tsupport f = ∅`, hence `f = 0` everywhere.
    have hF_empty : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hFempty
    have hf0 : ∀ y, f y = 0 := fun y => by
      by_contra hy
      have hmem := hFcov (subset_tsupport f hy)
      simp [hF_empty] at hmem
    have hgf0 : ∀ y, ∇ f y = 0 := fun y => by
      have : f = fun _ => (0 : ℝ) := funext hf0
      rw [this, gradient_fun_const]
    simp only [hf0, hgf0, PiLp.zero_apply, mul_zero, integral_zero, neg_zero, Integrates]
    exact ⟨integrable_zero _ _ _, integrable_zero _ _ _, trivial⟩

/-! ### Uniqueness of weak gradient via local mollification -/

private def localMollBump (n : ℕ) : ContDiffBump (0 : R3) where
  rIn := (2 * ((n : ℝ) + 1))⁻¹
  rOut := ((n : ℝ) + 1)⁻¹
  rIn_pos := by positivity
  rIn_lt_rOut := by
    rw [inv_lt_inv₀ (by positivity) (by positivity)]
    linarith

private lemma ae_zero_of_weak_orthogonal {Ω : Set R3} (hΩ : IsOpen Ω) {H : R3 → ℝ}
    (_hHm : AEStronglyMeasurable H (Measure.restrict ν Ω))
    (hH : ∀ f : R3 → ℝ, ContDiff ℝ 1 f → HasCompactSupport f → tsupport f ⊆ Ω →
      Integrates (Measure.restrict ν Ω) (fun y => H y * f y) 0) :
    H =ᵐ[Measure.restrict ν Ω] 0 := by
  -- Cover `Ω` by countably many balls `B(x, r)` with `closedBall x (3*r) ⊆ Ω`.
  have hrad (x : Ω) : ∃ rx : ℝ, 0 < rx ∧ Metric.closedBall x.1 (3 * rx) ⊆ Ω := by
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hΩ x.1 x.2
    refine ⟨δ / 4, by linarith, ?_⟩
    exact (Metric.closedBall_subset_ball (by linarith)).trans hball
  choose r0 hr0 hcb0 using hrad
  have hball_ae (x : Ω) : ∀ᵐ y ∂(volume.restrict (Metric.ball x.1 (r0 x))), H y = 0 := by
    let r := r0 x
    have hr : 0 < r := hr0 x
    -- Build a smooth compact cutoff equal to `1` on `B(x, 2r)` with support in `closedBall x (3r) ⊆ Ω`.
    let b : ContDiffBump x.1 := ⟨2 * r, 3 * r, by linarith, by linarith⟩
    have hb_supp : tsupport (b : R3 → ℝ) ⊆ Ω := by
      refine subset_trans ?_ (hcb0 x)
      rw [b.tsupport_eq]
    have hHb_int : Integrable (fun y => H y * b y) (Measure.restrict ν Ω) :=
      (hH b b.contDiff b.hasCompactSupport hb_supp).1
    let φ : R3 → ℝ := (Metric.ball x.1 (2 * r)).indicator H
    have hφ_int : Integrable φ volume := by
      have hsub : Metric.ball x.1 (2 * r) ⊆ Ω :=
        (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))).trans
          (hcb0 x)
      have h1 : IntegrableOn (fun y => H y * b y) (Metric.ball x.1 (2 * r)) ν :=
        IntegrableOn.mono_set hHb_int hsub
      have h2 : IntegrableOn H (Metric.ball x.1 (2 * r)) ν := by
        refine h1.congr_fun (fun y hy => ?_) Metric.isOpen_ball.measurableSet
        have hby : b y = 1 := b.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
        simp [hby]
      exact C0.Z.integrable_raw_iff.mp
        ((integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr h2)
    have htend : ∀ᵐ y ∂volume,
        Tendsto (fun n => ((localMollBump n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ) y)
          atTop (𝓝 (φ y)) := by
      apply ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (K := 2)
        (φ := localMollBump) (by
          simpa only [localMollBump, one_div] using
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))) _ hφ_int.locallyIntegrable
      exact Eventually.of_forall fun n => by
        change ((n : ℝ) + 1)⁻¹ ≤ 2 * (2 * ((n : ℝ) + 1))⁻¹
        field_simp
        exact le_rfl
    have hvanish : ∀ y ∈ Metric.ball x.1 r, ∀ᶠ n in atTop,
        ((localMollBump n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ) y = 0 := by
      intro y hy
      obtain ⟨N, hN⟩ := exists_nat_gt r⁻¹
      refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
      have hrad_lt : ((n : ℝ) + 1)⁻¹ < r := by
        have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        rw [inv_lt_comm₀ hpos hr]
        have : r⁻¹ < (n : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr hn)
        linarith
      let ψ : R3 → ℝ := fun z => (localMollBump n).normed volume (y - z)
      have hψ_c1 : ContDiff ℝ 1 ψ :=
        (localMollBump n).contDiff_normed.comp (contDiff_const.sub contDiff_id)
      have hψ_supp_sub : Function.support ψ ⊆ Metric.ball x.1 (2 * r) := by
        intro z hz
        have hmem : y - z ∈ Metric.ball (0 : R3) ((n : ℝ) + 1)⁻¹ := by
          by_contra hnot
          apply hz
          dsimp only [ψ]
          rw [ContDiffBump.normed_def, (localMollBump n).zero_of_le_dist
            (by simpa [localMollBump, Metric.mem_ball, dist_zero_right] using hnot), zero_div]
        rw [Metric.mem_ball, dist_zero_right] at hmem
        rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
        calc
          ‖z - x.1‖ = ‖(y - x.1) - (y - z)‖ := by abel_nf
          _ ≤ ‖y - x.1‖ + ‖y - z‖ := norm_sub_le _ _
          _ < r + r := add_lt_add hy (hmem.trans hrad_lt)
          _ = 2 * r := by ring
      have hψ_cs : HasCompactSupport ψ :=
        HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x.1 (2 * r))
          (hψ_supp_sub.trans Metric.ball_subset_closedBall)
      have hψ_tsupp : tsupport ψ ⊆ Ω :=
        (closure_minimal (hψ_supp_sub.trans Metric.ball_subset_closedBall)
          Metric.isClosed_closedBall).trans
            ((Metric.closedBall_subset_closedBall (by linarith)).trans (hcb0 x))
      have hzero_nu : (∫ z in Ω, H z * ψ z ∂ν) = 0 := (hH ψ hψ_c1 hψ_cs hψ_tsupp).2
      have hzero_vol : (∫ z, ψ z * φ z) = 0 := by
        have hsub : Metric.ball x.1 (2 * r) ⊆ Ω :=
          (Metric.ball_subset_closedBall.trans
            (Metric.closedBall_subset_closedBall (by linarith))).trans (hcb0 x)
        have heq1 : (∫ z, ψ z * φ z) = ∫ z in Ω, H z * ψ z := by
          rw [← integral_indicator hΩ.measurableSet]
          congr 1; funext z
          by_cases hz : z ∈ Metric.ball x.1 (2 * r)
          · rw [indicator_of_mem (hsub hz)]
            dsimp only [φ]
            rw [indicator_of_mem hz, mul_comm]
          · have hψ0 : ψ z = 0 := by
              by_contra hc
              exact hz (hψ_supp_sub hc)
            dsimp only [φ]
            rw [indicator_of_notMem hz, hψ0, mul_zero]
            by_cases hzΩ : z ∈ Ω
            · rw [indicator_of_mem hzΩ, hψ0, mul_zero]
            · rw [indicator_of_notMem hzΩ]
        rw [heq1]
        have hc3 : (0 : ℝ) < c ^ 3 := pow_pos c_pos 3
        have hraw : (∫ z in Ω, H z * ψ z ∂ν) = c ^ 3 * ∫ z in Ω, H z * ψ z := by
          rw [Units.space, Measure.restrict_smul, integral_smul_measure,
            ENNReal.toReal_ofReal hc3.le, smul_eq_mul]
        rw [hraw] at hzero_nu
        exact (mul_eq_zero.mp hzero_nu).resolve_left hc3.ne'
      rw [convolution_def]
      have hsub_var := integral_sub_left_eq_self
        (fun z : R3 => (localMollBump n).normed volume (y - z) * φ z) volume y
      simp only [sub_sub_cancel] at hsub_var
      simpa only [ContinuousLinearMap.lsmul_apply, smul_eq_mul] using hsub_var.trans hzero_vol
    have htend_r := ae_restrict_of_ae htend (s := Metric.ball x.1 r)
    filter_upwards [htend_r, ae_restrict_mem Metric.isOpen_ball.measurableSet] with y hy_lim hyB
    have hlim0 : Tendsto (fun n => ((localMollBump n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ) y)
        atTop (𝓝 0) :=
      tendsto_const_nhds.congr' ((hvanish y hyB).mono fun _ hn => hn.symm)
    have hφy : φ y = 0 := tendsto_nhds_unique hy_lim hlim0
    have hy2 : y ∈ Metric.ball x.1 (2 * r) := Metric.ball_subset_ball (by linarith) hyB
    simpa [φ, hy2] using hφy
  obtain ⟨S, hSc, hScov⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun x : Ω => Metric.ball x.1 (r0 x)) (fun _ => Metric.isOpen_ball)
  have hΩ_eq : Ω = ⋃ x ∈ S, Metric.ball x.1 (r0 x) := by
    rw [hScov]
    ext y
    simp only [mem_iUnion]
    constructor
    · intro hy; exact ⟨⟨y, hy⟩, Metric.mem_ball_self (hr0 ⟨y, hy⟩)⟩
    · rintro ⟨x, hx⟩
      exact hcb0 x ((Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall (by linarith [hr0 x]))) hx)
  have hvol : H =ᵐ[volume.restrict Ω] 0 := by
    change ∀ᵐ y ∂(volume.restrict Ω), H y = 0
    rw [ae_restrict_iff' hΩ.measurableSet, hΩ_eq]
    have hall : ∀ᵐ y ∂volume, ∀ x ∈ S, y ∈ Metric.ball x.1 (r0 x) → H y = 0 := by
      rw [ae_ball_iff hSc]
      intro x _
      have := hball_ae x
      rwa [ae_restrict_iff' Metric.isOpen_ball.measurableSet] at this
    filter_upwards [hall] with y hy hyU
    rw [mem_iUnion₂] at hyU
    obtain ⟨x, hx, hyx⟩ := hyU
    exact hy x hx hyx
  exact ae_raw_restrict_iff.mpr hvol

/-! ### Lemma 3 Part 1: existence, uniqueness, ties, and finite max/min -/

/-- Part 1a of Lemma 3: existence, a.e. uniqueness, and line-gradient identity for locally
Lipschitz functions on an open set. -/
theorem t2L3_part1a :
    ∀ {Ω : Set R3}, IsOpen Ω → ∀ {g : R3 → ℝ}, LocalLipschitzOn g Ω →
      (∃ G : R3 → R3, LineGradientOn g G Ω ∧ WeakGradientOn g G Ω) ∧
      (∀ G₁ G₂ : R3 → R3, WeakGradientOn g G₁ Ω → WeakGradientOn g G₂ Ω →
        G₁ =ᵐ[Measure.restrict ν Ω] G₂) ∧
      (∀ G : R3 → R3, WeakGradientOn g G Ω → LineGradientOn g G Ω) := by
  intro Ω hΩ g hg
  obtain ⟨hGm, hGline⟩ := exists_lineGrad_of_localLipschitzOn hΩ hg
  have hGweak : WeakGradientOn g (lineGrad g) Ω :=
    weakGradientOn_of_lineGradientOn hΩ hg hGm hGline
  have huniq : ∀ G₁ G₂ : R3 → R3, WeakGradientOn g G₁ Ω → WeakGradientOn g G₂ Ω →
      G₁ =ᵐ[Measure.restrict ν Ω] G₂ := by
    intro G₁ G₂ h1 h2
    have hcoord (j : Fin 3) :
        (fun y => (G₁ y).ofLp j - (G₂ y).ofLp j) =ᵐ[Measure.restrict ν Ω] 0 := by
      refine ae_zero_of_weak_orthogonal hΩ ?_ ?_
      · exact ((continuous_coord j).comp_aestronglyMeasurable h1.1).sub
          ((continuous_coord j).comp_aestronglyMeasurable h2.1)
      · intro f hf hcs htsupp
        have ha := (h1.2 f hf hcs htsupp j).2
        have hb := (h2.2 f hf hcs htsupp j).2
        have hsub_eq : (fun y => ((G₁ y).ofLp j - (G₂ y).ofLp j) * f y) =
            fun y => (G₁ y).ofLp j * f y - (G₂ y).ofLp j * f y := by
          funext y; ring
        rw [hsub_eq]
        refine ⟨ha.1.sub hb.1, ?_⟩
        rw [integral_sub ha.1 hb.1, ha.2, hb.2, sub_self]
    have hall : ∀ᵐ y ∂(Measure.restrict ν Ω), ∀ j : Fin 3, (G₁ y).ofLp j - (G₂ y).ofLp j = 0 :=
      ae_all_iff.mpr hcoord
    filter_upwards [hall] with y hy
    ext j
    exact sub_eq_zero.mp (hy j)
  refine ⟨⟨lineGrad g, hGline, hGweak⟩, huniq, fun G hGw => ?_⟩
  have hae := huniq G (lineGrad g) hGw hGweak
  filter_upwards [hae, hGline] with y hy hline j
  rw [hy]
  exact hline j

/-- In 1D, zeros of a function where its derivative exists and is nonzero are isolated, hence
countable and of Lebesgue measure zero. -/
private lemma volume_zero_nonzero_deriv (φ : ℝ → ℝ) :
    volume {s : ℝ | φ s = 0 ∧ DifferentiableAt ℝ φ s ∧ deriv φ s ≠ 0} = 0 := by
  let E := {s : ℝ | φ s = 0 ∧ DifferentiableAt ℝ φ s ∧ deriv φ s ≠ 0}
  have hisol : ∀ s ∈ E, ∃ δ > 0, ∀ t, |t - s| < δ → t ≠ s → t ∉ E := by
    rintro s ⟨h0, hd, hne⟩
    have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hd.hasDerivAt
    have hev := hslope.eventually (isOpen_ne.mem_nhds hne)
    obtain ⟨δ, hδ, hδ_spec⟩ := Metric.mem_nhdsWithin_iff.mp hev
    refine ⟨δ, hδ, fun t hts hne_t htE => ?_⟩
    have hne0 : t - s ≠ 0 := sub_ne_zero.mpr hne_t
    have hdist : t - s ∈ Metric.ball (0 : ℝ) δ := by simpa [Metric.mem_ball, Real.dist_eq] using hts
    have hnz : (t - s)⁻¹ • (φ (s + (t - s)) - φ s) ≠ 0 := hδ_spec ⟨hdist, hne0⟩
    simp only [smul_eq_mul, add_sub_cancel, h0, htE.1, sub_self, mul_zero] at hnz
    exact hnz rfl
  -- Map each `s ∈ E` injectively to a pair of rationals `(q₁, q₂)` with `s ∈ (q₁, q₂) ⊆ (s - δ, s + δ)`.
  have hrat : ∀ s : E, ∃ p : ℚ × ℚ, (p.1 : ℝ) < s.1 ∧ (s.1 : ℝ) < (p.2 : ℝ) ∧
      ∀ t ∈ E, (p.1 : ℝ) < t → t < (p.2 : ℝ) → t = s.1 := by
    intro s
    obtain ⟨δ, hδ, hδ_spec⟩ := hisol s.1 s.2
    obtain ⟨q₁, hq₁a, hq₁b⟩ := exists_rat_btwn (show s.1 - δ < s.1 by linarith)
    obtain ⟨q₂, hq₂a, hq₂b⟩ := exists_rat_btwn (show s.1 < s.1 + δ by linarith)
    refine ⟨(q₁, q₂), hq₁b, hq₂a, fun t htE ht1 ht2 => ?_⟩
    by_contra hne
    exact hδ_spec t (abs_lt.mpr ⟨by linarith, by linarith⟩) hne htE
  choose f hf using hrat
  have hinj : Function.Injective f := by
    intro s₁ s₂ heq
    have h1 := hf s₁
    have h2 := hf s₂
    rw [heq] at h1
    exact Subtype.ext (h2.2.2 s₁.1 s₁.2 h1.1 h1.2.1)
  have hcount : E.Countable := by
    have : Countable E := Function.Injective.countable hinj
    exact Set.countable_coe_iff.mp inferInstance
  exact hcount.measure_zero volume

/-- Part 1b of Lemma 3: weak gradients of two locally Lipschitz functions agree a.e. on their tie
set. -/
theorem t2L3_part1b :
    ∀ {Ω : Set R3}, IsOpen Ω → ∀ {g₁ g₂ : R3 → ℝ} {G₁ G₂ : R3 → R3},
      LocalLipschitzOn g₁ Ω → LocalLipschitzOn g₂ Ω →
      WeakGradientOn g₁ G₁ Ω → WeakGradientOn g₂ G₂ Ω →
      ∀ᵐ y ∂(Measure.restrict ν Ω), g₁ y = g₂ y → G₁ y = G₂ y := by
  intro Ω hΩ g₁ g₂ G₁ G₂ hg₁ hg₂ hG₁ hG₂
  let d : R3 → ℝ := fun y => g₁ y - g₂ y
  have hd_lip : LocalLipschitzOn d Ω := by
    intro y hy
    obtain ⟨U₁, K₁, hU₁, hy₁, hU₁Ω, hLip₁⟩ := hg₁ y hy
    obtain ⟨U₂, K₂, hU₂, hy₂, hU₂Ω, hLip₂⟩ := hg₂ y hy
    refine ⟨U₁ ∩ U₂, K₁ + K₂, hU₁.inter hU₂, ⟨hy₁, hy₂⟩, inter_subset_left.trans hU₁Ω, ?_⟩
    intro a ha b hb
    have h1 := hLip₁.dist_le_mul a ha.1 b hb.1
    have h2 := hLip₂.dist_le_mul a ha.2 b hb.2
    rw [edist_dist, edist_dist]
    have hle : dist (d a) (d b) ≤ (↑(K₁ + K₂) : ℝ) * dist a b := by
      rw [Real.dist_eq] at h1 h2 ⊢
      have htri : |(g₁ a - g₂ a) - (g₁ b - g₂ b)| ≤ |g₁ a - g₁ b| + |g₂ a - g₂ b| := by
        simpa [show (g₁ a - g₂ a) - (g₁ b - g₂ b) = (g₁ a - g₁ b) - (g₂ a - g₂ b) by ring] using
          abs_sub (g₁ a - g₁ b) (g₂ a - g₂ b)
      push_cast
      linarith
    calc
      ENNReal.ofReal (dist (d a) (d b)) ≤ ENNReal.ofReal ((↑(K₁ + K₂) : ℝ) * dist a b) :=
        ENNReal.ofReal_le_ofReal hle
      _ = ((K₁ + K₂ : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (dist a b) := by
        rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
  have hline1 : LineGradientOn g₁ G₁ Ω := (t2L3_part1a hΩ hg₁).2.2 G₁ hG₁
  have hline2 : LineGradientOn g₂ G₂ Ω := (t2L3_part1a hΩ hg₂).2.2 G₂ hG₂
  obtain ⟨T, r, K, hTc, _, hTprop, hTcov⟩ := exists_countable_lipschitz_balls hΩ hd_lip
  -- On each ball `B(x, r/2)` and coordinate `j`, `{y ∈ B' | d y = 0 ∧ DiffAt ∧ deriv ≠ 0}` has measure 0.
  have hball_tie (x : R3) (hx : x ∈ T) (j : Fin 3) :
      ∀ᵐ y ∂(volume.restrict (Metric.ball x (r x / 2))),
        d y = 0 → DifferentiableAt ℝ (fun t : ℝ => d (y + t • coordVector j)) 0 →
          deriv (fun t : ℝ => d (y + t • coordVector j)) 0 = 0 := by
    let B' := Metric.ball x (r x / 2)
    have hrx : 0 < r x := (hTprop x hx).1
    have hcont : ContinuousOn d (Metric.ball x (r x)) := (hTprop x hx).2.2.continuousOn
    let D := {y ∈ B' | DifferentiableAt ℝ (fun t : ℝ => d (y + t • coordVector j)) 0}
    have hD_meas : MeasurableSet D := measurableSet_lineDiff_ball hrx hcont j
    let hseq : ℕ → ℝ := fun k => (r x / 2) / ((k : ℝ) + 2)
    have hh_pos (k : ℕ) : 0 < hseq k := by dsimp [hseq]; positivity
    have hh_lt (k : ℕ) : hseq k < r x / 2 := by
      dsimp [hseq]; exact div_lt_self (half_pos hrx) (by linarith)
    have hh_lim : Tendsto hseq atTop (𝓝 0) := by
      dsimp [hseq]
      have h1 : Tendsto (fun k : ℕ => ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [div_eq_mul_inv] using h1.const_mul (r x / 2)
    -- Express `deriv` on `D` as the pointwise limit of measurable difference quotients.
    let q (k : ℕ) (y : R3) : ℝ :=
      D.indicator (fun z => (d (z + hseq k • coordVector j) - d z) / hseq k) y
    have hq_meas (k : ℕ) : Measurable (q k) := by
      have h1 : Measurable (B'.indicator (fun z => (d (z + hseq k • coordVector j) - d z) / hseq k)) := by
        refine measurable_indicator_of_continuousOn_isOpen Metric.isOpen_ball ?_
        have hshift : ContinuousOn (fun z : R3 => d (z + hseq k • coordVector j)) B' := by
          refine hcont.comp (continuous_id.add continuous_const).continuousOn fun z hz => ?_
          rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
          calc
            ‖z + hseq k • coordVector j - x‖ = ‖(z - x) + hseq k • coordVector j‖ := by abel_nf
            _ ≤ ‖z - x‖ + ‖hseq k • coordVector j‖ := norm_add_le _ _
            _ = ‖z - x‖ + hseq k := by
              rw [norm_smul, norm_coordVector, mul_one, Real.norm_of_nonneg (hh_pos k).le]
            _ < r x / 2 + r x / 2 := add_lt_add hz (hh_lt k)
            _ = r x := add_halves (r x)
        exact (hshift.sub (hcont.mono (Metric.ball_subset_ball (by linarith)))).div_const _
      have heq : q k = D.indicator (B'.indicator (fun z => (d (z + hseq k • coordVector j) - d z) / hseq k)) := by
        ext z
        by_cases hz : z ∈ D
        · simp [q, hz, hz.1]
        · simp [q, hz]
      rw [heq]
      exact h1.indicator hD_meas
    let limD : R3 → ℝ := fun y => D.indicator (fun z => deriv (fun t : ℝ => d (z + t • coordVector j)) 0) y
    have hlimD_meas : Measurable limD := by
      refine measurable_of_tendsto_metrizable hq_meas (tendsto_pi_nhds.mpr fun y => ?_)
      by_cases hy : y ∈ D
      · simp only [q, limD, indicator_of_mem hy]
        have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hy.2.hasDerivAt
        have hnhds : Tendsto hseq atTop (𝓝[≠] (0 : ℝ)) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hh_lim
            (Eventually.of_forall fun k => (hh_pos k).ne')
        refine (hslope.comp hnhds).congr fun k => ?_
        simp [smul_eq_mul, div_eq_inv_mul]
      · simp [q, limD, hy]
    let bad : Set R3 := {y ∈ B' | d y = 0 ∧ DifferentiableAt ℝ (fun t : ℝ => d (y + t • coordVector j)) 0 ∧
      deriv (fun t : ℝ => d (y + t • coordVector j)) 0 ≠ 0}
    have hbad_meas : MeasurableSet bad := by
      have hd_ind : Measurable (B'.indicator d) :=
        measurable_indicator_of_continuousOn_isOpen Metric.isOpen_ball
          (hcont.mono (Metric.ball_subset_ball (by linarith)))
      have heq : bad = D ∩ {y : R3 | B'.indicator d y = 0} ∩ {y : R3 | limD y ≠ 0} := by
        ext y
        simp only [bad, D, limD, mem_ofPred_eq, mem_inter_iff]
        constructor
        · rintro ⟨hyB', h0, hd, hne⟩
          exact ⟨⟨⟨hyB', hd⟩, by simp [hyB', h0]⟩, by simp [hyB', hd, hne]⟩
        · rintro ⟨⟨⟨hyB', hd⟩, h0⟩, hne⟩
          simp only [indicator_of_mem hyB'] at h0
          simp only [mem_ofPred_eq, hyB', hd, and_self, indicator_of_mem] at hne
          exact ⟨hyB', h0, hd, hne⟩
      rw [heq]
      exact (hD_meas.inter (measurableSet_eq_fun hd_ind measurable_const)).inter
        (measurableSet_eq_fun hlimD_meas measurable_const).compl
    rw [ae_restrict_iff' Metric.isOpen_ball.measurableSet, ae_iff]
    have hsub : {y : R3 | ¬ (y ∈ B' → d y = 0 →
        DifferentiableAt ℝ (fun t : ℝ => d (y + t • coordVector j)) 0 →
          deriv (fun t : ℝ => d (y + t • coordVector j)) 0 = 0)} = bad := by
      ext y; simp [bad]
    rw [hsub]
    have hmp := measurePreserving_coordSplit j
    rw [← hmp.measure_preimage hbad_meas.nullMeasurableSet,
      Measure.prod_apply_symm (hbad_meas.preimage (coordSplit j).measurable)]
    suffices hzero : ∀ u : Fin 2 → ℝ, volume {s : ℝ | coordSplit j (s, u) ∈ bad} = 0 by
      exact (lintegral_congr fun u => hzero u).trans lintegral_zero
    intro u
    refine measure_mono_null ?_ (volume_zero_nonzero_deriv (fun s : ℝ => d (coordSplit j (s, u))))
    intro s hs
    have h1 : d (coordSplit j (s, u)) = 0 := hs.2.1
    have h2 : HasDerivAt (fun t : ℝ => d (coordSplit j (s, u) + t • coordVector j))
        (deriv (fun t : ℝ => d (coordSplit j (s, u) + t • coordVector j)) 0) 0 := hs.2.2.1.hasDerivAt
    have h2' : HasDerivAt (fun r : ℝ => d (coordSplit j (r, u)))
        (deriv (fun t : ℝ => d (coordSplit j (s, u) + t • coordVector j)) 0) s := by
      let τ : ℝ → ℝ := fun r => r - s
      have hτ : HasDerivAt τ 1 s := (hasDerivAt_id s).sub_const s
      have h2_at : HasDerivAt (fun t : ℝ => d (coordSplit j (s, u) + t • coordVector j))
          (deriv (fun t : ℝ => d (coordSplit j (s, u) + t • coordVector j)) 0) (τ s) := by
        simpa only [τ, sub_self] using h2
      have hcomp := h2_at.comp s hτ
      simp only [mul_one] at hcomp
      refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
      simp only [Function.comp_def, τ]
      rw [← coordSplit_add_fst, add_sub_cancel]
    exact ⟨h1, h2'.differentiableAt, h2'.deriv ▸ hs.2.2.2⟩
  have htie_nu : ∀ᵐ y ∂(Measure.restrict ν Ω), ∀ j : Fin 3,
      d y = 0 → DifferentiableAt ℝ (fun t : ℝ => d (y + t • coordVector j)) 0 →
        deriv (fun t : ℝ => d (y + t • coordVector j)) 0 = 0 := by
    rw [ae_raw_restrict_iff, ae_restrict_iff' hΩ.measurableSet, hTcov]
    have hall : ∀ᵐ y ∂volume, ∀ x ∈ T, ∀ j : Fin 3, y ∈ Metric.ball x (r x / 2) →
        d y = 0 → DifferentiableAt ℝ (fun t : ℝ => d (y + t • coordVector j)) 0 →
          deriv (fun t : ℝ => d (y + t • coordVector j)) 0 = 0 := by
      rw [ae_ball_iff hTc]
      intro x hx
      rw [ae_all_iff]
      intro j
      have := hball_tie x hx j
      rwa [ae_restrict_iff' Metric.isOpen_ball.measurableSet] at this
    filter_upwards [hall] with y hy hyU j h0 hd
    rw [mem_iUnion₂] at hyU
    obtain ⟨x, hx, hyx⟩ := hyU
    exact hy x hx j hyx h0 hd
  filter_upwards [hline1, hline2, htie_nu] with y hy1 hy2 htie hEq
  ext j
  have hd_at : HasDerivAt (fun t : ℝ => d (y + t • coordVector j))
      ((G₁ y).ofLp j - (G₂ y).ofLp j) 0 := (hy1 j).sub (hy2 j)
  have h0 : d y = 0 := sub_eq_zero.mpr hEq
  have hdz := htie j h0 hd_at.differentiableAt
  rw [hd_at.deriv] at hdz
  exact sub_eq_zero.mp hdz

/-- Part 1c of Lemma 3: finite maxima and minima of locally Lipschitz functions are locally
Lipschitz, and any measurable attaining-branch selector is their weak and line gradient. -/
theorem t2L3_part1c :
    ∀ {N : ℕ} (hN : 0 < N) {Ω : Set R3}, IsOpen Ω →
      ∀ (g : Fin N → R3 → ℝ) (G : Fin N → R3 → R3),
      (∀ i, LocalLipschitzOn (g i) Ω ∧ WeakGradientOn (g i) (G i) Ω) →
      let hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
      let gMax := fun y => Finset.univ.sup' hne (fun i => g i y)
      let gMin := fun y => Finset.univ.inf' hne (fun i => g i y)
      LocalLipschitzOn gMax Ω ∧ LocalLipschitzOn gMin Ω ∧
      (∀ GMax : R3 → R3, AEStronglyMeasurable GMax (Measure.restrict ν Ω) →
        (∀ᵐ y ∂(Measure.restrict ν Ω), ∃ i, g i y = gMax y ∧ GMax y = G i y) →
        WeakGradientOn gMax GMax Ω ∧ LineGradientOn gMax GMax Ω) ∧
      (∀ GMin : R3 → R3, AEStronglyMeasurable GMin (Measure.restrict ν Ω) →
        (∀ᵐ y ∂(Measure.restrict ν Ω), ∃ i, g i y = gMin y ∧ GMin y = G i y) →
        WeakGradientOn gMin GMin Ω ∧ LineGradientOn gMin GMin Ω) := by
  intro N hN Ω hΩ g G hgg
  dsimp only
  let hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  let gMax := fun y => Finset.univ.sup' hne (fun i => g i y)
  let gMin := fun y => Finset.univ.inf' hne (fun i => g i y)
  have hMaxLip : LocalLipschitzOn gMax Ω := by
    intro y hy
    choose U K hU hyU hUΩ hLip using fun i : Fin N => (hgg i).1 y hy
    let Kmax : ℝ≥0 := Finset.univ.sup' hne K
    refine ⟨⋂ i : Fin N, U i, Kmax, isOpen_iInter_of_finite hU,
      mem_iInter.mpr hyU, (iInter_subset U ⟨0, hN⟩).trans (hUΩ ⟨0, hN⟩), ?_⟩
    intro a ha b hb
    rw [edist_dist, edist_dist]
    have hK_le (i : Fin N) : (K i : ℝ) ≤ (Kmax : ℝ) :=
      NNReal.coe_le_coe.mpr (Finset.le_sup' K (Finset.mem_univ i))
    have hbranch (i : Fin N) : |g i a - g i b| ≤ (Kmax : ℝ) * dist a b := by
      have h := (hLip i).dist_le_mul a (mem_iInter.mp ha i) b (mem_iInter.mp hb i)
      rw [Real.dist_eq] at h
      exact h.trans (mul_le_mul_of_nonneg_right (hK_le i) dist_nonneg)
    have h1 : gMax a - gMax b ≤ (Kmax : ℝ) * dist a b := by
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' hne (fun i => g i a)
      have hbi : g i b ≤ gMax b := Finset.le_sup' (fun j => g j b) (Finset.mem_univ i)
      have hbi' : g i a - g i b ≤ (Kmax : ℝ) * dist a b :=
        (le_abs_self (g i a - g i b)).trans (hbranch i)
      dsimp only [gMax] at hbi ⊢
      linarith
    have h2 : gMax b - gMax a ≤ (Kmax : ℝ) * dist a b := by
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' hne (fun i => g i b)
      have hai : g i a ≤ gMax a := Finset.le_sup' (fun j => g j a) (Finset.mem_univ i)
      have hai' : g i b - g i a ≤ (Kmax : ℝ) * dist a b := by
        calc
          g i b - g i a ≤ |g i b - g i a| := le_abs_self _
          _ = |g i a - g i b| := abs_sub_comm _ _
          _ ≤ (Kmax : ℝ) * dist a b := hbranch i
      dsimp only [gMax] at hai ⊢
      linarith
    have habs : dist (gMax a) (gMax b) ≤ (Kmax : ℝ) * dist a b := by
      rw [Real.dist_eq, abs_le]; exact ⟨by linarith, h1⟩
    calc
      ENNReal.ofReal (dist (gMax a) (gMax b))
        ≤ ENNReal.ofReal ((Kmax : ℝ) * dist a b) :=
          ENNReal.ofReal_le_ofReal habs
      _ = (Kmax : ℝ≥0∞) * ENNReal.ofReal (dist a b) := by
          rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
  have hMinLip : LocalLipschitzOn gMin Ω := by
    intro y hy
    choose U K hU hyU hUΩ hLip using fun i : Fin N => (hgg i).1 y hy
    let Kmax : ℝ≥0 := Finset.univ.sup' hne K
    refine ⟨⋂ i : Fin N, U i, Kmax, isOpen_iInter_of_finite hU,
      mem_iInter.mpr hyU, (iInter_subset U ⟨0, hN⟩).trans (hUΩ ⟨0, hN⟩), ?_⟩
    intro a ha b hb
    rw [edist_dist, edist_dist]
    have hK_le (i : Fin N) : (K i : ℝ) ≤ (Kmax : ℝ) :=
      NNReal.coe_le_coe.mpr (Finset.le_sup' K (Finset.mem_univ i))
    have hbranch (i : Fin N) : |g i a - g i b| ≤ (Kmax : ℝ) * dist a b := by
      have h := (hLip i).dist_le_mul a (mem_iInter.mp ha i) b (mem_iInter.mp hb i)
      rw [Real.dist_eq] at h
      exact h.trans (mul_le_mul_of_nonneg_right (hK_le i) dist_nonneg)
    have h1 : gMin a - gMin b ≤ (Kmax : ℝ) * dist a b := by
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' hne (fun i => g i b)
      have hai : gMin a ≤ g i a := Finset.inf'_le (fun j => g j a) (Finset.mem_univ i)
      have hbi' : g i a - g i b ≤ (Kmax : ℝ) * dist a b :=
        (le_abs_self (g i a - g i b)).trans (hbranch i)
      dsimp only [gMin] at hai ⊢
      linarith
    have h2 : gMin b - gMin a ≤ (Kmax : ℝ) * dist a b := by
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' hne (fun i => g i a)
      have hbi : gMin b ≤ g i b := Finset.inf'_le (fun j => g j b) (Finset.mem_univ i)
      have hai' : g i b - g i a ≤ (Kmax : ℝ) * dist a b := by
        calc
          g i b - g i a ≤ |g i b - g i a| := le_abs_self _
          _ = |g i a - g i b| := abs_sub_comm _ _
          _ ≤ (Kmax : ℝ) * dist a b := hbranch i
      dsimp only [gMin] at hbi ⊢
      linarith
    have habs : dist (gMin a) (gMin b) ≤ (Kmax : ℝ) * dist a b := by
      rw [Real.dist_eq, abs_le]; exact ⟨by linarith, h1⟩
    calc
      ENNReal.ofReal (dist (gMin a) (gMin b))
        ≤ ENNReal.ofReal ((Kmax : ℝ) * dist a b) :=
          ENNReal.ofReal_le_ofReal habs
      _ = (Kmax : ℝ≥0∞) * ENNReal.ofReal (dist a b) := by
          rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
  have htransfer {f : R3 → ℝ} (hf : LocalLipschitzOn f Ω) (F : R3 → R3)
      (hFm : AEStronglyMeasurable F (Measure.restrict ν Ω))
      (hF : ∀ᵐ y ∂(Measure.restrict ν Ω), ∃ i, g i y = f y ∧ F y = G i y) :
      WeakGradientOn f F Ω ∧ LineGradientOn f F Ω := by
    obtain ⟨G₀, hG₀_line, hG₀_weak⟩ := (t2L3_part1a hΩ hf).1
    have hties : ∀ᵐ y ∂(Measure.restrict ν Ω), ∀ i : Fin N, g i y = f y → G i y = G₀ y :=
      ae_all_iff.mpr fun i => t2L3_part1b hΩ (hgg i).1 hf (hgg i).2 hG₀_weak
    have hFeq : F =ᵐ[Measure.restrict ν Ω] G₀ := by
      filter_upwards [hF, hties] with y ⟨i, hgi, hFi⟩ htie
      rw [hFi, htie i hgi]
    have hFline : LineGradientOn f F Ω := by
      filter_upwards [hFeq, hG₀_line] with y hy hline j
      rw [hy]; exact hline j
    have hFweak : WeakGradientOn f F Ω := by
      refine ⟨hFm, fun φ hφ hcs htsupp j => ?_⟩
      obtain ⟨hI1, hI2, hEq⟩ := hG₀_weak.2 φ hφ hcs htsupp j
      have hcongr : (fun y => (G₀ y).ofLp j * φ y) =ᵐ[Measure.restrict ν Ω]
          fun y => (F y).ofLp j * φ y :=
        hFeq.mono fun y hy => by dsimp only; rw [hy]
      exact ⟨hI1, hI2.congr hcongr, (integral_congr_ae hcongr.symm).trans hEq⟩
    exact ⟨hFweak, hFline⟩
  exact ⟨hMaxLip, hMinLip, htransfer hMaxLip, htransfer hMinLip⟩

end

end LiebOxford.Blueprint.T2.B
