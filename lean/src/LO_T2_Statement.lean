import LO_T2_Defs

/-!
# Many-Body Closure, Trial-Cost, Stability-Reserve, and Overlap Statements

Provides the component interfaces for:
- the `N`-body closure (`T2L0aStatement`–`T2L0dStatement`, `T2L0Statement`),
- the bulk site trial (`T2L1Statement`),
- the concavity prefix certificate and stability reserves (`T2L2CertificateStatement`, `T2L2Statement`),
- the weak-gradient / probability-shell calculus and exact overlap identity
  (`T2L3Statement`, `T2L5ConfigStatement`, `T2L5Statement`),
- and the helper `trialDensity_of_rawState`.
-/

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology Gradient
open LiebOxford.Blueprint.OneSided
open LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw phys)

namespace LiebOxford.Blueprint.T2

noncomputable section

local notation "ν" => Units.raw.space
local notation "du" => (volume.restrict (Ioo (0 : ℝ) 1))

/-! ## The N-body closure (Lemmas 0a–0d and 0) -/

/-- Lemma 0a. Marginal measure identity, signed and extended test formulas, Borel
representative extraction, physical-to-raw dilation transfer, and the `N = 0` case. -/
def T2L0aStatement : Prop :=
  (∀ {N : ℕ} {P : Measure (Config N)} {h : R3 → ℝ}, RawState P h →
    Integrable h ν ∧ Integrable (fun x => h x ^ (4 / 3 : ℝ)) ν ∧ (∀ x, 0 ≤ h x) ∧
    RawMarginal P h ∧ Integrates ν h (N : ℝ) ∧
    IndirectCoulomb P (raw.dxDensity h) = pairEnergy P - raw.energy h ∧
    (∀ G : R3 → ℝ≥0∞, Measurable G →
      (∫⁻ X, ∑ i : Fin N, G (X i) ∂P) = ∫⁻ x, ENNReal.ofReal (h x) * G x ∂ν) ∧
    (∀ G : R3 → ℝ, Integrable (fun x => h x * G x) ν →
      Integrable (fun X : Config N => ∑ i : Fin N, G (X i)) P ∧
      (∫ X, ∑ i : Fin N, G (X i) ∂P) = ∫ x, h x * G x ∂ν) ∧
    (∃ h₀ : R3 → ℝ, Measurable h₀ ∧ (∀ x, 0 ≤ h₀ x) ∧ h =ᵐ[ν] h₀ ∧ RawState P h₀ ∧
      raw.energy h₀ = raw.energy h ∧ raw.power h₀ = raw.power h ∧
      IndirectCoulomb P (raw.dxDensity h₀) = IndirectCoulomb P (raw.dxDensity h))) ∧
  (∀ {N : ℕ} {P : Measure (Config N)} {h : R3 → ℝ},
    IsProbabilityMeasure P → (∀ x, 0 ≤ h x) → Integrable h ν →
    Integrable (fun x => h x ^ (4 / 3 : ℝ)) ν →
    (∀ i j : Fin N, i ≠ j → ∀ᵐ X ∂P, X i ≠ X j) →
    Integrable pairSum P → RawMarginal P h → RawState P h) ∧
  (∀ {N : ℕ} {P : Measure (Config N)} {g : R3 → ℝ}, NBodyState N P g →
    let h := undilateDensity g
    let Q := undilateLaw P
    RawState Q h ∧
    raw.power h = ∫ x : R3, g x ^ (4 / 3 : ℝ) ∧
    raw.energy h = c * DirectCoulomb g ∧
    pairEnergy Q = c * ∫ X : Config N, pairSum X ∂P ∧
    IndirectCoulomb Q (raw.dxDensity h) = c * IndirectCoulomb P g) ∧
  (∀ {P : Measure (Config 0)} {g : R3 → ℝ}, NBodyState 0 P g →
    g =ᵐ[volume] 0 ∧ DirectCoulomb g = 0 ∧ (∫ x : R3, g x ^ (4 / 3 : ℝ)) = 0 ∧
    IndirectCoulomb P g = 0)

/-- Lemma 0b. Signed capped potential continuity, sharp raw two-charge Hartree continuity,
and the raw `L¹ ∩ L^{4/3}` energy bound. -/
def T2L0bStatement : Prop :=
  (∀ {f : R3 → ℝ} {M : ℝ}, Integrable f ν → 0 ≤ M → (∀ᵐ z ∂ν, |f z| ≤ M) →
    Continuous (raw.pot f) ∧
    ∀ (y y' : R3) (r : ℝ), 0 < ‖y - y'‖ → ‖y - y'‖ < r →
      |raw.pot f y - raw.pot f y'| ≤ 12 * M * r ^ 2 + ‖y - y'‖ * oneNorm ν f / r ^ 2) ∧
  (∀ {f g : R3 → ℝ} {Mplus : ℝ}, Integrable f ν → Integrable g ν →
    (∃ D : ℝ, ∀ᵐ y ∂ν, |f y| ≤ D) → (∃ D : ℝ, ∀ᵐ y ∂ν, |g y| ≤ D) →
    0 ≤ Mplus → (∀ᵐ y ∂ν, |f y + g y| ≤ Mplus) →
    CoulombFinite raw f ∧ CoulombFinite raw g ∧
    Integrable (fun y => (f y - g y) * raw.pot (f + g) y) ν ∧
    raw.energy f - raw.energy g = (1 / 2) * ∫ y, (f y - g y) * raw.pot (f + g) y ∂ν ∧
    |raw.energy f - raw.energy g| ≤
      (5 / 4) * Mplus ^ (1 / 3 : ℝ) * oneNorm ν (f + g) ^ (2 / 3 : ℝ) * oneNorm ν (f - g)) ∧
  (∀ {h : R3 → ℝ}, (∀ x, 0 ≤ h x) → Integrable h ν →
    Integrable (fun x => h x ^ (4 / 3 : ℝ)) ν →
    CoulombIntegrable (raw.dxDensity h) ∧
    (∀ᵐ x ∂ν, Integrable (fun y => h y * ‖x - y‖⁻¹) ν) ∧
    Integrable (hartreeKernel h h) (Measure.prod ν ν) ∧
    raw.energy h = (1 / 2) * ∫ p, hartreeKernel h h p ∂(Measure.prod ν ν) ∧
    raw.energy h ≤ raw.mass h ^ 2 / 2 + raw.power h ^ 2 / 4 + 3 * raw.power h / 4)

/-- Lemma 0c. Simultaneous conditioning of all coordinates onto growing balls and density sublevels,
producing compactly supported capped states with energy and power limits. -/
def T2L0cStatement : Prop :=
  ∀ {N : ℕ} {P : Measure (Config N)} {h : R3 → ℝ},
    0 < N → RawState P h → Measurable h →
    let p := conditioningProb P h
    let P_n := conditionedLaw P h
    (∀ n, MeasurableSet (conditioningSites h n) ∧ MeasurableSet (conditioningEvent N h n)) ∧
    Monotone (conditioningEvent N h) ∧ (⋃ n : ℕ, conditioningEvent N h n) = univ ∧
    Monotone p ∧ (∀ n, p n ≤ 1) ∧ Tendsto p atTop (𝓝 1) ∧
    ∃ f : ℕ → R3 → ℝ,
      let h_n := fun n => conditionedDensity (p n) (f n)
      (∀ n, Measurable (f n) ∧ (∀ x, 0 ≤ f n x) ∧ (∀ x, f n x ≤ h x) ∧
        (∀ x, x ∉ conditioningSites h n → f n x = 0)) ∧
      (∀ n x, f n x ≤ f (n + 1) x) ∧
      (∀ᵐ x ∂ν, Tendsto (fun n => f n x) atTop (𝓝 (h x))) ∧
      (∀ n, p n ≠ 0 →
        0 < (p n).toReal ∧ RawState (P_n n) (h_n n) ∧
        P_n n (configBall N ((n : ℝ) + 1))ᶜ = 0 ∧
        (∀ x, h_n n x ∈ Icc 0 (((n : ℝ) + 1) / (p n).toReal)) ∧
        (∀ x, x ∉ Metric.closedBall (0 : R3) ((n : ℝ) + 1) → h_n n x = 0) ∧
        raw.mass (h_n n) = (N : ℝ) ∧ Integrable pairSum (P_n n)) ∧
      Tendsto (fun n => raw.energy (h_n n)) atTop (𝓝 (raw.energy h)) ∧
      Tendsto (fun n => raw.power (h_n n)) atTop (𝓝 (raw.power h)) ∧
      Tendsto (fun n => pairEnergy (P_n n)) atTop (𝓝 (pairEnergy P))

/-- Lemma 0d. Independent Gaussian jitter of a compactly supported capped raw state,
retaining cap and mass, yielding a smooth law with positive Schwartz marginal, and passing
pair energy, Hartree energy, `L¹`, and `L^{4/3}` power to their limits. -/
def T2L0dStatement : Prop :=
  ∀ {N : ℕ} {P' : Measure (Config N)} {h' : R3 → ℝ} {R M : ℝ},
    0 < N → 0 ≤ R → 0 < M → RawState P' h' →
    P' (configBall N R)ᶜ = 0 → (∀ x, h' x ≤ M) →
    (∀ ε : ℝ, 0 < ε →
      let Pε := jitterLaw P' ε
      let hε := jitterDensity h' ε
      let pε := jitterJointDensity P' ε
      (∀ y : R3, Integrable (fun x => h' x * jitterGaussian ε (y - x)) volume) ∧
      (∀ Y : Config N, Integrable (fun X => ∏ i : Fin N, jitterGaussian ε (Y i - X i)) P') ∧
      ContDiff ℝ ⊤ pε ∧ (∀ Y, 0 ≤ pε Y) ∧
      Integrable pε (Measure.pi (fun _ : Fin N => (volume : Measure R3))) ∧
      Pε = (Measure.pi (fun _ : Fin N => (volume : Measure R3))).withDensity
        (fun Y => ENNReal.ofReal (pε Y)) ∧
      SmoothLaw Pε ∧ PositiveSchwartz hε ∧
      PositiveDensity hε M (jitterDecay N R ε) ∧
      RawState Pε hε ∧ raw.mass hε = (N : ℝ) ∧ (∀ y, hε y ≤ M) ∧
      pairEnergy Pε ≤ pairEnergy P' ∧ raw.power hε ≤ raw.power h') ∧
    Tendsto (fun ε => pairEnergy (jitterLaw P' ε)) (𝓝[>] 0) (𝓝 (pairEnergy P')) ∧
    Tendsto (fun ε => oneNorm ν (jitterDensity h' ε - h')) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun ε => raw.energy (jitterDensity h' ε)) (𝓝[>] 0) (𝓝 (raw.energy h')) ∧
    Tendsto (fun ε => raw.power (jitterDensity h' ε)) (𝓝[>] 0) (𝓝 (raw.power h'))

/-- Lemma 0. Physical closure from smooth raw `N`-body laws to `LiebOxfordUpperBound (a / c)`. -/
def T2L0Statement : Prop :=
  ∀ {a : ℝ}, SmoothRawNBodyBound a → LiebOxford.LiebOxfordUpperBound (a / c)

/-! ## Bulk site trial, concavity prefix certificate, stability reserves, and overlap identity -/

/-- Lemma 1. `C¹` pole extension of the bulk site trial, pooled background regularity and weak
Poisson identity, exact bulk self-energy average, and the two-sided trial bound. -/
def T2L1Statement : Prop :=
  ∀ {h : R3 → ℝ} {cap decay : ℝ}, TrialDensity h cap decay →
    let b₀ := raw.pool h
    let Q := raw.Q h
    let m := raw.mass h
    twoSidedCost h ≤ (3 / 2) * (∫ u, bulkTerm h u ∂du) + (3 / 8) * variance (raw.Z h) ∧
    (∀ x : R3, ContDiff ℝ 1 (siteTrial h x) ∧
      (∀ y, siteTrial h x y ∈ Icc 0 ((3 / 2) * cap ^ (1 / 3 : ℝ))) ∧
      (∀ y, y ≠ x → siteTrial h x y ≤ coulombKernel x y ∧ 0 ≤ siteResidual h x y) ∧
      HasGradientAt (siteTrial h x) (((1 / 2) * h x ^ (-(2 / 3 : ℝ))) • ∇ h x) x ∧
      MemLp (∇ (siteTrial h x)) 2 ν ∧ Integrable (fun y => ‖∇ (siteTrial h x) y‖ ^ 2) ν ∧
      ∃ κ : ℝ, IsLeast (h '' Metric.closedBall x 2) κ ∧ 0 < κ ∧
        ∀ y : R3, 2 ≤ ‖y - x‖ →
          κ ≤ raw.M h y ‖y - x‖ ∧
          ‖∇ (siteTrial h x) y‖ ≤
            (1 + decay * (1 + ‖x‖) ^ 8 * κ ^ (-(2 / 3 : ℝ)) / 140) / ‖y - x‖ ^ 2) ∧
    Measurable (fun p : R3 × R3 => ∇ (siteTrial h p.1) p.2) ∧
    Measurable (fun p : R3 × R3 => siteResidual h p.1 p.2) ∧
    Measurable (fun p : R3 × R3 => siteResidualGradient h p.1 p.2) ∧
    ContDiff ℝ 1 (raw.pot h) ∧ FieldDecay (raw.pot h) (greenBound m decay 1) (greenBound m decay 2) ∧
    ContDiff ℝ 1 (raw.pot b₀) ∧
    FieldDecay (raw.pot b₀) (2 * greenBound m decay 1) (2 * greenBound m decay 2) ∧
    raw.pot b₀ = raw.pot h - Q ∧
    CoulombFinite raw b₀ ∧
    MemLp (∇ (raw.pot b₀)) 2 ν ∧ Integrable (fun y => ‖∇ (raw.pot b₀) y‖ ^ 2) ν ∧
    raw.energy b₀ = (1 / 6) * ∫ y, ‖∇ (raw.pot b₀) y‖ ^ 2 ∂ν ∧
    (∀ w : R3 → ℝ, ContDiff ℝ 1 w → HasCompactSupport w → WeakPair (raw.pot b₀) b₀ w) ∧
    Integrable (fun p : R3 × R3 => h p.1 * ‖∇ (siteTrial h p.1) p.2‖ ^ 2) (Measure.prod ν ν) ∧
    Integrable (fun u => bulkLaw u ^ 2 * raw.H h u) du ∧
    bulkSelfEnergy h = (3 / 2) * ∫ u, bulkLaw u ^ 2 * raw.H h u ∂du ∧
    Integrable (bulkTerm h) du ∧
    Integrable (raw.Z h) chargeMeasure ∧ Integrable (fun u => ‖raw.Z h u‖ ^ 2) chargeMeasure ∧
    Integrable (fun y => b₀ y * Q y) ν

/-- Prefix positivity certificate at `α = 199 / 200`, proved directly via concavity of `R_*`
with zero Bernstein certificates. -/
def T2L2CertificateStatement : Prop :=
  t2Alpha + t2LambdaOne + t2LambdaTwo = 1 ∧
  (∀ a ∈ Icc (0 : ℝ) 1,
    IntegrableOn (fun t => (t2Alpha * W t - K T t) * t ^ (2 / 3 : ℝ)) (Ioo 0 (a ^ 3))) ∧
  strengthenedPrefix 0 = 0 ∧
  (∀ a ∈ Ioc (0 : ℝ) 1, 0 < strengthenedPrefix a) ∧
  strengthenedPrefix (1 / 4) = 7048206309 / 165356240896000 ∧
  strengthenedPrefix 1 = 217133139 / 46299747450880

/-- Strengthened variance comparison and both stability terms `𝒟₁, 𝒟₂` at `α = 199 / 200`,
`λ₁ = 1 / 20000`, `λ₂ = 99 / 20000`. -/
def T2L2Statement : Prop :=
  ∀ {h : R3 → ℝ} {cap decay : ℝ}, TrialDensity h cap decay →
    reserveOne h = t2LambdaOne * ((9 / 10) * raw.power h - (3 / 2) * ∫ u, bulkTerm h u ∂du) ∧
    variance (raw.Z h) ≤ t2Alpha * ∫ t, W t * raw.v h t ∂du ∧
    reserveTwo h ≤ (3 / 8) * t2LambdaTwo * ∫ t, W t * raw.v h t ∂du ∧
    Integrable (fun t => K T t * ‖raw.GZ h t‖ ^ 2) du ∧
    Integrable (fun t => K T t * raw.v h t) du ∧
    Integrable (fun t => W t * raw.v h t) du ∧
    Integrable (fun t => (t2Alpha * W t + K T t) * raw.v h t) du ∧
    Integrable (fun t => (t2Alpha * W t - K T t) * raw.v h t) du ∧
    variance (raw.Z h) ≤ ∫ t, K T t * raw.v h t ∂du ∧
    (∫ t, K T t * raw.v h t ∂du) ≤ t2Alpha * ∫ t, W t * raw.v h t ∂du ∧
    Integrable (fun u => (bulkLaw u + bulkLaw u ^ 2) * eulerDeficit h u) du ∧
    0 ≤ reserveOne h ∧
    Integrable (derivativeReserveKernel h) (Measure.prod du ν) ∧
    Integrable (fun u => W u * ‖raw.GZ h u‖ ^ 2) du ∧
    0 ≤ reserveTwo h ∧
    reserveTwo h = (3 / 8) * t2LambdaTwo * ∫ u, W u * ‖raw.GZ h u‖ ^ 2 ∂du

/-- Lemma 3. Line/weak gradients of locally Lipschitz functions, a.e. equality on ties, gradients
of finite maxima and minima, compact-to-decaying weak testing against finite signed sources, and
the exact weak pairing, energy, disjoint Newton average, and trace limit of probability shells. -/
def T2L3Statement : Prop :=
  (∀ {Ω : Set R3}, IsOpen Ω → ∀ {g : R3 → ℝ}, LocalLipschitzOn g Ω →
    (∃ G : R3 → R3, LineGradientOn g G Ω ∧ WeakGradientOn g G Ω) ∧
    (∀ G₁ G₂ : R3 → R3, WeakGradientOn g G₁ Ω → WeakGradientOn g G₂ Ω →
      G₁ =ᵐ[Measure.restrict ν Ω] G₂) ∧
    (∀ G : R3 → R3, WeakGradientOn g G Ω → LineGradientOn g G Ω)) ∧
  (∀ {Ω : Set R3}, IsOpen Ω → ∀ {g₁ g₂ : R3 → ℝ} {G₁ G₂ : R3 → R3},
    LocalLipschitzOn g₁ Ω → LocalLipschitzOn g₂ Ω →
    WeakGradientOn g₁ G₁ Ω → WeakGradientOn g₂ G₂ Ω →
    ∀ᵐ y ∂(Measure.restrict ν Ω), g₁ y = g₂ y → G₁ y = G₂ y) ∧
  (∀ {N : ℕ} (hN : 0 < N) {Ω : Set R3}, IsOpen Ω →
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
      WeakGradientOn gMin GMin Ω ∧ LineGradientOn gMin GMin Ω)) ∧
  (∀ (μ : FiniteSource) (G : R3 → R3), MemLp G 2 ν →
    (∀ f : R3 → ℝ, ContDiff ℝ 1 f → HasCompactSupport f → SourcePair μ G f (∇ f)) →
    ∀ (W : R3 → ℝ) (F : R3 → R3), DecayingTest W F → SourcePair μ G W F) ∧
  (∀ (x : R3) (ε : ℝ), 0 < ε →
    IsProbabilityMeasure (shellMeasure x ε) ∧
    DecayingTest (shellPotential x ε) (shellGradient x ε) ∧
    Integrates ν (fun y => ‖shellGradient x ε y‖ ^ 2) (3 / ε) ∧
    (∀ (W : R3 → ℝ) (F : R3 → R3), DecayingTest W F →
      Integrable W (shellMeasure x ε) ∧
      Integrates ν (fun y => inner ℝ (shellGradient x ε y) (F y))
        (3 * ∫ y, W y ∂shellMeasure x ε))) ∧
  (∀ (x z : R3) (ε : ℝ), 0 < ε → 2 * ε < ‖x - z‖ →
    Integrates (shellMeasure x ε) (shellPotential z ε) (coulombKernel x z)) ∧
  (∀ (f : R3 → ℝ), Continuous f → ∀ x : R3,
    Tendsto (fun ε => ∫ y, f y ∂shellMeasure x ε) (𝓝[>] 0) (𝓝 (f x)))

/-- Configuration-level overlap identity: Voronoi-max cell partition, regularized shell
identities at `SmallShells`, and the exact field-energy identity on distinct configurations. -/
def T2L5ConfigStatement : Prop :=
  ∀ {h : R3 → ℝ} {cap decay : ℝ}, TrialDensity h cap decay →
    ∀ {N : ℕ}, 0 < N → ∀ (X : Config N), Function.Injective X →
      (∀ i : Fin N, MeasurableSet (winnerCell h X i) ∧ X i ∈ winnerCell h X i) ∧
      Pairwise (fun i j : Fin N => Disjoint (winnerCell h X i) (winnerCell h X j)) ∧
      (⋃ i : Fin N, winnerCell h X i) = univ ∧
      (∀ ε : ℝ, SmallShells cap X ε →
        (∀ i : Fin N, Metric.closedBall (X i) ε ⊆ winnerCell h X i ∧
          regularWinner h X ε i = winnerCell h X i ∧
          Integrable (siteTrial h (X i)) (shellMeasure (X i) ε) ∧
          Integrable (raw.pot (raw.pool h)) (shellMeasure (X i) ε)) ∧
        (∀ y : R3, 0 ≤ regularMax h X ε y) ∧
        (∀ i : Fin N, ∀ y ∈ (winnerCell h X i)ᶜ,
          regularBranch h (X i) ε y = siteResidual h (X i) y ∧
          shellGradient (X i) ε y - ∇ (siteTrial h (X i)) y = siteResidualGradient h (X i) y) ∧
        DecayingTest (regularField h X ε) (regularFieldGradient h X ε) ∧
        DecayingTest (regularMax h X ε) (regularMaxGradient h X ε) ∧
        Integrable (fun y => raw.pool h y * regularMax h X ε y) ν ∧
        Integrates ν (fun y => ‖regularFieldGradient h X ε y - regularMaxGradient h X ε y‖ ^ 2)
          (6 * overlapRemainder h X) ∧
        let s := fun i : Fin N => ∫ y, siteTrial h (X i) y ∂shellMeasure (X i) ε
        (1 / 6) * (∫ y, ‖regularFieldGradient h X ε y‖ ^ 2 ∂ν) - (N : ℝ) / (2 * ε) =
          pairSum X - (∑ i : Fin N, ∫ y, raw.pot (raw.pool h) y ∂shellMeasure (X i) ε) +
            raw.energy (raw.pool h) ∧
        Integrates ν (fun y => inner ℝ (regularFieldGradient h X ε y) (regularMaxGradient h X ε y))
          (3 * ((N : ℝ) / ε - (∑ i : Fin N, s i) - ∫ y, raw.pool h y * regularMax h X ε y ∂ν)) ∧
        (1 / 6) * (∫ y, ‖regularMaxGradient h X ε y‖ ^ 2 ∂ν) =
          (N : ℝ) / (2 * ε) - (∑ i : Fin N, s i) +
            (1 / 6) * (∑ i : Fin N, ∫ y, ‖∇ (siteTrial h (X i)) y‖ ^ 2 ∂ν) -
            (1 / 6) * (∑ i : Fin N, ∫ y in (winnerCell h X i)ᶜ,
              ‖siteResidualGradient h (X i) y‖ ^ 2 ∂ν)) ∧
      (∀ i : Fin N,
        Integrable (fun y => raw.pool h y * siteResidual h (X i) y) ν ∧
        Integrable (losingDensity h X i) (Measure.restrict ν (winnerCell h X i)ᶜ) ∧
        Integrable (fun y => raw.pool h y * siteResidual h (X i) y)
          (Measure.restrict ν (winnerCell h X i)ᶜ) ∧
        Integrable (fun y => ‖siteResidualGradient h (X i) y‖ ^ 2)
          (Measure.restrict ν (winnerCell h X i)ᶜ)) ∧
      Integrable (fun y => ‖remainderField h X y‖ ^ 2) ν ∧
      0 ≤ overlapLoss h X ∧ 0 ≤ overlapRemainder h X ∧
      (1 / 6) * (∑ i : Fin N, ∫ y in (winnerCell h X i)ᶜ,
        ‖siteResidualGradient h (X i) y‖ ^ 2 ∂ν) ≤ overlapLoss h X ∧
      fieldEnergy h X = -(∑ i : Fin N, siteCost h (X i)) + overlapLoss h X + overlapRemainder h X

/-- Law-level overlap identity (Eq. (6) of the Letter). -/
def T2L5Statement : Prop :=
  ∀ {N : ℕ} {h : R3 → ℝ} {P : Measure (Config N)} {cap decay : ℝ},
    0 < N → PositiveDensity h cap decay → RawState P h →
    raw.energy h - pairEnergy P =
      twoSidedCost h - meanOverlap h P - ∫ X, overlapRemainder h X ∂P ∧
    0 ≤ ∫ X, overlapRemainder h X ∂P ∧
    0 ≤ meanOverlap h P ∧
    Measurable (fun X : Config N => overlapLoss h X) ∧
    Measurable (fun X : Config N => overlapRemainder h X) ∧
    Integrable (overlapLoss h) P ∧ Integrable (overlapRemainder h) P ∧
    Integrable (fieldEnergy h) P ∧
    Integrates P (fun X => ∑ i : Fin N, siteCost h (X i))
      (bulkSelfEnergy h + ∫ y, raw.pool h y * raw.Q h y ∂ν)

/-- Every positive-particle raw many-body state with a `PositiveDensity` marginal belongs to
`TrialDensity`, with mass equal to `N ≥ 1`. -/
theorem trialDensity_of_rawState {N : ℕ} {P : Measure (Config N)} {h : R3 → ℝ}
    {cap decay : ℝ} (hN : 0 < N) (hh : PositiveDensity h cap decay) (hState : RawState P h) :
    TrialDensity h cap decay := by
  have : IsProbabilityMeasure P := hState.prob
  have hc3 : 0 < c ^ 3 := pow_pos c_pos 3
  have hc3_ne : c ^ 3 ≠ 0 := hc3.ne'
  have h_int_vol : Integrable h volume := by
    have h1 := hState.rho_integrable.const_mul (c ^ 3)⁻¹
    refine h1.congr (ae_of_all _ fun x => ?_)
    change (c ^ 3)⁻¹ * (c ^ 3 * h x) = h x
    exact inv_mul_cancel_left₀ hc3_ne (h x)
  have h_int_nu : Integrable h ν :=
    h_int_vol.smul_measure ENNReal.ofReal_ne_top
  have h_pow_vol : Integrable (fun x => h x ^ (4 / 3 : ℝ)) volume := by
    have hfac : 0 < (c ^ 3) ^ (4 / 3 : ℝ) := Real.rpow_pos_of_pos hc3 _
    have h1 := hState.rho_l43_integrable.const_mul ((c ^ 3) ^ (4 / 3 : ℝ))⁻¹
    refine h1.congr (ae_of_all _ fun x => ?_)
    change ((c ^ 3) ^ (4 / 3 : ℝ))⁻¹ * (c ^ 3 * h x) ^ (4 / 3 : ℝ) = h x ^ (4 / 3 : ℝ)
    rw [Real.mul_rpow hc3.le (hh.pos x).le]
    field_simp [hfac.ne']
  have h_pow_nu : Integrable (fun x => h x ^ (4 / 3 : ℝ)) ν :=
    h_pow_vol.smul_measure ENNReal.ofReal_ne_top
  have h_mass : raw.mass h = (N : ℝ) := by
    have h1 : Integrable (fun x => raw.dxDensity h x * (1 : ℝ)) volume := by
      simpa only [mul_one] using hState.rho_integrable
    have hm := hState.marginal_sum (fun _ => (1 : ℝ)) h1
    have hlhs : (∫ X : Config N, (∑ _i : Fin N, (1 : ℝ)) ∂P) = (N : ℝ) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hrhs : (∫ x : R3, raw.dxDensity h x * (1 : ℝ)) = raw.mass h := by
      change (∫ x : R3, c ^ 3 * h x * 1) =
        ∫ x : R3, h x ∂(ENNReal.ofReal (c ^ 3) • volume)
      rw [integral_smul_measure, ENNReal.toReal_ofReal hc3.le, smul_eq_mul, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x => by ring)
    rw [hlhs, hrhs] at hm
    exact hm.symm
  refine ⟨hh, h_int_nu, h_pow_nu, ?_⟩
  rw [h_mass]
  exact_mod_cast hN

end

end LiebOxford.Blueprint.T2
