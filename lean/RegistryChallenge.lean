-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section
noncomputable section

section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic

/-- Velocity space in both equations. -/
abbrev Vel := EuclideanSpace ℝ (Fin 3)

abbrev Direction := Metric.sphere (0 : Vel) 1

abbrev Density := Vel → ℝ

abbrev Path := ℝ → Density

abbrev Pair := Vel × Vel

abbrev Collision := Pair × Direction

abbrev Kernel := Vel → Direction → ℝ

def sphereLaw : Measure Direction :=
  let area := (volume : Measure Vel).toSphere
  (area univ)⁻¹ • area

def collisionLaw : Measure Collision := (volume : Measure Pair).prod sphereLaw

def angle (k : Vel) (σ : Direction) : ℝ := Real.arccos (inner ℝ k σ.val / ‖k‖)

def angularMoment (b : ℝ → ℝ) (p : ℝ) : ℝ≥0∞ :=
  ∫⁻ θ in Ioo (0:ℝ) Real.pi,
    ENNReal.ofReal (b θ * θ ^ p * Real.sin θ / 2)

def folded (b : ℝ → ℝ) (θ : ℝ) : ℝ :=
  if θ ≤ Real.pi / 2 then b θ + b (Real.pi - θ) else 0

def ComparableAngular (b : ℝ → ℝ) : Prop :=
  ∃ b₀ : ℝ → ℝ, ∃ C : ℝ, 1 ≤ C ∧
    AntitoneOn b₀ (Ioo 0 Real.pi) ∧ angularMoment b₀ 2 < ⊤ ∧
    ∀ θ ∈ Ioo 0 Real.pi, 0 ≤ b₀ θ ∧ b₀ θ / C ≤ b θ ∧ b θ ≤ C * b₀ θ

def Angular (b : ℝ → ℝ) : Prop :=
  Measurable b ∧ (∀ θ ∈ Ioo 0 Real.pi, 0 ≤ b θ) ∧
    (ComparableAngular b ∨ ComparableAngular (folded b))

/-- Take a nonnegative representative also at the two angular endpoints. -/
def power (γ : ℝ) (b : ℝ → ℝ) : Kernel := fun k σ => ‖k‖ ^ γ * max 0 (b (angle k σ))

def pairValue (f : Density) (c k : Vel) : ℝ :=
  f (c + (1/2 : ℝ) • k) * f (c - (1/2 : ℝ) • k)

def incoming (f : Density) (z : Collision) : ℝ := pairValue f z.1.1 z.1.2

def outgoing (f : Density) (z : Collision) : ℝ :=
  pairValue f z.1.1 (‖z.1.2‖ • z.2.val)

def rateAt (B : Kernel) (z : Collision) : ℝ := B z.1.2 z.2

def mass (f : Density) : ℝ := ∫ v, f v

def energy (f : Density) : ℝ := ∫ v, ‖v‖^2 * f v

def momentum (f : Density) : Vel := ∫ v, f v • v

def entropy (f : Density) : ℝ := ∫ v, f v * Real.log (f v)

def EntropyFinite (f : Density) : Prop := Integrable (fun v => f v * Real.log (f v))

def Admissible (f : Density) : Prop :=
  Measurable f ∧ (∀ v, 0 ≤ f v) ∧ Integrable f ∧ Integrable (fun v => ‖v‖^2 * f v)

def EnergyBound (f : Path) (T : ℝ) : Prop :=
  0 < T ∧ Measurable (Function.uncurry f) ∧
    (∀ t ∈ Icc 0 T, Admissible (f t)) ∧
    ∃ C : ℝ, ∀ t ∈ Icc 0 T, mass (f t) + energy (f t) ≤ C

def IsTest (φ : Density) : Prop := ContDiff ℝ ∞ φ ∧ HasCompactSupport φ

def pairTest (φ : Density) (c k : Vel) : ℝ :=
  φ (c + (1/2 : ℝ) • k) + φ (c - (1/2 : ℝ) • k)

def jump (φ : Density) (z : Collision) : ℝ :=
  pairTest φ z.1.1 (‖z.1.2‖ • z.2.val) - pairTest φ z.1.1 z.1.2

/-- The extended dissipation density. Exactly one zero costs infinity at a positive rate. -/
def diss (b x y : ℝ) : ℝ≥0∞ :=
  if b = 0 ∨ x = y then 0
  else if x = 0 ∨ y = 0 then ⊤
  else ENNReal.ofReal (b * (x - y) * Real.log (x/y))

def logMean (x y : ℝ) : ℝ :=
  if x = y then x else if x = 0 ∨ y = 0 then 0 else (x-y) / Real.log (x/y)

def quadratic (u w : ℝ) : ℝ≥0∞ :=
  if u = 0 then 0 else if w = 0 then ⊤ else ENNReal.ofReal (u^2 / w)

abbrev Flux := ℝ → Collision → ℝ

def naturalFlux (B : Kernel) (f : Path) : Flux := fun t z =>
  rateAt B z * (incoming (f t) z - outgoing (f t) z)

def productionB (B : Kernel) (f : Density) : ℝ≥0∞ :=
  (∫⁻ z, diss (rateAt B z) (incoming f z) (outgoing f z) ∂collisionLaw) / 4

def actionB (B : Kernel) (f : Density) (U : Collision → ℝ) : ℝ≥0∞ :=
  (∫⁻ z, quadratic (U z) (rateAt B z * logMean (incoming f z) (outgoing f z))
    ∂collisionLaw) / 4

def total (d : ℝ → ℝ≥0∞) (s t : ℝ) : ℝ≥0∞ := ∫⁻ τ in Ioc s t, d τ

def Balance (f : Path) (d : ℝ → ℝ≥0∞) (T : ℝ) : Prop :=
  (∀ t ∈ Icc 0 T, EntropyFinite (f t)) ∧
    ∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
      total d s t < ⊤ ∧ entropy (f t) + (total d s t).toReal = entropy (f s)

def ContinuityB (f : Path) (U : Flux) (T : ℝ) : Prop :=
  ∀ s t, 0 ≤ s → s < t → t ≤ T → ∀ φ, IsTest φ →
    Integrable (fun p : ℝ × Collision => U p.1 p.2 * jump φ p.2)
      ((volume.restrict (Ioc s t)).prod collisionLaw) ∧
    (∫ v, φ v * (f t v - f s v)) =
      (∫ τ in Ioc s t, ∫ z, U τ z * jump φ z ∂collisionLaw) / 4

def HSolB (B : Kernel) (f : Path) (T : ℝ) : Prop :=
  EnergyBound f T ∧ EntropyFinite (f 0) ∧ total (productionB B ∘ f) 0 T < ⊤ ∧
  ContinuityB f (naturalFlux B f) T

def CurveB (B : Kernel) (f : Path) (U : Flux) (T : ℝ) : Prop :=
  EnergyBound f T ∧ Measurable (Function.uncurry U) ∧
  total (fun t => actionB B (f t) (U t) ^ (1/2 : ℝ)) 0 T < ⊤ ∧ ContinuityB f U T

end Kinetic
end

section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic

abbrev VectorField := Pair → Vel

abbrev CurrentL := ℝ → VectorField

/-- Components of eᵢ × k. The coordinate derivative is eᵢ · (k × ∇). -/
def tangent (i : Fin 3) (k : Vel) : Vel :=
  if i = 0 then !₂[0, -k 2, k 1]
  else if i = 1 then !₂[k 2, 0, -k 0] else !₂[-k 1, k 0, 0]

def rotationD (φ : Pair → ℝ) (z : Pair) : Vel :=
  WithLp.toLp 2 fun i => fderiv ℝ φ z (0, tangent i z.2)

def offAxis : Set Pair := {z | z.2 ≠ 0}

/-- Distributional angular derivative of the pair density on k ≠ 0. -/
def AngularGradient (f : Density) (G : VectorField) : Prop :=
  LocallyIntegrableOn G offAxis ∧
  (∀ᵐ z : Pair, pairValue f z.1 z.2 = 0 → G z = 0) ∧
  ∀ φ : Pair → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ offAxis →
    ∀ i : Fin 3, (∫ z : Pair, G z i * φ z) =
      -(∫ z : Pair, pairValue f z.1 z.2 * rotationD φ z i)

def productionWith (γ : ℝ) (f : Density) (G : VectorField) : ℝ≥0∞ :=
  2 * ∫⁻ z : Pair, ENNReal.ofReal (‖z.2‖ ^ γ) *
    quadratic ‖G z‖ (pairValue f z.1 z.2)

/-- Undefined distributional gradients have infinite production. -/
def productionL (γ : ℝ) (f : Density) : ℝ≥0∞ := by
  classical
  exact if h : ∃ G, AngularGradient f G then productionWith γ f (Classical.choose h) else ⊤

def actionL (γ : ℝ) (f : Density) (U : VectorField) : ℝ≥0∞ :=
  2 * ∫⁻ z : Pair, ENNReal.ofReal (‖z.2‖ ^ (-γ)) *
    quadratic ‖U z‖ (pairValue f z.1 z.2)

def naturalL (γ : ℝ) (G : CurrentL) : CurrentL :=
  fun τ z => (-(‖z.2‖ ^ γ)) • G τ z

def testL (φ : Density) (z : Pair) : Vel := rotationD (Function.uncurry (pairTest φ)) z

def ContinuityL (f : Path) (V : CurrentL) (T : ℝ) : Prop :=
  ∀ s t, 0 ≤ s → s < t → t ≤ T → ∀ φ, IsTest φ →
    Integrable (fun p : ℝ × Pair => inner ℝ (V p.1 p.2) (testL φ p.2))
      ((volume.restrict (Ioc s t)).prod volume) ∧
    (∫ v, φ v * (f t v - f s v)) =
      2 * ∫ τ in Ioc s t, ∫ z : Pair, inner ℝ (V τ z) (testL φ z)

def CurveL (γ : ℝ) (f : Path) (V : CurrentL) (T : ℝ) : Prop :=
  EnergyBound f T ∧ Measurable (Function.uncurry V) ∧
  total (fun t => actionL γ (f t) (V t) ^ (1/2 : ℝ)) 0 T < ⊤ ∧ ContinuityL f V T

def HSolL (γ : ℝ) (f : Path) (T : ℝ) : Prop :=
  EnergyBound f T ∧ EntropyFinite (f 0) ∧ total (productionL γ ∘ f) 0 T < ⊤ ∧
  ∃ G : CurrentL, (∀ᵐ t ∂volume.restrict (Ioc 0 T), AngularGradient (f t) (G t)) ∧
    ContinuityL f (naturalL γ G) T

def HTheorem (T γ : ℝ) : Prop :=
  (∀ b, Angular b → ∀ f, HSolB (power γ b) f T →
    Balance f (productionB (power γ b) ∘ f) T) ∧
  (∀ f, HSolL γ f T → Balance f (productionL γ ∘ f) T)

end Kinetic
end

section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

/-- Positive part of the flux times the logarithmic drop, including infinite drops. -/
def logWork (u x y : ℝ) : ℝ≥0∞ :=
  if u = 0 ∨ x = y then 0
  else if y = 0 then if 0 < u then ⊤ else 0
  else if x = 0 then if u < 0 then ⊤ else 0
  else ENNReal.ofReal (u * Real.log (x/y))

end Kinetic
end

section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

def workL (f : Path) (V G : CurrentL) (s t : ℝ) : ℝ≥0∞ :=
  total (fun τ => 2 * ∫⁻ z : Pair, ENNReal.ofReal
    (inner ℝ (V τ z) (G τ z) / pairValue (f τ) z.1 z.2)) s t

def ChainIdentityL (f : Path) (V G : CurrentL) (T : ℝ) : Prop :=
  (∀ t ∈ Icc 0 T, EntropyFinite (f t)) ∧
  ∀ s t, 0 ≤ s → s < t → t ≤ T →
    workL f V G s t < ⊤ ∧ workL f (-V) G s t < ⊤ ∧
    entropy (f t) - entropy (f s) = (workL f V G s t).toReal - (workL f (-V) G s t).toReal

end Kinetic
end

section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

abbrev State (N : ℕ) := Fin N → Vel

abbrev Law (N : ℕ) := State N → ℝ

abbrev Ensemble := ∀ N : ℕ, ℝ → Law N

abbrev Rates := ℕ → Kernel

abbrev Distribution := Measure Vel

def maxwellian (m : ℝ) (u : Vel) (θ : ℝ) : Density :=
  fun v => m * (2 * Real.pi * θ) ^ (-3/2 : ℝ) * Real.exp (-‖v-u‖^2 / (2*θ))

def associated (f : Density) : Density :=
  let m := mass f
  let u := (m⁻¹) • momentum f
  maxwellian m u ((energy f / m - ‖u‖^2) / 3)

def ProbState (f : Density) : Prop := Admissible f ∧ mass f = 1 ∧ EntropyFinite f

def densityLaw (f : Density) : Distribution := volume.withDensity fun v => ENNReal.ofReal (f v)

def tensor (f : Density) (N : ℕ) : Law N := fun V => ∏ i, f (V i)

def empirical {N : ℕ} (V : State N) : Distribution :=
  (N : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (V i)

/-- Convergence against bounded continuous velocity tests. -/
def Narrow (μ : ℕ → Distribution) (ν : Distribution) : Prop :=
  ∀ φ : Vel → ℝ, Continuous φ → (∃ C, ∀ x, |φ x| ≤ C) →
    Tendsto (fun n => ∫ x, φ x ∂μ n) atTop (𝓝 (∫ x, φ x ∂ν))

def LawTest (Φ : Distribution → ℝ) : Prop :=
  (∃ C, ∀ m, |Φ m| ≤ C) ∧
  ∀ μ ν, (∀ n, IsProbabilityMeasure (μ n)) → IsProbabilityMeasure ν → Narrow μ ν →
    Tendsto (fun n => Φ (μ n)) atTop (𝓝 (Φ ν))

def microscopic {N : ℕ} (P : Law N) (Φ : Distribution → ℝ) : ℝ :=
  ∫ V : State N, P V * Φ (empirical V)

def stochasticTest {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (p : Ω → Density) (Φ : Distribution → ℝ) : ℝ :=
  ∫ ω, Φ (densityLaw (p ω)) ∂μ

def entropyN {N : ℕ} (P : Law N) : ℝ :=
  (∫ V, P V * Real.log (P V)) / N

def relativePoint (x y : ℝ) : ℝ≥0∞ :=
  if y = 0 then if x = 0 then 0 else ⊤
  else ENNReal.ofReal (y * InformationTheory.klFun (x/y))

def relativeN {N : ℕ} (P : Law N) (g : Density) : ℝ≥0∞ :=
  (∫⁻ V, relativePoint (P V) (tensor g N V)) / N

def jumpState {N : ℕ} (i j : Fin N) (V : State N) (σ : Direction) : State N :=
  let c := (1/2 : ℝ) • (V i + V j)
  let d := (‖V i - V j‖ / 2) • σ.val
  Function.update (Function.update V i (c+d)) j (c-d)

def generator {N : ℕ} (B : Kernel) (P : Law N) (V : State N) : ℝ :=
  (∑ i : Fin N, ∑ j : Fin N, if i < j then
    ∫ σ, B (V i - V j) σ * (P (jumpState i j V σ) - P V) ∂sphereLaw
    else 0) / ((N : ℝ) - 1)

def productionN {N : ℕ} (B : Kernel) (P : Law N) : ℝ≥0∞ :=
  if h : 2 ≤ N then
    let i : Fin N := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two h⟩
    let j : Fin N := ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two h⟩
    (∫⁻ V : State N, ∫⁻ σ, diss (B (V i - V j) σ) (P (jumpState i j V σ)) (P V)
      ∂sphereLaw) / 4
  else 0

def SymmetricProb {N : ℕ} (P : Law N) : Prop :=
  Measurable P ∧ (∀ V, 0 ≤ P V) ∧ Integrable P ∧ (∫ V, P V) = 1 ∧
  ∀ σ : Equiv.Perm (Fin N), ∀ᵐ V, P (V ∘ σ) = P V

def energyN {N : ℕ} (P : Law N) : ℝ :=
  (∫ V, (∑ i, ‖V i‖^2) * P V) / N

def Initial (f₀ : Density) (P : Ensemble) : Prop :=
  ProbState f₀ ∧
  (∀ N ≥ 2, SymmetricProb (P N 0) ∧
    Integrable (fun V => (∑ i, ‖V i‖^2) * P N 0 V) ∧
    Integrable (fun V => P N 0 V * Real.log (P N 0 V))) ∧
  (∀ Φ, LawTest Φ → Tendsto (fun N => microscopic (P N 0) Φ) atTop
    (𝓝 (Φ (densityLaw f₀)))) ∧
  Tendsto (fun N => energyN (P N 0)) atTop (𝓝 (energy f₀)) ∧
  Tendsto (fun N => entropyN (P N 0)) atTop (𝓝 (entropy f₀))

def MasterAt {N : ℕ} (B : Kernel) (P : ℝ → Law N) : Prop :=
  Measurable (Function.uncurry P) ∧
  ∀ t ≥ 0, SymmetricProb (P t) ∧
    (∀ᵐ V : State N, ∀ᵐ s ∂volume.restrict (Ioc 0 t), ∀ i j : Fin N, i < j →
      Integrable (fun σ => B (V i - V j) σ * (P s (jumpState i j V σ) - P s V)) sphereLaw) ∧
    ∀ᵐ V : State N, IntegrableOn (fun s => generator B (P s) V) (Ioc 0 t) ∧
      P t V - P 0 V = ∫ s in Ioc 0 t, generator B (P s) V

def Master (R : Rates) (P : Ensemble) : Prop :=
  ∀ N ≥ 2, MasterAt (R N) (P N)

def FiniteN {N : ℕ} (P : Law N) : Prop :=
  Integrable (fun V => (∑ i, ‖V i‖^2) * P V) ∧
  Integrable (fun V => P V * Real.log (P V))

def ApproxEvolution {N : ℕ} (R : ℝ≥0∞ → Kernel) (P : ℝ → Law N) : Prop :=
  (∀ t ≥ 0, SymmetricProb (P t)) ∧
  ∃ U : ℝ → ℝ → Law N,
    (∀ r > 0, U r 0 =ᵐ[volume] P 0 ∧ MasterAt (R (ENNReal.ofReal r)) (U r)) ∧
    ∀ t ≥ 0, Tendsto (fun r => ∫ V, |U r t V - P t V|) atTop (𝓝 0)

def Evolution (R : ℝ≥0∞ → Kernel) (n : ℕ → ℝ≥0∞) (P : Ensemble) : Prop :=
  ∀ N ≥ 2, if n N = ⊤ then ApproxEvolution R (P N) else MasterAt (R (n N)) (P N)

def Levels (n : ℕ → ℝ≥0∞) : Prop :=
  (∀ N ≥ 2, 0 < n N) ∧ Tendsto n atTop (𝓝 ⊤)

def cutoff (γ : ℝ) (b : ℝ → ℝ) (r : ℝ≥0∞) : Kernel :=
  if r = ⊤ then power γ b else
    fun k σ => min (‖k‖ ^ γ) r.toReal * min (max 0 (b (angle k σ))) r.toReal

def hardCut (γ : ℝ) (b : ℝ → ℝ) (r : ℝ≥0∞) : Kernel :=
  if r = ⊤ then power γ b else
    fun k σ => ‖k‖ ^ γ * min (max 0 (b (angle k σ))) r.toReal

def grazes (b : ℕ → ℝ → ℝ) : Prop :=
  (∀ n, Measurable (b n) ∧ ∀ θ, 0 ≤ b n θ) ∧
  Tendsto (fun n => angularMoment (b n) 2) atTop (𝓝 16) ∧
  ∀ θ₀ > (0 : ℝ), Tendsto (fun n => ∫⁻ θ in Ioo θ₀ Real.pi,
    ENNReal.ofReal (b n θ * Real.sin θ / 2)) atTop (𝓝 0)

def marginal {N : ℕ} (j : ℕ) (P : Law N) : Measure (State j) :=
  if h : j ≤ N then
    Measure.map (fun V : State N => fun i : Fin j => V (Fin.castLE h i))
      (volume.withDensity (fun V => ENNReal.ofReal (P V))) else 0

def marginalDist {N : ℕ} (j : ℕ) (P : Law N) (g : Density) : ℝ :=
  ∫ W : State j, |((marginal j P).rnDeriv volume W).toReal - tensor g j W|

end Kinetic
end

section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

abbrev SolClass := Path → Prop

abbrev Dissipation := Density → ℝ≥0∞

def fromData (f₀ : Density) (f : Path) : Prop := f 0 =ᵐ[volume] f₀

def globalB (B : Kernel) (f₀ : Density) : SolClass := fun f =>
  fromData f₀ f ∧ ∀ T > 0, HSolB B f T

def globalL (γ : ℝ) (f₀ : Density) : SolClass := fun f =>
  fromData f₀ f ∧ ∀ T > 0, HSolL γ f T

def conservativeWeak (B : Kernel) (f₀ : Density) : SolClass := fun f =>
  fromData f₀ f ∧ Measurable (Function.uncurry f) ∧
  (∀ t ≥ 0, Admissible (f t) ∧ mass (f t) = 1 ∧
    momentum (f t) = momentum f₀ ∧ energy (f t) = energy f₀) ∧
  (∀ φ : Vel → ℝ, Continuous φ → (∃ C, ∀ x, |φ x| ≤ C) →
    ContinuousOn (fun t => ∫ v, φ v * f t v) (Ici 0)) ∧
  ∀ T > 0, ContinuityB f (naturalFlux B f) T

def hardIntegrand (B : Kernel) (g : Density) (v : Vel) (p : Vel × Direction) : ℝ :=
  let k := v - p.1
  let c := (1 / 2 : ℝ) • (v + p.1)
  B k p.2 * (pairValue g c (‖k‖ • p.2.val) - g v * g p.1)

def hardQ (B : Kernel) (g : Density) (v : Vel) : ℝ :=
  ∫ p, hardIntegrand B g v p ∂(volume.prod sphereLaw)

def conservative (B : Kernel) (f₀ : Density) : SolClass := fun f =>
  fromData f₀ f ∧ Measurable (Function.uncurry f) ∧
  (∀ t ≥ 0, Admissible (f t) ∧ mass (f t) = 1 ∧ energy (f t) ≤ energy f₀ ∧
    (∀ᵐ v, Integrable (hardIntegrand B (f t) v) (volume.prod sphereLaw)) ∧
    Tendsto (fun s => ∫ v, |f s v - f t v|) (𝓝[Ici 0] t) (𝓝 0)) ∧
  ∀ t ≥ 0, ∀ᵐ v, IntegrableOn (fun s => hardQ B (f s) v) (Ioc 0 t) ∧
    f t v - f 0 v = ∫ s in Ioc 0 t, hardQ B (f s) v

def noncutoff (γ : ℝ) (b : ℝ → ℝ) (f₀ : Density) : SolClass := fun f =>
  conservativeWeak (power γ b) f₀ f ∧
  (∀ T > 0, Balance f (productionB (power γ b) ∘ f) T) ∧
  (0 < γ → ∀ q : ℕ, ∀ s t, 0 < s → s < t →
    (∫⁻ τ in Ioc s t, ∫⁻ v, ENNReal.ofReal (‖v‖^q * f τ v)) < ⊤)

def timeSet (T : ℝ≥0∞) : Set ℝ := {t | 0 ≤ t ∧ ENNReal.ofReal t ≤ T}

def UniqueThrough (S : SolClass) (T : ℝ≥0∞) : Prop :=
  ∀ f, S f → ∀ g, S g → ∀ t ∈ timeSet T, f t =ᵐ[volume] g t

def Chaos (P : Ensemble) (f : Path) (T : ℝ≥0∞) : Prop :=
  (∀ N ≥ 2, ∀ t ∈ timeSet T, FiniteN (P N t)) ∧
  (∀ t ∈ timeSet T, EntropyFinite (f t)) ∧
  (∀ j : ℕ, 0 < j → ∀ N ≥ j, 2 ≤ N → ∀ t ∈ timeSet T,
    marginal j (P N t) ≪ volume ∧ Integrable (fun W =>
      |((marginal j (P N t)).rnDeriv volume W).toReal - tensor (f t) j W|)) ∧
  ∀ j : ℕ, 0 < j → TendstoUniformlyOn
    (fun N t => |entropyN (P N t) - entropy (f t)| + marginalDist j (P N t) (f t))
    (fun _ => 0) atTop (timeSet T)

def Propagates (S : SolClass) (P : Ensemble) : Prop :=
  ∀ T : ℝ≥0∞, 0 < T → UniqueThrough S T → ∀ f, S f → Chaos P f T

/-- Real representatives are used only outside the null sets of infinite production. -/
def ProductionLimit (P : Ensemble) (R : Rates) (p : ℕ → ℕ) (d : ℝ → ℝ≥0∞) : Prop :=
  AEMeasurable d (volume.restrict (Ici 0)) ∧
  (∀ᶠ n in atTop, AEMeasurable (fun t => productionN (R (p n)) (P (p n) t))
    (volume.restrict (Ici 0))) ∧
  (∫⁻ t in Ici (0 : ℝ), d t) < ⊤ ∧
  (∀ᶠ n in atTop, (∫⁻ t in Ici (0 : ℝ), productionN (R (p n)) (P (p n) t)) < ⊤) ∧
  Tendsto (fun n => ∫⁻ t in Ici (0 : ℝ),
    ENNReal.ofReal |(productionN (R (p n)) (P (p n) t)).toReal - (d t).toReal|)
    atTop (𝓝 0)

def RandomLimit (S : SolClass) (D : Dissipation) (R : Rates) (P : Ensemble)
    (p : ℕ → ℕ) : Prop :=
  ∃ (Ω : Type) (_m : MeasurableSpace Ω) (μ : Measure Ω) (f : Ω → Path),
    IsProbabilityMeasure μ ∧ (∀ᵐ ω ∂μ, S (f ω)) ∧
    Measurable (fun q : Ω × ℝ × Vel => f q.1 q.2.1 q.2.2) ∧
    (∀ N ≥ 2, ∀ t ≥ 0, FiniteN (P N t)) ∧
    (∀ t ≥ 0, (∀ᵐ ω ∂μ, EntropyFinite (f ω t)) ∧
      AEMeasurable (fun ω => D (f ω t)) μ ∧ Integrable (fun ω => entropy (f ω t)) μ ∧ ∀ Φ, LawTest Φ →
      Integrable (fun ω => Φ (densityLaw (f ω t))) μ ∧
      Tendsto (fun n => microscopic (P (p n) t) Φ) atTop
        (𝓝 (stochasticTest μ (fun ω => f ω t) Φ))) ∧
    TendstoUniformlyOn (fun n t => entropyN (P (p n) t))
      (fun t => ∫ ω, entropy (f ω t) ∂μ) atTop (Ici 0) ∧
    ProductionLimit P R p (fun t => ∫⁻ ω, D (f ω t) ∂μ)

def NoLoss (S : SolClass) (D : Dissipation) (R : Rates) (P : Ensemble) : Prop :=
  ∀ N : ℕ → ℕ, Tendsto N atTop atTop → ∃ p : ℕ → ℕ, StrictMono p ∧
    RandomLimit S D R P (N ∘ p)

def Near (f₀ : Density) (P : Ensemble) (N : ℕ) (t ε : ℝ) : Prop :=
  relativeN (P N t) (associated f₀) ≤ ENNReal.ofReal ε ∧
    ∀ j ≤ N, marginalDist j (P N t) (associated f₀) ≤ 2 * Real.sqrt (j * ε)

def Truncation (n : ℕ → ℝ) : Prop := (∀ i ≥ 2, 0 < n i) ∧ Tendsto n atTop atTop

def Soft (γ : ℝ) (b : ℝ → ℝ) (f₀ : Density) : Prop :=
  -4 ≤ γ ∧ γ < 0 ∧ Angular b ∧ 0 < angularMoment b 2 ∧ ProbState f₀

/-- The cutoff thresholds may depend on the initial sequence, but the time may not. -/
def Relaxes (R : ℝ≥0∞ → Kernel) (f₀ : Density) : Prop :=
  ∀ ε > 0, ∃ T ≥ (0:ℝ), ∀ A : ∀ N, Law N,
    ∃ N₀ : ℕ, ∃ r₀ : ℝ, ∀ P n, Initial f₀ P → (∀ N, P N 0 = A N) →
      Levels n → Evolution R n P →
        ∀ N ≥ N₀, ENNReal.ofReal r₀ ≤ n N → ∀ t ≥ T, Near f₀ P N t ε

def FixedRelaxation (R : Rates) (f₀ : Density) (T ε : ℝ) : Prop :=
  ∀ P, Initial f₀ P → Master R P →
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ t ≥ T, relativeN (P N t) (associated f₀) ≤ ENNReal.ofReal ε

def SoftLimit : Prop :=
  ∀ γ b f₀, Soft γ b f₀ → ∀ n, Levels n → ∀ P, Initial f₀ P →
    Evolution (cutoff γ b) n P →
    NoLoss (globalB (power γ b) f₀) (productionB (power γ b)) (fun N => cutoff γ b (n N)) P

def SoftChaos : Prop :=
  ∀ γ b f₀, Soft γ b f₀ → ∀ n, Levels n → ∀ P, Initial f₀ P →
    Evolution (cutoff γ b) n P → Propagates (globalB (power γ b) f₀) P

def SoftRelaxation : Prop := ∀ γ b f₀, Soft γ b f₀ → Relaxes (cutoff γ b) f₀

def GrazingParticles : Prop :=
  ∀ γ : ℝ, -4 ≤ γ → γ < 0 → ∀ f₀, ProbState f₀ →
  ∀ ε > 0, ∃ T ≥ (0 : ℝ), ∀ n, Truncation n → ∀ b, grazes b →
  (∀ N, ∃ C, ∀ θ, b N θ ≤ C) →
  let R : Rates := fun N k σ => min (‖k‖ ^ γ) (n N) * b N (angle k σ)
  ∀ P, Initial f₀ P → Master R P →
    NoLoss (globalL γ f₀) (productionL γ) R P ∧ Propagates (globalL γ f₀) P ∧
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ t ≥ T, Near f₀ P N t ε

end Kinetic
end

section
namespace Matter
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

abbrev V := EuclideanSpace ℝ (Fin 3)

abbrev Gas := V → ℝ

abbrev Flow := ℝ → Gas

abbrev Direction := ↥(Metric.sphere (0 : V) 1)

abbrev Kernel := V → V → Direction → ℝ

def angular : Measure Direction :=
  let area := (volume : Measure V).toSphere
  (area univ)⁻¹ • area

def left (v w : V) (σ : Direction) : V := (2:ℝ)⁻¹ • (v + w + ‖v - w‖ • σ.val)

def right (v w : V) (σ : Direction) : V := (2:ℝ)⁻¹ • (v + w - ‖v - w‖ • σ.val)

def power (γ : ℝ) : Kernel := fun v w _ => ‖v - w‖ ^ γ

def collision (B : Kernel) (g : Gas) (gain : Bool) (v : V) : ℝ≥0∞ :=
  ∫⁻ w : V, ∫⁻ σ : Direction, ENNReal.ofReal
    (B v w σ * if gain then g (left v w σ) * g (right v w σ) else g v * g w) ∂angular

def Q (B : Kernel) (g : Gas) (v : V) : ℝ :=
  (collision B g true v).toReal - (collision B g false v).toReal

/-- The two exceptional zero cases are handled before taking the logarithm. -/
def diss (x y : ℝ) : ℝ≥0∞ :=
  if x = y then 0 else if x = 0 ∨ y = 0 then ⊤
  else ENNReal.ofReal ((y - x) * Real.log (y / x))

def dissipation (B : Kernel) (g : Gas) : ℝ≥0∞ :=
  (∫⁻ v : V, ∫⁻ w : V, ∫⁻ σ : Direction, ENNReal.ofReal (B v w σ) *
    diss (g v * g w) (g (left v w σ) * g (right v w σ)) ∂angular) / 4

def production (B : Kernel) (f : Flow) (s t : ℝ) : ℝ≥0∞ :=
  ∫⁻ u in Icc s t, dissipation B (f u)

def mass (g : Gas) : ℝ := ∫ v, g v

def radial (g : Gas) : Prop :=
  ∃ h : ℝ → ℝ, ∀ᵐ v : V, g v = h ‖v‖

/-- Only admissible renormalizations are tested. -/
def Allowed (β : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 β ∧ ∃ C : ℝ, ∀ s : ℝ, 0 ≤ s → (1+s) * |deriv β s| ≤ C

/-- The extended-valued rate must be finite almost everywhere before conversion. -/
def LocalRate {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    (μ : Measure X) (S : Set X) (q : X → ℝ≥0∞) (g : X → ℝ) : Prop :=
  (∀ᵐ p ∂μ.restrict S, q p ≠ ⊤) ∧
  LocallyIntegrableOn (fun p => (q p).toReal / (1 + g p)) S μ

def HomTest (I : Set ℝ) (φ : ℝ × V → ℝ) : Prop :=
  ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ interior I ×ˢ (univ : Set V)

def HomEquation (B : Kernel) (I : Set ℝ) (f : Flow) : Prop :=
  ∀ β, Allowed β → ∀ φ, HomTest I φ →
    (∫ p : ℝ × V in I ×ˢ univ,
       β (f p.1 p.2) * deriv (fun s => φ (s, p.2)) p.1 +
       deriv β (f p.1 p.2) * Q B (f p.1) p.2 * φ p) = 0

/-- A density representative at each time. No moment or entropy assumption. -/
structure HomSolution (B : Kernel) (I : Set ℝ) (f : Flow) : Prop where
  measurable : AEStronglyMeasurable (Function.uncurry f) (volume.restrict (I ×ˢ univ))
  nonneg : ∀ t ∈ I, ∀ᵐ v, 0 ≤ f t v
  integrable : ∀ t ∈ I, Integrable (f t)
  continuous : ∀ t ∈ I, Tendsto (fun s => ∫ v, |f s v - f t v|) (𝓝[I] t) (𝓝 0)
  rates : ∀ b, LocalRate volume (I ×ˢ univ)
    (fun p : ℝ × V => collision B (f p.1) b p.2) (Function.uncurry f)
  equation : HomEquation B I f

def MassConservation : Prop :=
  ∀ (γ T : ℝ) (f : Flow), -2 < γ → γ < 0 → 0 ≤ T →
    HomSolution (power γ) (Icc 0 T) f → (∀ t ∈ Icc 0 T, radial (f t)) →
    production (power γ) f 0 T ≠ ⊤ →
    ∀ t ∈ Icc 0 T, mass (f t) = mass (f 0)

end Matter
end

section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

inductive Dynamics
  | boltzmann (b : ℝ → ℝ)
  | landau

def Admits : Dynamics → Prop
  | .boltzmann b => Angular b
  | .landau => True

def Active : Dynamics → Prop
  | .boltzmann b => Angular b ∧ 0 < angularMoment b 2
  | .landau => True

def Sol (γ : ℝ) : Dynamics → Path → ℝ → Prop
  | .boltzmann b => HSolB (power γ b)
  | .landau => HSolL γ

def prodD (γ : ℝ) : Dynamics → Dissipation
  | .boltzmann b => productionB (power γ b)
  | .landau => productionL γ

def Global (γ : ℝ) (K : Dynamics) (f : Path) : Prop :=
  ∀ T > 0, Sol γ K f T

def SameMoments (f g : Density) : Prop :=
  mass f = mass g ∧ momentum f = momentum g ∧ energy f = energy g

def Conserves (γ : ℝ) (K : Dynamics) (T : ℝ) : Prop :=
  ∀ f, Sol γ K f T → ∀ t ∈ Icc 0 T, SameMoments (f t) (f 0)

def L1error (f g : Density) (weighted : Bool) : ℝ :=
  ∫ v, (if weighted then 1 + ‖v‖^2 else 1) * |f v - g v|

def WeakLimit (u : ℕ → Density) (g : Density) : Prop :=
  Narrow (fun n => densityLaw (u n)) (densityLaw g)

def InitialLimit (u : ℕ → Path) (g : Density) : Prop :=
  Admissible g ∧ EntropyFinite g ∧ WeakLimit (fun n => u n 0) g ∧
  BddAbove (range fun n => energy (u n 0)) ∧
  Tendsto (fun n => entropy (u n 0)) atTop (𝓝 (entropy g))

def StrongLimit (u : ℕ → Path) (f : Path) (D : ℕ → Dissipation) (d : Dissipation)
    (I : Set ℝ) (weighted : Bool) : Prop :=
  TendstoUniformlyOn (fun n t => L1error (u n t) (f t) weighted +
    |entropy (u n t) - entropy (f t)|) (fun _ => 0) atTop I ∧
  (∫⁻ t in I, d (f t)) < ⊤ ∧
  (∀ n, (∫⁻ t in I, D n (u n t)) < ⊤) ∧
  Tendsto (fun n => ∫⁻ t in I,
    ENNReal.ofReal |(D n (u n t)).toReal - (d (f t)).toReal|) atTop (𝓝 0)

def Stability (γ : ℝ) (K : Dynamics) (T : ℝ) : Prop :=
  ∀ u g, InitialLimit u g → (∀ n, Sol γ K (u n) T) →
    ∃ f, Sol γ K f T ∧ fromData g f ∧
    (∃ p : ℕ → ℕ, StrictMono p ∧
      StrongLimit (u ∘ p) f (fun _ => prodD γ K) (prodD γ K) (Icc 0 T) false) ∧
    ((∀ t ∈ Icc 0 T, ∃ ν, Narrow (fun n => densityLaw (u n t)) ν) →
      StrongLimit u f (fun _ => prodD γ K) (prodD γ K) (Icc 0 T) false)

def InequalityH (f : Path) (D : Dissipation) (T : ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, EntropyFinite (f t) ∧ total (D ∘ f) 0 t < ⊤ ∧
    entropy (f t) + (total (D ∘ f) 0 t).toReal ≤ entropy (f 0)

def GrazingStability (γ T : ℝ) : Prop :=
  ∀ b, grazes b → ∀ u g, InitialLimit u g →
    (∀ n, HSolB (power γ (b n)) (u n) T ∧
      InequalityH (u n) (productionB (power γ (b n))) T) →
    ∃ p : ℕ → ℕ, StrictMono p ∧ ∃ f, HSolL γ f T ∧ fromData g f ∧
      StrongLimit (u ∘ p) f (fun n => productionB (power γ (b (p n))))
        (productionL γ) (Icc 0 T) false

def IsMaxwellian (g : Density) : Prop :=
  ∃ m > (0:ℝ), ∃ u, ∃ θ > (0:ℝ), g =ᵐ[volume] maxwellian m u θ

def SteadyStates (γ : ℝ) (K : Dynamics) (T : ℝ) : Prop :=
  ∀ g, Sol γ K (fun _ => g) T → g =ᵐ[volume] 0 ∨ IsMaxwellian g

def Equilibrates (γ : ℝ) (K : Dynamics) : Prop :=
  ∀ f, Global γ K f → 0 < mass (f 0) →
    let M := associated (f 0)
    AntitoneOn (fun t => entropy (f t)) (Ici 0) ∧
    Tendsto (fun t => entropy (f t)) atTop (𝓝 (entropy M)) ∧
    Tendsto (fun t => L1error (f t) M true) atTop (𝓝 0)

def CompactAllTimes (γ : ℝ) : Prop :=
  ∀ (u : ℕ → Path) g, InitialLimit u g → 0 < mass g →
    Tendsto (fun n => energy (u n 0)) atTop (𝓝 (energy g)) →
    ∀ (K : Dynamics) (Kₙ : ℕ → Dynamics),
    ((Active K ∧ ∀ n, Kₙ n = K) ∨
      (K = .landau ∧ ∃ b, grazes b ∧ ∀ n, Kₙ n = .boltzmann (b n) ∧
        ∀ T > 0, InequalityH (u n) (prodD γ (Kₙ n)) T)) →
    (∀ n, Global γ (Kₙ n) (u n)) →
    ∃ p : ℕ → ℕ, StrictMono p ∧ ∃ f, Global γ K f ∧ fromData g f ∧
      StrongLimit (u ∘ p) f (fun n => prodD γ (Kₙ (p n))) (prodD γ K) (Ici 0) true

def RadialData (γ T : ℝ) (f : Path) : Prop :=
  -2 < γ ∧ γ < 0 ∧ 0 < T ∧ Matter.HomSolution (Matter.power γ) (Icc 0 T) f ∧
  (∀ t ∈ Icc 0 T, Matter.radial (f t)) ∧ Matter.production (Matter.power γ) f 0 T ≠ ⊤ ∧
  Integrable (fun v => ‖v‖^2 * f 0 v) ∧ EntropyFinite (f 0)

def RadialConclusion (γ T : ℝ) (f : Path) : Prop :=
  (∀ t ∈ Icc 0 T, Integrable (fun v => ‖v‖^2 * f t v) ∧
    mass (f t) = mass (f 0) ∧ energy (f t) = energy (f 0)) ∧
  Balance f (productionB (power γ (fun _ => 1)) ∘ f) T

end Kinetic
end

section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

def Hard (γ : ℝ) (b : ℝ → ℝ) : Prop :=
  0 ≤ γ ∧ γ ≤ 1 ∧ Angular b ∧ 0 < angularMoment b 2 ∧ angularMoment b 0 < ⊤

def HasGaussianFloor (g : Density) : Prop :=
  ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ᵐ v : Vel, c * Real.exp (-C*‖v‖^2) ≤ g v

def PositiveContinuous (b : ℝ → ℝ) : Prop :=
  ContinuousOn b (Icc 0 Real.pi) ∧ ∀ θ ∈ Icc 0 Real.pi, 0 < b θ

def StrongRelative (P : Ensemble) (f : Path) (t₀ : ℝ) : Prop :=
  ∀ ε > (0:ℝ), ∀ᶠ N in atTop, ∀ t ≥ t₀,
    relativeN (P N t) (f t) ≤ ENNReal.ofReal ε

/-- A conservative solution exists, and the systems of particles converge to each conservative solution. (By Lemma 13.1
there is only one, and its energy is constant.) -/
def HardChaos : Prop :=
  ∀ γ b, Hard γ b → ∀ f₀ P, Initial f₀ P → Master (fun _ => power γ b) P →
  (∃ f, conservative (power γ b) f₀ f) ∧ ∀ f, conservative (power γ b) f₀ f →
    Chaos P f ⊤ ∧ ProductionLimit P (fun _ => power γ b) id (productionB (power γ b) ∘ f) ∧
    (PositiveContinuous b → (∀ t₀ > 0, StrongRelative P f t₀) ∧
      (HasGaussianFloor f₀ → StrongRelative P f 0))

def BoundedData (E H : ℝ) (f : Density) : Prop :=
  ProbState f ∧ energy f ≤ E ∧ entropy f ≤ H

def HardRelaxation : Prop :=
  ∀ γ b, Hard γ b →
    (∀ f₀, ProbState f₀ → ∀ ε > 0, ∃ T ≥ 0, FixedRelaxation (fun _ => power γ b) f₀ T ε) ∧
    (0 < γ → ∀ E H, ∀ ε > 0, ∃ T ≥ 0, ∀ f₀, BoundedData E H f₀ →
      FixedRelaxation (fun _ => power γ b) f₀ T ε)

def TwoSided (b : ℝ → ℝ) : Prop :=
  Measurable b ∧ ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ θ ∈ Ioo 0 Real.pi, c ≤ b θ ∧ b θ ≤ C

def ExponentialRelaxation : Prop :=
  ∀ γ : ℝ, 0 < γ → γ ≤ 1 → ∀ b, TwoSided b → ∀ E H,
  ∃ C > (0:ℝ), ∃ c > (0:ℝ), ∃ K > (0:ℝ), ∀ f₀, BoundedData E H f₀ →
    (∀ P, Initial f₀ P → Master (fun _ => power γ b) P →
      ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ (∀ N, 0 ≤ δ N) ∧ ∀ N ≥ 2, ∀ t ≥ 0,
        relativeN (P N t) (associated f₀) ≤ ENNReal.ofReal (C * Real.exp (-c*t) + δ N)) ∧
    ∀ ε > 0, FixedRelaxation (fun _ => power γ b) f₀
      (K * (1 + max 0 (Real.log (1/ε)))) ε

def WeakSingularity (b : ℝ → ℝ) : Prop :=
  ∃ κ : ℝ, 0 ≤ κ ∧ κ < 2 ∧ angularMoment b κ < ⊤

def HeydeckerKernel (b : ℝ → ℝ) : Prop :=
  ConvexOn ℝ (Ioo (-1:ℝ) 1) (fun x => b (Real.arccos x) * Real.sin (Real.arccos x)) ∧
  ∃ ν : ℝ, 0 < ν ∧ ν < 1 ∧ ∃ c > (0:ℝ),
    Tendsto (fun θ : ℝ => b θ * θ ^ (2 + ν)) (𝓝[>] 0) (𝓝 c)

def HighMoment (q : ℝ) (g : Density) : Prop := Integrable (fun v => ‖v‖ ^ q * g v)

def NoncutoffLimit : Prop :=
  ∀ γ : ℝ, 0 ≤ γ → γ ≤ 1 → ∀ b, Angular b → 0 < angularMoment b 2 →
    WeakSingularity b →
    (∀ f₀, ProbState f₀ → Relaxes (hardCut γ b) f₀) ∧
    (0 < γ → ∀ E H, ∀ ε > 0, ∃ T ≥ (0:ℝ), ∀ f₀, BoundedData E H f₀ →
      ∀ A : ∀ N, Law N, ∃ N₀ : ℕ, ∃ r₀ : ℝ, ∀ P n, Initial f₀ P →
        (∀ N, P N 0 = A N) → Levels n → Evolution (hardCut γ b) n P →
        ∀ N ≥ N₀, ENNReal.ofReal r₀ ≤ n N → ∀ t ≥ T, Near f₀ P N t ε) ∧
    ∃ q ≥ (2:ℝ), ∀ f₀ n P, Levels n → Initial f₀ P →
      Evolution (hardCut γ b) n P →
      let S := noncutoff γ b f₀
      NoLoss S (productionB (power γ b)) (fun N => hardCut γ b (n N)) P ∧
      Propagates S P ∧
      ((γ = 0 ∨ (0 < γ ∧ HeydeckerKernel b ∧ HighMoment q f₀)) →
        UniqueThrough S ⊤ ∧ ∀ f, S f → Chaos P f ⊤)

end Kinetic
end

section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

abbrev Covector := Vel →L[ℝ] ℝ

abbrev Hessian := Vel →L[ℝ] Covector

def WeakD (u : Density) (p : Vel → Covector) : Prop :=
  LocallyIntegrable u volume ∧ LocallyIntegrable p volume ∧
  ∀ h : Vel, ∀ φ, IsTest φ →
    (∫ v, p v h * φ v) = -(∫ v, u v * fderiv ℝ φ v h)

def WeakJet (u : Density) (p : Vel → Covector) (A : Vel → Hessian) : Prop :=
  WeakD u p ∧ ∀ h : Vel, WeakD (fun v => p v h) (fun v => A v h)

def component (i : Fin 3) (k : Vel) : Vel := tangent i k

/-- The Landau expression for X·X R + |X R|². -/
def landauTerm (p : Vel → Covector) (A : Vel → Hessian) (v w : Vel) : ℝ :=
  ∑ i : Fin 3, let d := component i (v - w)
               let a := component i d
               (A v d d + A w d d) / 4 + (p v a - p w a) / 2 +
                 ((p v d - p w d) / 2)^2

/-- Angular integration by excluding a shrinking cap. At fixed angle the first-order
tangential increment has mean zero. -/
def truncatedQ (γ : ℝ) (b : ℝ → ℝ) (ρ : Density) (v w : Vel) (n : ℕ) : ℝ :=
  let k := v-w
  let c := (1/2 : ℝ) • (v+w)
  ‖k‖ ^ γ * ∫ σ : Direction, if (1 / (n+1 : ℝ)) < angle k σ
    then b (angle k σ) * (Real.exp (jump ρ ((c,k),σ)) - 1) else 0 ∂sphereLaw

def CollisionValue (γ : ℝ) (K : Dynamics) (ρ : Density) (p : Vel → Covector)
    (A : Vel → Hessian) (v w : Vel) (q : ℝ) : Prop :=
  match K with
  | .boltzmann b =>
      (∀ n : ℕ, Integrable (fun σ : Direction =>
        if (1 / (n+1 : ℝ)) < angle (v-w) σ then b (angle (v-w) σ) *
          (Real.exp (jump ρ (((1/2 : ℝ) • (v+w), v-w), σ)) - 1) else 0) sphereLaw) ∧
      Tendsto (truncatedQ γ b ρ v w) atTop (𝓝 q)
  | .landau => q = 4 * ‖v - w‖ ^ γ * landauTerm p A v w

def ExactMaxwellian (M : Density) : Prop :=
  ∃ m > (0:ℝ), ∃ u, ∃ θ > (0:ℝ), M = maxwellian m u θ

/-- The same jointly measurable spatial derivatives enter both the distributional
identity and the equation at each fixed velocity. Exceptional times may depend on v. -/
def StrongEq (γ : ℝ) (K : Dynamics) (T : ℝ) (g ρ : Path)
    (p : ℝ → Vel → Covector) (A : ℝ → Vel → Hessian) : Prop :=
  Measurable (Function.uncurry ρ) ∧ Measurable (Function.uncurry p) ∧
  Measurable (Function.uncurry A) ∧ Measurable (Function.uncurry g) ∧
  (∀ t ∈ Icc 0 T, WeakJet (ρ t) (p t) (A t)) ∧
  ∀ v, AbsolutelyContinuousOnInterval (fun s => ρ s v) 0 T ∧
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∃ q : Vel → ℝ,
      (∀ᵐ w, CollisionValue γ K (ρ t) (p t) (A t) v w (q w)) ∧
      Integrable (fun w => q w * g t w) ∧
      HasDerivAt (fun s => ρ s v) (∫ w, q w * g t w) t

def Profile (g ρ : Path) (M : Density) (T : ℝ) : Prop :=
  (∀ t ∈ Icc 0 T, Measurable (g t) ∧ ∀ v, 0 < g t v) ∧
  ∀ t ∈ Icc 0 T, ∀ v, g t v = M v * Real.exp (ρ t v)

def Smooth (γ : ℝ) (K : Dynamics) (T : ℝ) (g : Path) (M : Density) (R : ℝ) : Prop :=
  ExactMaxwellian M ∧ ∃ ρ p A, Profile g ρ M T ∧ StrongEq γ K T g ρ p A ∧
    ∀ t ∈ Icc 0 T, ∀ᵐ v, |ρ t v| + ‖p t v‖ + ‖A t v‖ ≤ R

def rel (f g : Density) : ℝ≥0∞ := ∫⁻ v, relativePoint (f v) (g v)

def Controls (C T : ℝ) (f g : Path) : Prop :=
  ∀ t ∈ Icc 0 T, rel (f t) (g t) < ⊤ ∧
    (rel (f t) (g t)).toReal ≤ Real.exp (C*t) * (rel (f 0) (g 0)).toReal

def WeakStrong (γ : ℝ) (K : Dynamics) : Prop :=
  ∀ (M : Density) (R m : ℝ), ∃ C ≥ (0 : ℝ), ∀ T > 0, ∀ f g,
    Sol γ K f T → mass (f 0) = m → Smooth γ K T g M R →
    Controls C T f g ∧ (f 0 =ᵐ[volume] g 0 → ∀ t ∈ Icc 0 T, f t =ᵐ[volume] g t)

def MomentBound (f : Path) (T q R : ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, (∫⁻ v, ENNReal.ofReal (f t v * (1+‖v‖)^q)) ≤ ENNReal.ofReal R

def Growing (γ κ Q T : ℝ) (K : Dynamics) (M : Density) (R : ℝ) (g : Path) : Prop :=
  ∃ ρ p A, StrongEq γ K T g ρ p A ∧
    (∀ t ∈ Icc 0 T, ∀ᵐ v, ‖p t v‖ + ‖A t v‖ ≤ R * (1 + ‖v‖)^κ) ∧
    (∀ v, ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      |deriv (fun s => ρ s v) t| ≤ R * (1 + ‖v‖)^κ) ∧
    match K with
    | .boltzmann b => Measurable b ∧ (∀ θ, 0 ≤ b θ) ∧ angularMoment b 2 < ⊤ ∧
        ExactMaxwellian M ∧ Profile g ρ M T ∧ (∀ t ∈ Icc 0 T, ∀ v, |ρ t v| ≤ R)
    | .landau => Profile g ρ (fun _ => 1) T ∧ MomentBound g T Q R ∧
        ∀ t ∈ Icc 0 T, ∀ v, g t v ≤ R

def GrowingComparison (γ κ : ℝ) : Prop :=
  ∃ Q ≥ (0 : ℝ), ∀ K M R, ∃ C ≥ (0 : ℝ), ∀ T > 0, ∀ f g,
    Sol γ K f T → InequalityH f (prodD γ K) T → MomentBound f T Q R →
    Growing γ κ Q T K M R g → Controls C T f g

end Kinetic
end

section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

def OrderAtOrigin (b : ℝ → ℝ) (ν : ℝ) : Prop :=
  ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ θ ∈ Ioo 0 Real.pi,
    c * θ ^ (-2 - ν) ≤ b θ ∧ b θ ≤ C * θ ^ (-2 - ν)

def Trapped (f : Density) : Prop :=
  ∃ M, ExactMaxwellian M ∧ ∃ c > (0:ℝ), ∃ C > (0:ℝ),
    ∀ v, c * M v ≤ f v ∧ f v ≤ C * M v

def LocalHolder (g : Density) : Prop :=
  ContDiff ℝ 2 g ∧ ∃ α > (0:ℝ), ∃ N : ℕ, ∃ C > (0:ℝ),
    ∀ R ≥ (1:ℝ), ∀ v w : Vel, ‖v‖ ≤ R → ‖w‖ ≤ R →
      ‖iteratedFDeriv ℝ 2 g v - iteratedFDeriv ℝ 2 g w‖ ≤
        C * R^N * ‖v-w‖ ^ α

def BoundedJet (ρ : Density) : Prop :=
  ∃ p A, WeakJet ρ p A ∧ ∃ C : ℝ, ∀ᵐ v, |ρ v| + ‖p v‖ + ‖A v‖ ≤ C

abbrev ComplexVel := EuclideanSpace ℂ (Fin 3)

def HolomorphicStrip (ρ : Density) : Prop :=
  ∃ r > (0:ℝ), ∃ F : ComplexVel → ℂ,
    let U := {z : ComplexVel | ‖(WithLp.toLp 2 (fun i => (z i).im) : Vel)‖ < r}
    DifferentiableOn ℂ F U ∧ (∃ C : ℝ, ∀ z ∈ U, ‖F z‖ ≤ C) ∧
    ∀ v : Vel, F (WithLp.toLp 2 (fun i => (v i : ℂ))) = (ρ v : ℂ)

def ShortInitial (γ : ℝ) (b : ℝ → ℝ) (f : Density) : Prop :=
  ∃ M ρ, ExactMaxwellian M ∧ (∀ᵐ v, f v = M v * Real.exp (ρ v)) ∧
    ((-3 < γ ∧ angularMoment b 0 < ⊤ ∧ BoundedJet ρ) ∨
      (-4 < γ ∧ HolomorphicStrip ρ ∧
        ∃ κ : ℝ, 0 ≤ κ ∧ κ < 1 ∧ κ ≤ |γ| ∧ angularMoment b κ < ⊤))

def ChaosAt (S : SolClass) (P : Ensemble) (T : ℝ≥0∞) : Prop :=
  (∃ f, S f) ∧ ∀ f, S f → Chaos P f T

def XuData (γ ν q : ℝ) : Prop :=
  -1 < γ ∧ γ < 0 ∧ 0 < ν ∧ ν < 1 ∧ 0 < γ + ν ∧ 2 ≤ q ∧ γ^2 / (γ + ν) < q

/-- In the second part one time serves all systems of particles. -/
def CasesB : Prop :=
  ∀ γ b g, Soft γ b g →
    let S := globalB (power γ b) g
    (∀ ν q, XuData γ ν q → OrderAtOrigin b ν → HighMoment q g →
      ∀ n P, Levels n → Initial g P → Evolution (cutoff γ b) n P → ChaosAt S P ⊤) ∧
    (ShortInitial γ b g → ∃ T : ℝ, 0 < T ∧
      ∀ n P, Levels n → Initial g P → Evolution (cutoff γ b) n P → ChaosAt S P (ENNReal.ofReal T))

def CasesL : Prop :=
  ∀ γ : ℝ, -4 ≤ γ → γ < 0 → ∀ g n b P, Initial g P → Truncation n →
  grazes b → (∀ N, ∃ C, ∀ θ, b N θ ≤ C) →
  Master (fun N k σ => min (‖k‖ ^ γ) (n N) * b N (angle k σ)) P →
    (-1 < γ ∨ (-3 ≤ γ ∧ γ ≤ -2 ∧ (∀ v, 0 < g v) ∧ Trapped g ∧ LocalHolder (fun v => Real.log (g v)))) →
      ChaosAt (globalL γ g) P ⊤

/-- The forces `r^(-s)`: nothing is supposed on the initial state but a finite energy and entropy. -/
def CasesForce : Prop :=
  ∀ s : ℝ, 2 * Real.sqrt 5 - 1 < s → s < 5 → ∀ b g, Soft ((s-5)/(s-1)) b g → OrderAtOrigin b (2/(s-1)) →
    ∀ n P, Levels n → Initial g P → Evolution (cutoff ((s-5)/(s-1)) b) n P →
      ChaosAt (globalB (power ((s-5)/(s-1)) b) g) P ⊤

end Kinetic
end

section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

def workB (f : Path) (U : Flux) (s t : ℝ) : ℝ≥0∞ :=
  total (fun τ => (∫⁻ z, logWork (U τ z) (incoming (f τ) z) (outgoing (f τ) z)
    ∂collisionLaw) / 4) s t

def actionPath (B : Kernel) (f : Path) (U : Flux) : ℝ → ℝ≥0∞ :=
  fun t => actionB B (f t) (U t)

def ChainIdentity (f : Path) (U : Flux) (T : ℝ) : Prop :=
  (∀ t ∈ Icc 0 T, EntropyFinite (f t)) ∧
  ∀ s t, 0 ≤ s → s < t → t ≤ T →
    workB f U s t < ⊤ ∧ workB f (-U) s t < ⊤ ∧
    entropy (f t) - entropy (f s) = (workB f (-U) s t).toReal - (workB f U s t).toReal

def CrossFinite (B : Kernel) (f : Path) (U : Flux) (T : ℝ) : Prop :=
  total (fun t => (actionPath B f U t * productionB B (f t)) ^ (1/2 : ℝ)) 0 T < ⊤

def ChainRuleB (B : Kernel) (T : ℝ) : Prop :=
  ∀ f U, CurveB B f U T → CrossFinite B f U T →
    (∃ t ∈ Icc 0 T, EntropyFinite (f t)) → ChainIdentity f U T

end Kinetic
end

section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

/-- The lower entropy bound and its sharpness, with infinity represented by failure
of finiteness of the corresponding integral. -/
def Slope (f : Path) (T : ℝ) (D A : ℝ → ℝ≥0∞) (canonical : Prop) : Prop :=
  let good := EntropyFinite (f T) ∧ total D 0 T < ⊤ ∧ total A 0 T < ⊤
  let gap := entropy (f T) - entropy (f 0) +
    ((total D 0 T).toReal + (total A 0 T).toReal) / 2
  (good → 0 ≤ gap) ∧ (good ∧ gap = 0 ↔ total D 0 T < ⊤ ∧ canonical)

def CanonicalB (B : Kernel) (f : Path) (U : Flux) (T : ℝ) : Prop :=
  ∀ᵐ t ∂volume.restrict (Ioc 0 T), U t =ᵐ[collisionLaw] naturalFlux B f t

def SharpB (B : Kernel) (T : ℝ) : Prop :=
  ∀ f U, CurveB B f U T → EntropyFinite (f 0) →
    Slope f T (productionB B ∘ f) (actionPath B f U) (CanonicalB B f U T)

def DerivativeOnActive (γ : ℝ) (f : Path) (V G : CurrentL) (T : ℝ) : Prop :=
  ∀ᵐ t ∂volume.restrict (Ioc 0 T), actionL γ (f t) (V t) ≠ 0 → AngularGradient (f t) (G t)

def CanonicalL (γ : ℝ) (f : Path) (V : CurrentL) (T : ℝ) : Prop :=
  ∃ G : CurrentL, ∀ᵐ t ∂volume.restrict (Ioc 0 T),
    AngularGradient (f t) (G t) ∧ V t =ᵐ[volume] naturalL γ G t

def ChainRuleL (γ T : ℝ) : Prop :=
  ∀ f V, CurveL γ f V T →
    total (fun τ => (actionL γ (f τ) (V τ) * productionL γ (f τ)) ^ (1/2 : ℝ)) 0 T < ⊤ →
    (∃ t ∈ Icc 0 T, EntropyFinite (f t)) →
    ∀ G, DerivativeOnActive γ f V G T → ChainIdentityL f V G T

def SharpL (γ T : ℝ) : Prop :=
  ∀ f V, CurveL γ f V T → EntropyFinite (f 0) →
    Slope f T (productionL γ ∘ f) (fun t => actionL γ (f t) (V t)) (CanonicalL γ f V T)

def InBall (E : ℝ) (g : Density) : Prop := Admissible g ∧ mass g = 1 ∧ energy g ≤ E

def distB (B : Kernel) (E : ℝ) (x y : Density) : ℝ≥0∞ :=
  sInf {r | ∃ f U, CurveB B f U 1 ∧ (∀ t ∈ Icc 0 1, InBall E (f t)) ∧
    f 0 =ᵐ[volume] x ∧ f 1 =ᵐ[volume] y ∧
    r = total (fun t => actionB B (f t) (U t) ^ (1/2 : ℝ)) 0 1}

def MetricAC (B : Kernel) (E T : ℝ) (f : Path) : Prop :=
  ∃ m : ℝ → ℝ, IntegrableOn m (Icc 0 T) ∧ (∀ᵐ t ∂volume.restrict (Icc 0 T), 0 ≤ m t) ∧
    ∀ s t, 0 ≤ s → s < t → t ≤ T →
      distB B E (f s) (f t) ≤ ENNReal.ofReal (∫ τ in Ioc s t, m τ)

def IsSpeed (B : Kernel) (E T : ℝ) (f : Path) (v : ℝ → ℝ≥0∞) : Prop :=
  Measurable v ∧ ∀ᵐ t ∂volume.restrict (Ioc 0 T),
    Tendsto (fun s => distB B E (f s) (f t) / ENNReal.ofReal |s-t|) (𝓝[≠] t) (𝓝 (v t))

def Maximal (f : Path) (T : ℝ) (D v : ℝ → ℝ≥0∞) : Prop :=
  (∀ t ∈ Icc 0 T, EntropyFinite (f t)) ∧
  ∀ s t, 0 ≤ s → s < t → t ≤ T →
    total D s t < ⊤ ∧ total (fun r => (v r)^2) s t < ⊤ ∧
    entropy (f t) - entropy (f s) +
      ((total D s t).toReal + (total (fun r => (v r)^2) s t).toReal) / 2 ≤ 0

/-- A path in L¹ can have nonmeasurable choices of representatives. -/
def RepresentsSolB (B : Kernel) (f : Path) (T : ℝ) : Prop :=
  ∃ g, HSolB B g T ∧ ∀ t ∈ Icc 0 T, f t =ᵐ[volume] g t

def MetricTheorem (B : Kernel) (E T : ℝ) : Prop :=
  ∀ f : Path, (∀ t ∈ Icc 0 T, InBall E (f t)) → EntropyFinite (f 0) →
  let D := productionB B ∘ f
  (MetricAC B E T f → ∃ v, IsSpeed B E T f v ∧
    ∀ s t, 0 ≤ s → s < t → t ≤ T →
      let cost := total (fun τ => (D τ) ^ (1/2 : ℝ) * v τ) s t
      cost < ⊤ → (EntropyFinite (f s) ∨ EntropyFinite (f t)) →
        EntropyFinite (f s) ∧ EntropyFinite (f t) ∧
        |entropy (f t) - entropy (f s)| ≤ cost.toReal) ∧
  (RepresentsSolB B f T ↔ MetricAC B E T f ∧ ∃ v, IsSpeed B E T f v ∧ Maximal f T D v) ∧
  (RepresentsSolB B f T → ∀ v, IsSpeed B E T f v →
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), (v t)^2 = D t)

end Kinetic
end

section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

def thmMain : Prop := ∀ γ : ℝ, -4 ≤ γ → γ < 0 → ∀ T > 0, HTheorem T γ

def thmRelax : Prop := SoftRelaxation

def thmLimit : Prop := SoftLimit

def thmChaos : Prop := SoftChaos

def thmLandau : Prop := GrazingParticles

def thmHard : Prop := HardChaos ∧ HardRelaxation

def thmRate : Prop := ExponentialRelaxation

def thmNoCut : Prop := NoncutoffLimit

def corCases : Prop := (CasesB ∧ CasesForce) ∧ CasesL

def thmChain : Prop := ∀ γ : ℝ, -4 ≤ γ → γ < 0 → ∀ b, Angular b →
  ∀ T > 0, ChainRuleB (power γ b) T

def thmSlope : Prop := ∀ γ : ℝ, -4 ≤ γ → γ < 0 → ∀ b, Angular b →
  ∀ T > 0, SharpB (power γ b) T

def thmMetric : Prop := ∀ γ : ℝ, -4 ≤ γ → γ < 0 → ∀ b, Angular b →
  ∀ E > 0, ∀ T > 0, MetricTheorem (power γ b) E T

def thmLandauU : Prop := ∀ γ : ℝ, -4 ≤ γ → γ < 0 → ∀ T > 0,
  ChainRuleL γ T ∧ SharpL γ T

def FiniteAngle : Dynamics → Prop
  | .boltzmann b => Measurable b ∧ (∀ θ ∈ Ioo 0 Real.pi, 0 ≤ b θ) ∧ angularMoment b 2 < ⊤
  | .landau => True

def corCons : Prop := ∀ γ : ℝ, -4 ≤ γ → γ < 0 → ∀ K, FiniteAngle K →
  ∀ T > 0, Conserves γ K T

def corStability : Prop := ∀ γ : ℝ, -4 ≤ γ → γ < 0 → ∀ K, Admits K →
  ∀ T > 0, Stability γ K T

def corGrazing : Prop := ∀ γ : ℝ, -4 ≤ γ → γ < 0 → ∀ T > 0, GrazingStability γ T

def corSteady : Prop := ∀ γ : ℝ, -4 ≤ γ → γ < 0 → ∀ K, Active K →
  ∀ T > 0, SteadyStates γ K T

def corRadial : Prop := ∀ γ T f, RadialData γ T f → RadialConclusion γ T f

def thmEqui : Prop := ∀ γ : ℝ, -4 ≤ γ → γ < 0 → ∀ K, Active K → Equilibrates γ K

def corAllTimes : Prop := ∀ γ : ℝ, -4 ≤ γ → γ < 0 → CompactAllTimes γ

def thmUnique : Prop := ∀ γ : ℝ, -4 ≤ γ → γ < 0 → ∀ K, Admits K → WeakStrong γ K

def thmUniqueB : Prop := ∀ γ : ℝ, -4 ≤ γ → γ < 0 → ∀ κ ≥ 0, GrowingComparison γ κ

end Kinetic
end

section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic.Outside

/-- The mean change of a test function in the collisions of a particle with the velocity `v` with one of the
velocity `w`. The angular function `β` is the one with `B sin θ = |v-w|^γ β(θ)` for the surface measure of the sphere. -/
def collisionMean (γ : ℝ) (β : ℝ → ℝ) (φ : Vel → ℝ) (v w : Vel) : ℝ :=
  ∫ σ : Direction, ‖v-w‖ ^ γ * (4 * Real.pi * β (angle (v-w) σ) / Real.sin (angle (v-w) σ)) *
    (φ ((1/2:ℝ) • (v+w) + (‖v-w‖/2) • σ.val) - φ v) ∂sphereLaw

/-- The angular functions of the order `θ^(-1-ν)`, zero for angles from `π/2` on. -/
def ModerateAngle (ν : ℝ) (β : ℝ → ℝ) : Prop :=
  Measurable β ∧ (∃ c₀ > (0:ℝ), ∃ c₁ > c₀, ∀ θ ∈ Ioo 0 (Real.pi/2),
    c₀ * θ ^ (-1-ν) ≤ β θ ∧ β θ ≤ c₁ * θ ^ (-1-ν)) ∧ ∀ θ ∈ Icc (Real.pi/2) Real.pi, β θ = 0

/-- A measurable family of probability measures. -/
def MeasureFlow (μ : ℝ → Measure Vel) : Prop :=
  (∀ t ≥ 0, IsProbabilityMeasure (μ t)) ∧ ∀ A, MeasurableSet A → Measurable fun t => μ t A

/-- Weak solutions as in [Xu, Definition 1.1]: constant momentum and energy, tested with bounded Lipschitz functions. -/
def BoltzmannMeasureSolution (γ : ℝ) (β : ℝ → ℝ) (μ : ℝ → Measure Vel) : Prop :=
  MeasureFlow μ ∧
  (∀ t ≥ 0, Integrable (fun v => ‖v‖^2) (μ t) ∧ (∫ v, v ∂μ t) = (∫ v, v ∂μ 0) ∧
    (∫ v, ‖v‖^2 ∂μ t) = ∫ v, ‖v‖^2 ∂μ 0) ∧
  ∀ φ : Vel → ℝ, (∃ C, ∀ v, |φ v| ≤ C) → (∃ L, LipschitzWith L φ) → ∀ t ≥ 0,
    (∫ v, φ v ∂μ t) = (∫ v, φ v ∂μ 0) +
      ∫ s in Ioc 0 t, ∫ v, ∫ w, collisionMean γ β φ v w ∂μ s ∂μ s

/-- [Xu, Theorem 1.3], the uniqueness: L. Xu, Ann. Appl. Probab. 28 (2018), 1136-1189. -/
def XuUniqueness : Prop :=
  ∀ γ ν q : ℝ, ∀ β, -1 < γ → γ < 0 → 0 < ν → ν < 1 → 0 < γ + ν → 2 ≤ q → γ^2 / (γ + ν) < q →
    ModerateAngle ν β → ∀ g, ProbState g → HighMoment q g →
    ∀ μ μ', BoltzmannMeasureSolution γ β μ → BoltzmannMeasureSolution γ β μ' →
      μ 0 = densityLaw g → μ' 0 = densityLaw g → ∀ t ≥ 0, μ t = μ' t

/-- The unit vectors of the coordinates. -/
def axisVec (i : Fin 3) : Vel := EuclideanSpace.single i 1

/-- The generator of the Landau equation with the factor one half. -/
def landauMean (γ : ℝ) (φ : Vel → ℝ) (v w : Vel) : ℝ :=
  (1/2:ℝ) * (∑ k, ∑ l, ‖v-w‖ ^ (2+γ) * ((if k = l then 1 else 0) - (v-w) k * (v-w) l / ‖v-w‖^2) *
    fderiv ℝ (fderiv ℝ φ) v (axisVec k) (axisVec l)) +
  ∑ k, (-2 * ‖v-w‖ ^ γ * (v-w) k) * fderiv ℝ φ v (axisVec k)

/-- Twice continuously differentiable functions, bounded with their derivatives. -/
def BoundedTwice (φ : Vel → ℝ) : Prop :=
  ContDiff ℝ 2 φ ∧ ∃ C, ∀ v, |φ v| ≤ C ∧ ‖fderiv ℝ φ v‖ ≤ C ∧ ‖fderiv ℝ (fderiv ℝ φ) v‖ ≤ C

/-- Weak solutions as in [Fournier-Hauray, Definition 1.2] for `γ > -1`: locally bounded energy. -/
def LandauMeasureSolution (γ : ℝ) (μ : ℝ → Measure Vel) : Prop :=
  MeasureFlow μ ∧
  (∀ T : ℝ, ∃ C : ℝ, ∀ t ∈ Icc 0 T, Integrable (fun v => ‖v‖^2) (μ t) ∧ (∫ v, ‖v‖^2 ∂μ t) ≤ C) ∧
  ∀ φ, BoundedTwice φ → ∀ t ≥ 0,
    (∫ v, φ v ∂μ t) = (∫ v, φ v ∂μ 0) +
      ∫ s in Ioc 0 t, ∫ v, ∫ w, landauMean γ φ v w ∂μ s ∂μ s

/-- [Fournier-Hauray, Theorem 1.4(i)], the uniqueness: Ann. Probab. 44 (2016), 3581-3660. -/
def FournierHaurayUniqueness : Prop :=
  ∀ γ q : ℝ, -1 < γ → γ < 0 → γ^2 / (2+γ) < q → ∀ g, ProbState g → HighMoment q g →
    ∀ μ μ', LandauMeasureSolution γ μ → LandauMeasureSolution γ μ' →
      μ 0 = densityLaw g → μ' 0 = densityLaw g → ∀ t ≥ 0, μ t = μ' t

/-- The distributional angular derivative `R` of `√F` on `k ≠ 0`, for the product `F = f(v) f(w)`. -/
def RootGradient (f : Density) (R : VectorField) : Prop :=
  LocallyIntegrableOn R offAxis ∧
  ∀ φ : Pair → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ offAxis →
    ∀ i : Fin 3, (∫ z : Pair, R z i * φ z) = -(∫ z : Pair, Real.sqrt (pairValue f z.1 z.2) * rotationD φ z i)

/-- The entropy production, written with the angular derivative of `√F`. -/
def rootProduction (γ : ℝ) (R : VectorField) : ℝ≥0∞ :=
  8 * ∫⁻ z : Pair, ENNReal.ofReal (‖z.2‖ ^ γ) * ENNReal.ofReal (‖R z‖^2)

/-- H-solutions as in the paper of Tabary: constant mass, momentum and energy, the inequality in the H-theorem, and
the weak form for twice differentiable test functions that depend on the time. The production and the current
`2 √F ∇√F` are written with the derivative of `√F`, as there. -/
def LandauEntropySolution (γ : ℝ) (f : Path) (T : ℝ) : Prop :=
  HSolL γ f T ∧ (∀ t ∈ Icc 0 T, SameMoments (f t) (f 0)) ∧ mass (f 0) = 1 ∧
  ∃ R : CurrentL, Measurable (Function.uncurry R) ∧ (∀ᵐ t ∂volume.restrict (Ioc 0 T), RootGradient (f t) (R t)) ∧
    (∀ t ∈ Icc 0 T, EntropyFinite (f t) ∧ (∫⁻ s in Ioc 0 t, rootProduction γ (R s)) < ⊤ ∧
      entropy (f t) + (∫⁻ s in Ioc 0 t, rootProduction γ (R s)).toReal ≤ entropy (f 0)) ∧
    ∀ φ : ℝ × Vel → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ → ∀ t ∈ Ioc 0 T,
      (∫ v, φ (t,v) * f t v) - (∫ v, φ (0,v) * f 0 v) =
        (∫ s in Ioc 0 t, ∫ v, fderiv ℝ φ (s,v) (1,0) * f s v) +
        2 * ∫ s in Ioc 0 t, ∫ z : Pair,
          inner ℝ (-(‖z.2‖ ^ γ * (2 * Real.sqrt (pairValue (f s) z.1 z.2))) • R s z) (testL (fun v => φ (s,v)) z)

/-- The initial states in the theorem of Tabary: between two multiples of one centered Gaussian, and the logarithm has
locally Hölder continuous second derivatives with constants that grow at most like a power. -/
def GaussianSmooth (g : Density) : Prop :=
  (∃ m > (0:ℝ), ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ v, c * Real.exp (-m * ‖v‖^2) ≤ g v ∧ g v ≤ C * Real.exp (-m * ‖v‖^2)) ∧
  ContDiff ℝ 2 (fun v => Real.log (g v)) ∧
  ∃ δ > (0:ℝ), δ < 1 ∧ ∃ l : ℝ, ∃ C > (0:ℝ), ∀ R ≥ (1:ℝ), ∀ v w : Vel, ‖v‖ ≤ R → ‖w‖ ≤ R →
    ‖iteratedFDeriv ℝ 2 (fun v => Real.log (g v)) v - iteratedFDeriv ℝ 2 (fun v => Real.log (g v)) w‖ ≤
      C * R ^ l * ‖v-w‖ ^ δ

/-- [Tabary, Theorem 1.2] for equal initial states: SIAM J. Math. Anal. 58 (2026), 4601-4640. -/
def TabaryUniqueness : Prop :=
  ∀ γ : ℝ, -3 ≤ γ → γ ≤ -2 → ∀ g, ProbState g → GaussianSmooth g →
    ∀ f f' : Path, (∀ T > 0, LandauEntropySolution γ f T) → (∀ T > 0, LandauEntropySolution γ f' T) →
      f 0 =ᵐ[volume] g → f' 0 =ᵐ[volume] g → ∀ t ≥ 0, f t =ᵐ[volume] f' t

end Kinetic.Outside
end

section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac

/-- A conservative solution whose energy is constant. -/
def Kept (γ : ℝ) (b : ℝ → ℝ) (f₀ : Density) (f : Path) : Prop :=
  conservative (power γ b) f₀ f ∧ ∀ t ≥ 0, energy (f t) = energy f₀

/-- The temperature of the Maxwellian with the same moments. -/
def heat (f : Density) : ℝ := (energy f / mass f - ‖(mass f)⁻¹ • momentum f‖^2) / 3

/-- The rate of convergence in the weighted norm. X. Lu and C. Mouhot, On measure solutions of the Boltzmann
equation, part II: rate of convergence to equilibrium, J. Differential Equations 258 (2015), Theorem 1.5
with Remark 1.6(3). The constants depend on the kernel, the mass, the momentum and the energy, continuously. -/
def RateKept : Prop :=
  ∀ γ b, 0 < γ → γ ≤ 1 → TwoSided b → ∀ E : ℝ, ∀ θ > 0, ∃ C > (0:ℝ), ∃ c > (0:ℝ), ∀ f₀, ProbState f₀ → energy f₀ ≤ E →
    θ ≤ heat f₀ → ∀ f, Kept γ b f₀ f → ∀ t ≥ 0,
      (∫ v, (1 + ‖v‖^2) * |f t v - associated f₀ v|) ≤ C * Real.exp (-c*t)

end Kinetic.Kac
end

section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.NoCut

/-- The kernels `B sin θ = |k|^γ β(θ)` of the source: `β` is a convex function of `cos θ` and of the order `θ^(-1-ν)`. -/
def HardKernel (γ ν : ℝ) (β : ℝ → ℝ) : Prop :=
  0 ≤ γ ∧ γ ≤ 1 ∧ 0 < ν ∧ ν < 1 ∧ Measurable β ∧ (∀ θ ∈ Ioo 0 Real.pi, 0 ≤ β θ) ∧
  ConvexOn ℝ (Ioo (-1:ℝ) 1) (fun x => β (Real.arccos x)) ∧
  Tendsto (fun θ : ℝ => β θ * θ ^ (1+ν)) (𝓝[>] 0) (𝓝 1) ∧
  (∫⁻ θ in Ioo (0:ℝ) Real.pi, ENNReal.ofReal (θ * β θ)) < ⊤

/-- The mean change of a test function in the collisions of two particles, for the surface measure of the sphere. -/
def quadMean (γ : ℝ) (β : ℝ → ℝ) (φ : Vel → ℝ) (v w : Vel) : ℝ :=
  ∫ σ : Direction, ‖v-w‖ ^ γ * (4 * Real.pi * β (angle (v-w) σ) / Real.sin (angle (v-w) σ)) *
    (φ ((1/2:ℝ) • (v+w) + (‖v-w‖/2) • σ.val) + φ ((1/2:ℝ) • (v+w) - (‖v-w‖/2) • σ.val) - φ v - φ w) ∂sphereLaw

/-- Mass one, momentum zero and energy one. -/
def UnitState (μ : Measure Vel) : Prop :=
  IsProbabilityMeasure μ ∧ Integrable (fun v => ‖v‖^2) μ ∧ (∫ v, v ∂μ) = 0 ∧ (∫ v, ‖v‖^2 ∂μ) = 1

/-- Energy-conserving measure solutions, tested with Lipschitz functions of compact support. -/
def HardSolution (γ : ℝ) (β : ℝ → ℝ) (μ : ℝ → Measure Vel) : Prop :=
  Outside.MeasureFlow μ ∧ (∀ t ≥ 0, UnitState (μ t)) ∧
  ∀ φ : Vel → ℝ, (∃ L, LipschitzWith L φ) → HasCompactSupport φ → ∀ t ≥ 0,
    (∫ v, φ v ∂μ t) = (∫ v, φ v ∂μ 0) + ∫ s in Ioc 0 t, ∫ v, ∫ w, quadMean γ β φ v w ∂μ s ∂μ s

/-- [Heydecker, Theorem 2], the uniqueness: D. Heydecker, Arch. Ration. Mech. Anal. 244 (2022), 699-759.
The order of the moment depends on the kernel. -/
def HeydeckerUniqueness : Prop :=
  ∀ γ ν β, HardKernel γ ν β → ∃ p₀ : ℝ, ∀ p > p₀ + 2, ∀ μ μ', HardSolution γ β μ → HardSolution γ β μ' →
    μ 0 = μ' 0 → Integrable (fun v => ‖v‖ ^ p) (μ 0) → ∀ t ≥ 0, μ t = μ' t

end Kinetic.NoCut
end

namespace Kinetic

/-- Theorem 1.2. H-theorem with equality for all H-solutions of the soft Boltzmann equation and of the Landau equation. -/
theorem entropy_balance : thmMain := by sorry

/-- Theorem 1.3. Relaxation of the particle systems, uniformly in their number, also without a cut-off. -/
theorem relaxation_theorem : thmRelax := by sorry

/-- Theorem 1.4. Convergence of the entropy and of its production to those of random H-solutions. -/
theorem limit_theorem : thmLimit := by sorry

/-- Theorem 1.5. Entropic chaos where there is only one H-solution. -/
theorem chaos_theorem : thmChaos := by sorry

/-- Theorem 1.6. The particle systems in the grazing limit, Landau equation. -/
theorem landau_theorem : thmLandau := by sorry

/-- Theorem 1.7. Hard spheres, hard potentials and Maxwell molecules with a cut-off, all three parts. The statement also says that a conservative solution exists. -/
theorem hard_theorem : thmHard := by sorry

/-- Theorem 1.8. Exponential relaxation of the particle systems for hard potentials. Given one published theorem as a hypothesis: the rate of convergence of the solution in the weighted norm (Lu and Mouhot, part II, Theorem 1.5 with Remark 1.6(3)). -/
theorem rate_theorem (rate : Kac.RateKept) : thmRate := by sorry

/-- Theorem 1.9. Hard potentials and Maxwell molecules without a cut-off. Given the uniqueness theorem of Heydecker (Theorem 2), which is used only in part (c) for positive exponents. -/
theorem nocut_theorem (hey : NoCut.HeydeckerUniqueness) : thmNoCut := by sorry

/-- Corollary 1.10. Cases in which chaos propagates. The sentence on the forces r^(-s) is part of the statement, for all kernels with the exponents (s-5)/(s-1) and 2/(s-1). That these forces have such kernels is taken from the paper. Given three published uniqueness theorems: Xu, Theorem 1.3, Fournier and Hauray, Theorem 1.4(i), and Tabary, Theorem 1.2. -/
theorem cases_corollary (xu : Outside.XuUniqueness) (fh : Outside.FournierHaurayUniqueness) (ta : Outside.TabaryUniqueness) : corCases := by sorry

/-- Theorem 3.2. Chain rule for the entropy along curves of finite action. -/
theorem boltzmann_chain_rule : thmChain := by sorry

/-- Theorem 3.5. Sharp inequality between entropy, action and production, with the case of equality. -/
theorem boltzmann_sharp : thmSlope := by sorry

/-- Theorem 3.7. Curves of maximal slope. -/
theorem Transport.metric_theorem_free : thmMetric := by sorry

/-- Theorem 4.1. Chain rule and sharp inequality for the Landau equation. -/
theorem landau_complete : thmLandauU := by sorry

/-- Corollary 5.1. Conservation of mass, momentum and energy for all H-solutions. -/
theorem conservation_laws : corCons := by sorry

/-- Corollary 5.2. Strong stability of H-solutions when the initial entropies converge. -/
theorem stability_result : corStability := by sorry

/-- Corollary 5.3. Strong convergence to the Landau equation in the grazing limit. -/
theorem grazing_result : corGrazing := by sorry

/-- Corollary 5.4. Steady H-solutions are zero or Maxwellian. -/
theorem steady_solutions : corSteady := by sorry

/-- Corollary 5.5. Radial homogeneous solutions. Given one earlier theorem as a hypothesis: conservation of mass (Matter.MassConservation). -/
theorem radial_conservation (cm : Matter.MassConservation) : corRadial := by sorry

/-- Theorem 6.1. Trend to equilibrium in the weighted norm, only finite energy and entropy. -/
theorem equilibrium_result : thmEqui := by sorry

/-- Corollary 6.6. Stability uniformly for all times, for one kernel and in the grazing limit. -/
theorem all_times_result : corAllTimes := by sorry

/-- Theorem 7.1. Uniqueness beside a smooth solution, with the bound for the relative entropy. -/
theorem unique_result : thmUnique := by sorry

/-- Theorem 7.2. Uniqueness beside a smooth solution whose logarithm has growing derivatives. -/
theorem growing_result : thmUniqueB := by sorry

end Kinetic

end
