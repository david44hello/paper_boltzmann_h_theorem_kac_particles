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

abbrev Distribution := Measure Vel

def maxwellian (m : ℝ) (u : Vel) (θ : ℝ) : Density :=
  fun v => m * (2 * Real.pi * θ) ^ (-3/2 : ℝ) * Real.exp (-‖v-u‖^2 / (2*θ))

def associated (f : Density) : Density :=
  let m := mass f
  let u := (m⁻¹) • momentum f
  maxwellian m u ((energy f / m - ‖u‖^2) / 3)

def densityLaw (f : Density) : Distribution := volume.withDensity fun v => ENNReal.ofReal (f v)

/-- Convergence against bounded continuous velocity tests. -/
def Narrow (μ : ℕ → Distribution) (ν : Distribution) : Prop :=
  ∀ φ : Vel → ℝ, Continuous φ → (∃ C, ∀ x, |φ x| ≤ C) →
    Tendsto (fun n => ∫ x, φ x ∂μ n) atTop (𝓝 (∫ x, φ x ∂ν))

def relativePoint (x y : ℝ) : ℝ≥0∞ :=
  if y = 0 then if x = 0 then 0 else ⊤
  else ENNReal.ofReal (y * InformationTheory.klFun (x/y))

def grazes (b : ℕ → ℝ → ℝ) : Prop :=
  (∀ n, Measurable (b n) ∧ ∀ θ, 0 ≤ b n θ) ∧
  Tendsto (fun n => angularMoment (b n) 2) atTop (𝓝 16) ∧
  ∀ θ₀ > (0 : ℝ), Tendsto (fun n => ∫⁻ θ in Ioo θ₀ Real.pi,
    ENNReal.ofReal (b n θ * Real.sin θ / 2)) atTop (𝓝 0)

end Kinetic
end

section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

abbrev Dissipation := Density → ℝ≥0∞

def fromData (f₀ : Density) (f : Path) : Prop := f 0 =ᵐ[volume] f₀

end Kinetic
end

section
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace
namespace Matter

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

end Kinetic
end

section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic
namespace Transport

def Controls (T : ℝ) (d : ℝ → ℝ → ℝ≥0∞) (m : ℝ → ℝ) : Prop :=
  IntegrableOn m (Icc 0 T) ∧ (∀ᵐ t ∂volume.restrict (Icc 0 T), 0 ≤ m t) ∧
  ∀ s t, 0 ≤ s → s < t → t ≤ T → d s t ≤ ENNReal.ofReal (∫ τ in Ioc s t, m τ)

/-- Ambrosio, Gigli and Savaré, Theorem 1.1.2, in terms of the distances between
points on the curve. Identify points at zero distance and pass to the completion. -/
def MetricDerivative : Prop :=
  ∀ (T : ℝ) (d : ℝ → ℝ → ℝ≥0∞), 0 < T →
    (∀ x ∈ Icc 0 T, d x x = 0) → (∀ x y, d x y = d y x) →
    (∀ x y z, d x z ≤ d x y + d y z) → (∃ m, Controls T d m) →
    ∃ v : ℝ → ℝ, Measurable v ∧ Controls T d v ∧
      (∀ᵐ t ∂volume.restrict (Ioc 0 T),
        Tendsto (fun s => d s t / ENNReal.ofReal |s-t|) (𝓝[≠] t) (𝓝 (ENNReal.ofReal (v t)))) ∧
      ∀ m, Controls T d m → ∀ᵐ t ∂volume.restrict (Ioc 0 T), v t ≤ m t

end Transport
end Kinetic
end

section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic
namespace Transport

structure Weight (G : Collision → ℝ) : Prop where
  meas : Measurable G
  nn : ∀ z, 0 ≤ G z
  int : Integrable G collisionLaw

end Transport
end Kinetic
end

section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic
namespace Transport

def Converges (a : ℕ → Collision → ℝ) (A : Collision → ℝ) : Prop :=
  ∀ F : Collision → ℝ, Continuous F → (∃ C : ℝ, ∀ z, |F z| ≤ C) →
    Tendsto (fun n => ∫ z, F z * a n z ∂collisionLaw) atTop (𝓝 (∫ z, F z * A z ∂collisionLaw))

end Transport
end Kinetic
end

section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic
namespace Transport

/-- A finite convex, lower semicontinuous, positively homogeneous integrand on the
nonnegative quadrant, written as a supremum of linear functions. -/
def LowerSupports (J : ℝ → ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ J x y ∧ J x y ≤ x+y ∧
    ∀ r < J x y, ∃ a b : ℝ, r < a*x+b*y ∧
      ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → a*u+b*v ≤ J u v

/-- Reshetnyak's lower semicontinuity theorem as cited from Ambrosio, Fusco and
Pallara, Theorem 2.38. Two positive finite measures on the closed collision
space, with a common dominating measure and narrow convergence. -/
def Reshetnyak : Prop :=
  ∀ J, LowerSupports J →
    ∀ (a b : ℕ → Collision → ℝ) (A B : Collision → ℝ),
      (∀ i, Weight (a i)) → (∀ i, Weight (b i)) → Weight A → Weight B →
      Converges a A → Converges b B →
      ∀ r : ℝ, r < (∫ z, J (A z) (B z) ∂collisionLaw) →
      ∀ᶠ n in atTop, r < ∫ z, J (a n z) (b n z) ∂collisionLaw

end Transport
end Kinetic
end

namespace Kinetic

/-- Theorem 1.2. H-theorem with equality for all H-solutions of the soft Boltzmann equation and of the Landau equation. -/
theorem entropy_balance : thmMain := by sorry

/-- Theorem 3.2. Chain rule for the entropy along curves of finite action. -/
theorem boltzmann_chain_rule : thmChain := by sorry

/-- Theorem 3.5. Sharp inequality between entropy, action and production, with the case of equality. -/
theorem boltzmann_sharp : thmSlope := by sorry

/-- Theorem 3.7. Curves of maximal slope. Given two published theorems as hypotheses: the metric derivative (Ambrosio, Gigli and Savare, Theorem 1.1.2) and the lower semicontinuity theorem of Reshetnyak (Ambrosio, Fusco and Pallara, Theorem 2.38). -/
theorem Transport.metric_theorem (ags : Transport.MetricDerivative) (afp : Transport.Reshetnyak) : thmMetric := by sorry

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

end Kinetic

end
