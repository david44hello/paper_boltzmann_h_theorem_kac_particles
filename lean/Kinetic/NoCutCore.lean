module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Hard
public import Kinetic.KacSequence

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Kinetic.Kac Kinetic.Weak
open scoped ENNReal Topology NNReal
namespace Kinetic.NoCut

/-! Hard potentials and Maxwell molecules without a cut-off: the notions that the parts of the proof share. -/

/-- The hypotheses on the kernel. -/
structure Steep (γ : ℝ) (b : ℝ → ℝ) : Prop where
  lo : 0 ≤ γ
  hi : γ ≤ 1
  ang : Angular b
  act : 0 < angularMoment b 2
  weak : WeakSingularity b

/-- The moment of the order `q` of a probability measure. -/
def gauge (q : ℝ) (μ : Cloud) : ℝ≥0∞ := ∫⁻ v, ENNReal.ofReal (‖v‖ ^ q) ∂(μ : Measure Vel)

/-- The states whose energy per particle is at most `E`. No collision leaves this set. -/
def calmSet (n : ℕ) (E : ℝ) : Set (State (n+2)) := {V | ∑ i, ‖V i‖^2 ≤ ((n+2 : ℕ) : ℝ) * E}

/-- The bound that the moments gain, whatever they are at the time zero. -/
def gainBound (γ : ℝ) (C : ℝ → ℝ) (q t : ℝ) : ℝ≥0∞ := ENNReal.ofReal (C q * (1 + t ^ (-(q-2)/γ)))

/-- Moments of the particles, uniformly in their number and in the cut-off. -/
def Gains (γ : ℝ) (b : ℝ → ℝ) : Prop :=
  ∀ E : ℝ, ∃ C : ℝ → ℝ, ∃ r₀ : ℝ, ∀ (n : ℕ) (r : ℝ≥0∞) (P : ℝ → Law (n+2)), 0 < r → ENNReal.ofReal r₀ ≤ r →
    Moves (hardCut γ b) r P → ∀ q > 2, ∀ t > 0,
      (∫⁻ V in calmSet n E, ENNReal.ofReal (‖V 0‖ ^ q) ∂lawOf (P t)) ≤ gainBound γ C q t

/-- A version of a system that is measurable in the time, with its approximation by systems with a cut-off. -/
structure HardVersion (γ : ℝ) (b : ℝ → ℝ) (g : Density) (r : ℝ≥0∞) {n : ℕ} (P P' : ℝ → Law (n+2)) : Prop where
  herd : Herd (hardCut γ b r) g P'
  same : ∀ t, 0 ≤ t → P' t =ᵐ[volume] P t
  close : ∀ F : Finset ℝ, (∀ t ∈ F, 0 ≤ t) → ∀ ε > 0, ∀ K : ℝ, ∃ ρ : ℝ≥0∞, ρ < ⊤ ∧ min r (ENNReal.ofReal K) ≤ ρ ∧
    ∃ U : ℝ → Law (n+2), Herd (hardCut γ b ρ) g U ∧ WeakMaster (hardCut γ b ρ) U ∧ MasterAt (hardCut γ b ρ) U ∧
      U 0 =ᵐ[volume] P' 0 ∧ ∀ t ∈ F, (∫ V, |U t V - P' t V|) ≤ ε

/-- Every system has such a version. -/
def Versions (γ : ℝ) (b : ℝ → ℝ) : Prop :=
  ∀ (n : ℕ) (r : ℝ≥0∞) (P : ℝ → Law (n+2)), 0 < r → Moves (hardCut γ b) r P →
    ∀ (u : Vel) (θ : ℝ), 0 < θ → relativeN (P 0) (maxwellian 1 u θ) < ⊤ →
      (∫⁻ V, ENNReal.ofReal (∑ i, ‖V i‖^2) ∂lawOf (P 0)) < ⊤ → ∃ P', HardVersion γ b (maxwellian 1 u θ) r P P'

/-- What the particles say about the laws in the limit. -/
structure Laws (γ : ℝ) (b : ℝ → ℝ) (f₀ : Density) (C : ℝ → ℝ) (Q : ℝ → ProbabilityMeasure Cloud) : Prop where
  still : ∀ t ≥ 0, ∀ᵐ μ : Cloud ∂(Q t : Measure Cloud), (∫ v, v ∂(μ : Measure Vel)) = momentum f₀
  gain : 0 < γ → ∀ q > 2, ∀ t > 0, (∫⁻ μ, gauge q μ ∂(Q t : Measure Cloud)) ≤ gainBound γ C q t
  warm : 0 < γ → ∀ t > 0, ∀ᵐ μ : Cloud ∂(Q t : Measure Cloud), warmth μ = ENNReal.ofReal (energy f₀)
  equation : ∀ (m : ℕ) (ψ : (Fin m → ℝ) → ℝ) (φ : Fin m → Density), ContDiff ℝ 1 ψ → (∀ i, IsTest (φ i)) →
    ∀ s t, 0 ≤ s → s ≤ t → (∫ μ, cyl ψ φ μ ∂(Q t : Measure Cloud)) - (∫ μ, cyl ψ φ μ ∂(Q s : Measure Cloud)) =
      ∫ τ in Ioc s t, ∫ μ, fderiv ℝ ψ (fun i => Kac.avg (φ i) μ) (fun i => pairingB γ b (φ i) (dens μ)) ∂(Q τ : Measure Cloud)

/-- The laws have densities and their mean production is finite. -/
structure Thick (γ : ℝ) (b : ℝ → ℝ) (f₀ : Density) (Q : ℝ → ProbabilityMeasure Cloud) : Prop where
  dens : ∀ t ≥ 0, ∀ᵐ μ : Cloud ∂(Q t : Measure Cloud), (μ : Measure Vel) ≪ volume ∧ warmth μ ≤ ENNReal.ofReal (energy f₀)
  rich : ∃ c : ℝ, ∀ t ≥ 0, (∫⁻ μ : Cloud, (∫⁻ v, relativePoint (Kac.dens μ v) (associated f₀ v)) ∂(Q t : Measure Cloud)) ≤ ENNReal.ofReal c
  prod : (∫⁻ t in Ioi (0:ℝ), ∫⁻ μ, productionB (power γ b) (Kac.dens μ) ∂(Q t : Measure Cloud)) < ⊤

/-- What the assembly uses about one sequence of systems. -/
structure Drive (γ : ℝ) (b : ℝ → ℝ) (f₀ : Density) (C : ℝ → ℝ) {n : ℕ → ℕ} (r : ℕ → ℝ≥0∞) (P : ∀ k, ℝ → Law (n k + 2)) : Prop where
  many : Tendsto n atTop atTop
  herd : ∀ k, Herd (hardCut γ b (r k)) (associated f₀) (P k)
  sway : ∀ (m : ℕ) (ψ : (Fin m → ℝ) → ℝ) (φ : Fin m → Density), ContDiff ℝ 1 ψ → (∀ i, IsTest (φ i)) →
    ∀ ε > 0, ∃ δ > 0, ∀ᶠ k in atTop, ∀ s t, 0 ≤ s → s ≤ t → t ≤ s + δ →
      |(∫ V, P k t V * cyl ψ φ (cloud V)) - ∫ V, P k s V * cyl ψ φ (cloud V)| ≤ ε
  lower : ∀ (p : ℕ → ℕ), StrictMono p → ∀ t ≥ 0, ∀ R : ProbabilityMeasure Cloud,
    Tendsto (fun k => cloudLaw (P (p k) t)) atTop (𝓝 R) →
    (∫⁻ μ, productionB (power γ b) (Kac.dens μ) ∂(R : Measure Cloud)) ≤
      liminf (fun k => productionN (hardCut γ b (r (p k))) (P (p k) t)) atTop
  flow : ∀ (p : ℕ → ℕ), StrictMono p → ∀ Q : ℝ → ProbabilityMeasure Cloud,
    (∀ t ≥ 0, Tendsto (fun k => cloudLaw (P (p k) t)) atTop (𝓝 (Q t))) → Thick γ b f₀ Q → Laws γ b f₀ C Q

/-- Each sequence of systems has versions with these properties. The bounds of the moments depend on the
initial state only through its energy. -/
def Drives (γ : ℝ) (b : ℝ → ℝ) : Prop :=
  ∀ E : ℝ, ∃ C : ℝ → ℝ, ∀ f₀, ProbState f₀ → energy f₀ ≤ E →
    ∀ (n : ℕ → ℕ) (r : ℕ → ℝ≥0∞) (P : ∀ k, ℝ → Law (n k + 2)), Tendsto n atTop atTop → (∀ k, 0 < r k) →
      Tendsto r atTop (𝓝 ⊤) → Starts f₀ (fun k => P k 0) → (∀ k, Moves (hardCut γ b) (r k) (P k)) →
      ∃ P' : ∀ k, ℝ → Law (n k + 2), (∀ k t, 0 ≤ t → P' k t =ᵐ[volume] P k t) ∧ Drive γ b f₀ C r P'

/-- The equality in the H-theorem for one curve of probability measures that has densities at almost all times. -/
def HardChain (γ : ℝ) (b : ℝ → ℝ) : Prop :=
  ∀ X : ℝ → Cloud, Measurable X → ∀ E : ℝ, (∀ τ ≥ 0, warmth (X τ) ≤ ENNReal.ofReal E) →
    (∀ᵐ τ ∂volume.restrict (Ici (0:ℝ)), (X τ : Measure Vel) ≪ volume) → ∀ s t, 0 ≤ s → s < t →
    (∫⁻ τ in Ioc s t, productionB (power γ b) (Kac.dens (X τ))) < ⊤ → (∫⁻ τ in Ioc s t, gauge (2+γ) (X τ)) < ⊤ →
    (∀ φ, IsTest φ → ∀ x y, s ≤ x → x < y → y ≤ t →
      Kac.avg φ (X y) - Kac.avg φ (X x) = ∫ τ in Ioc x y, pairingB γ b φ (Kac.dens (X τ))) →
    (X s : Measure Vel) ≪ volume → EntropyFinite (Kac.dens (X s)) →
    (X t : Measure Vel) ≪ volume → EntropyFinite (Kac.dens (X t)) →
    entropy (Kac.dens (X t)) + (∫⁻ τ in Ioc s t, productionB (power γ b) (Kac.dens (X τ))).toReal = entropy (Kac.dens (X s))

/-- What is known of almost every random curve before the entropies of the particles are compared with it.
The equality in the H-theorem is not known at the time zero. -/
structure Candidate (γ : ℝ) (b : ℝ → ℝ) (f₀ : Density) (f : Path) : Prop where
  weak : conservativeWeak (power γ b) f₀ f
  prod : (∫⁻ t in Ioi (0:ℝ), productionB (power γ b) (f t)) < ⊤
  fin : ∀ t ≥ 0, EntropyFinite (f t)
  chain : ∀ s t, 0 < s → s ≤ t → entropy (f t) + (total (productionB (power γ b) ∘ f) s t).toReal = entropy (f s)
  start : ∀ t ≥ 0, entropy f₀ ≤ entropy (f t) + (total (productionB (power γ b) ∘ f) 0 t).toReal
  mom : 0 < γ → ∀ q : ℕ, ∀ s t, 0 < s → s < t → (∫⁻ τ in Ioc s t, ∫⁻ v, ENNReal.ofReal (‖v‖^q * f τ v)) < ⊤
  often : 0 < γ → ∃ A : ℝ, ∃ᶠ i : ℕ in atTop,
    (∫⁻ τ in Ioc (i:ℝ) (i+1), ∫⁻ v, ENNReal.ofReal (‖v‖^3 * f τ v)) ≤ ENNReal.ofReal A

/-- The laws in the limit are carried by such curves. -/
def Carried (γ : ℝ) (b : ℝ → ℝ) : Prop :=
  ∀ f₀, ProbState f₀ → ∀ (C : ℝ → ℝ) (Q : ℝ → ProbabilityMeasure Cloud), ContinuousOn Q (Ici 0) → ∀ μ₀ : Cloud,
    (μ₀ : Measure Vel) = densityLaw f₀ → (Q 0 : Measure Cloud) = Measure.dirac μ₀ → Thick γ b f₀ Q → Laws γ b f₀ C Q →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ρ : Measure Ω) (X : Ω → ℝ → Cloud), IsProbabilityMeasure ρ ∧
      Measurable (Function.uncurry X) ∧ (∀ t ≥ 0, ρ.map (fun ω => X ω t) = Q t) ∧
      ∀ᵐ ω ∂ρ, (∀ t ≥ 0, (X ω t : Measure Vel) ≪ volume) ∧ Candidate γ b f₀ (fun t => Kac.dens (X ω t))

/-- The entropy of each such curve tends to its minimum. -/
def Settles (γ : ℝ) (b : ℝ → ℝ) : Prop :=
  ∀ f₀, ProbState f₀ → ∀ f, Candidate γ b f₀ f → Tendsto (fun t => entropy (f t)) atTop (𝓝 (entropy (associated f₀)))

/-- A state with a small production and a bounded third moment has nearly the least entropy. -/
def Static (γ : ℝ) (b : ℝ → ℝ) : Prop :=
  ∀ ε > (0:ℝ), ∀ E H A : ℝ, ∃ δ > (0:ℝ), ∀ g, BoundedData E H g →
    (∫⁻ v, ENNReal.ofReal (‖v‖^3 * g v)) ≤ ENNReal.ofReal A → productionB (power γ b) g ≤ ENNReal.ofReal δ →
      entropy g ≤ entropy (associated g) + ε

end Kinetic.NoCut
end
