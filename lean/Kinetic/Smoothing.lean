module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

/-- The Gaussian factors in the center and relative velocity variables. -/
def gVel (δ : ℝ) (v : Vel) : ℝ :=
  (2 * Real.pi * δ^2) ^ (-3/2 : ℝ) * Real.exp (-‖v‖^2 / (2*δ^2))

def gCenter (δ : ℝ) (c : Vel) : ℝ :=
  (Real.pi * δ^2) ^ (-3/2 : ℝ) * Real.exp (-‖c‖^2 / δ^2)

def gRel (δ : ℝ) (k : Vel) : ℝ :=
  (4 * Real.pi * δ^2) ^ (-3/2 : ℝ) * Real.exp (-‖k‖^2 / (4*δ^2))

def smooth (δ : ℝ) (f : Density) : Density :=
  fun v => ∫ w, gVel δ (v-w) * f w

def smoothPair (δ : ℝ) (F : Pair → ℝ) (c k : Vel) : ℝ :=
  ∫ z : Pair, gCenter δ (c-z.1) * gRel δ (k-z.2) * F z

def radialFactor (δ : ℝ) (k : Vel) : ℝ := Real.exp (-‖k‖^2 / (4*δ^2))

def crossArg (δ : ℝ) (k h : Vel) : ℝ := inner ℝ k h / (2*δ^2)

def damping (δ : ℝ) (c : Vel) (z : Pair) : ℝ :=
  gCenter δ (c-z.1) * radialFactor δ z.2

def momentWeight (s : ℝ) : ℝ := s^4 * Real.exp (-s^2/4+s)

def localMass (δ : ℝ) (c : Vel) (F : Pair → ℝ) : ℝ :=
  ∫ z, damping δ c z * F z

def radialMean (U : Pair → ℝ) (z : Pair) : ℝ :=
  ∫ σ : Direction, U (z.1, ‖z.2‖ • σ.val) ∂sphereLaw

def centeredSmall (δ : ℝ) (U : Pair → ℝ) : Pair → ℝ :=
  fun z => if ‖z.2‖ < δ then U z - radialMean U z else 0

def smoothFlux (δ : ℝ) (U : Pair → ℝ) (c k : Vel) : ℝ :=
  smoothPair δ (fun z => if δ ≤ ‖z.2‖ then U z else 0) c k +
    gRel δ k * ∫ z : Pair, damping δ c z *
      (Real.cosh (crossArg δ k z.2) - 1) * centeredSmall δ U z

def turn (R : Vel ≃ₗᵢ[ℝ] Vel) (z : Pair) : Pair := (z.1, R z.2)
def evenPair (F : Pair → ℝ) : Prop := ∀ c k, F (c,-k) = F (c,k)

def rotD (R : Vel ≃ₗᵢ[ℝ] Vel) (w : Vel → ℝ) (F : Pair → ℝ) : ℝ≥0∞ :=
  ∫⁻ z : Pair, diss (w z.2) (F z) (F (turn R z))

def rotA (R : Vel ≃ₗᵢ[ℝ] Vel) (w : Vel → ℝ) (F U : Pair → ℝ) : ℝ≥0∞ :=
  ∫⁻ z : Pair, quadratic (U z) (w z.2 * logMean (F z) (F (turn R z)))
end Kinetic
end
