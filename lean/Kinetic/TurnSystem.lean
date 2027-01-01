module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.RotationFamily

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

/-- A parameter space for rotations, with their angle bound and the lifted collision current. -/
structure TurnSystem (X : Type*) [MeasurableSpace X] (ν : Measure X) (a B : ℝ) where
  R : X → Vel ≃ₗᵢ[ℝ] Vel
  ψ : X → ℝ
  w : X → Vel → ℝ
  U : ℝ × X → Pair → ℝ
  measR : Measurable (fun p : X × Vel => R p.1 p.2)
  measψ : Measurable ψ
  measW : Measurable (Function.uncurry w)
  measU : Measurable (Function.uncurry U)
  nonneg : ∀ r, 0 ≤ ψ r
  moment : (∫⁻ r, ENNReal.ofReal ((ψ r)^2) ∂ν) < ⊤
  move : ∀ r k, ‖k-R r k‖ ≤ ψ r * ‖k‖
  weight : ∀ r, PowerWeight a B (w r)
  one_le : 1 ≤ B

namespace TurnSystem
variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {a B : ℝ}
    (S : TurnSystem X ν a B)

def A (f : Path) (x : ℝ × X) := rotA (S.R x.2) (S.w x.2) (binaryDensity (f x.1)) (S.U x)
def D (f : Path) (x : ℝ × X) := rotD (S.R x.2) (S.w x.2) (binaryDensity (f x.1))
def L (f : Path) (x : ℝ × X) := rotationWork (S.R x.2) (binaryDensity (f x.1)) (S.U x)
def J (f : Path) (δ : ℝ) (x : ℝ × X) :=
  smoothWork δ (S.R x.2) (binaryDensity (f x.1)) (S.U x)
def P (f : Path) (m : Density) (δ η : ℝ) (x : ℝ × X) :=
  etaWork δ η (S.R x.2) (f x.1) m (S.U x)
def Q (x : ℝ × X) := ENNReal.ofReal ((S.ψ x.2)^2)

theorem joint_rotation :
    Measurable (fun p : (ℝ × X) × Vel => S.R p.1.2 p.2) :=
  S.measR.comp (show Measurable (fun p : (ℝ × X) × Vel => (p.1.2,p.2)) by fun_prop)

variable {f : Path}

theorem measurable_costs (hf : Measurable (Function.uncurry f)) :
    Measurable (S.A f) ∧ Measurable (S.D f) := by
  have hw : Measurable (fun p : (ℝ × X) × Vel => S.w p.1.2 p.2) :=
    S.measW.comp (show Measurable (fun p : (ℝ × X) × Vel => (p.1.2,p.2)) by fun_prop)
  have h : Measurable (Function.uncurry (fun p : ℝ × X => f p.1)) :=
    hf.comp (show Measurable (fun p : (ℝ × X) × Vel => (p.1.1,p.2)) by fun_prop)
  exact family_costs (R := fun x => S.R x.2) (w := fun x => S.w x.2)
    (F := fun x => binaryDensity (f x.1)) S.joint_rotation hw (binary_family h) S.measU

theorem measurable_Q : Measurable S.Q :=
  ((S.measψ.comp measurable_snd).pow_const (2 : ℕ)).ennreal_ofReal

theorem measurable_J (hf : Measurable (Function.uncurry f)) {δ : ℝ} (hd : 0 < δ) :
    Measurable (S.J f δ) := by
  have hm₀ : Measurable (Function.uncurry (fun p : ℝ × X => f p.1)) :=
    hf.comp (show Measurable (fun p : (ℝ × X) × Vel => (p.1.1,p.2)) by fun_prop)
  have h : Measurable (Function.uncurry (fun p : ℝ × X => smooth δ (f p.1))) :=
    smooth_joint hm₀ δ
  have h' := family_work (X := ℝ × X) (R := fun x => S.R x.2)
    (F := fun x => binaryDensity (smooth δ (f x.1)))
    (U := fun x => Function.uncurry (smoothFlux δ (S.U x)))
    S.joint_rotation (binary_family h) (smooth_flux_family S.measU δ)
  simp_rw [binary_smoothing hd] at h'
  exact h'

theorem measurable_P (hf : Measurable (Function.uncurry f)) {m : Density}
    (hm : Measurable m) (δ η : ℝ) : Measurable (S.P f m δ η) := by
  have hm₀ : Measurable (Function.uncurry (fun p : ℝ × X => f p.1)) :=
    hf.comp (show Measurable (fun p : (ℝ × X) × Vel => (p.1.1,p.2)) by fun_prop)
  have h : Measurable (Function.uncurry (fun p : ℝ × X => smooth δ (f p.1))) :=
    smooth_joint hm₀ δ
  have hv := ((smooth_measurable hm δ).comp
    (show Measurable (fun p : (ℝ × X) × Vel => p.2) from measurable_snd)).const_mul η
  simp only [Function.comp_def] at hv
  have h' : Measurable (Function.uncurry (fun p : ℝ × X =>
      perturb η (smooth δ (f p.1)) (smooth δ m))) := h.add hv
  exact family_work (X := ℝ × X) (R := fun x => S.R x.2) (F := fun x => perturbedPair δ η (f x.1) m)
    (U := fun x => Function.uncurry (smoothFlux δ (S.U x))) S.joint_rotation
    (binary_family h') (smooth_flux_family S.measU δ)

end TurnSystem

end Kinetic
end
