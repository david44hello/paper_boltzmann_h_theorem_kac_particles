module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.MetricAffine

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Transport

def lengthRate (B : Kernel) (g : Path) (U : Flux) (t : ℝ) :=
  actionB B (g t) (U t) ^ (1/2:ℝ)

def tested (U : Flux) (φ : Density) (p : ℝ × Collision) := U p.1 p.2 * jump φ p.2

def evolution (g : Path) (U : Flux) (s t : ℝ) :=
  ∀ φ, IsTest φ →
    Integrable (tested U φ) ((volume.restrict (Ioc s t)).prod collisionLaw) ∧
    (∫ v, φ v * (g t v - g s v)) =
      (∫ τ in Ioc s t, ∫ z, tested U φ (τ,z) ∂collisionLaw) / 4

structure Leg (B : Kernel) (E a b : ℝ) (g : Path) (U : Flux) : Prop where
  meas : Measurable (Function.uncurry g)
  current : Measurable (Function.uncurry U)
  ball : ∀ t ∈ Icc a b, InBall E (g t)
  evolves : ∀ s t, a ≤ s → s < t → t ≤ b → evolution g U s t

variable {B : Kernel} {E a b s t T : ℝ} {g : Path} {U : Flux}

theorem Leg.from_curve (h : CurveB B g U T) (hf : ∀ t ∈ Icc 0 T, InBall E (g t)) :
    Leg B E 0 T g U := ⟨h.1.2.1,h.2.1,hf,h.2.2.2⟩

theorem Leg.curve (h : Leg B E 0 T g U) (ht : 0 < T)
    (hi : total (lengthRate B g U) 0 T < ⊤) : CurveB B g U T := by
  refine ⟨⟨ht,h.meas,fun t hh => (h.ball t hh).1,1+E,?_⟩,h.current,hi,h.evolves⟩
  intro t hh
  exact add_le_add (h.ball t hh).2.1.le (h.ball t hh).2.2

theorem quadratic_time (k u w : ℝ) :
    quadratic (k*u) w = ENNReal.ofReal |k| ^ 2 * quadratic u w := by
  by_cases hk : k = 0
  · simp [hk,quadratic]
  by_cases hu : u = 0
  · simp [hu,quadratic]
  rw [quadratic,quadratic,ite_eq_right (mul_ne_zero hk hu),ite_eq_right hu]
  by_cases hw : w = 0
  · rw [ite_eq_left hw,ite_eq_left hw,ENNReal.mul_top
      (pow_ne_zero _ (ENNReal.ofReal_pos.mpr (abs_pos.mpr hk)).ne')]
  rw [ite_eq_right hw,ite_eq_right hw,← ENNReal.ofReal_pow (abs_nonneg _),
    ← ENNReal.ofReal_mul (sq_nonneg _),sq_abs,mul_pow,mul_div_assoc]

theorem scaled_action (B : Kernel) (f : Density) (k : ℝ) (W : Collision → ℝ) :
    actionB B f (fun z => k * W z) = ENNReal.ofReal |k| ^ 2 * actionB B f W := by
  simp only [actionB,quadratic_time]
  rw [lintegral_const_mul' _ _ (by finiteness),mul_div_assoc]

end Transport

end Kinetic
end
