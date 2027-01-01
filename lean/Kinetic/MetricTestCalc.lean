module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.MetricLift

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Transport

variable {γ E T : ℝ} {b : ℝ → ℝ} {φ ψ : Density} {f g : Path} {m : ℝ → ℝ}

theorem zero_test : IsTest 0 :=
  ⟨contDiff_const,by simp [HasCompactSupport]⟩

theorem test_sum (h : IsTest φ) (k : IsTest ψ) : IsTest (φ+ψ) :=
  ⟨h.1.add k.1,h.2.add k.2⟩

theorem test_scale (h : IsTest φ) (c : ℝ) : IsTest (c • φ) :=
  ⟨contDiff_const.mul h.1,h.2.mul_left (f := fun _ => c)⟩

theorem gen_sum (B : Kernel) (g : Path) (m : ℝ → ℝ) (φ ψ : Density) (p : ℝ × Collision) :
    gen B g m (φ+ψ) p = gen B g m φ p + gen B g m ψ p := by
  simp only [gen,jump,pairTest,Pi.add_apply]
  ring

theorem gen_scale (B : Kernel) (g : Path) (m : ℝ → ℝ) (φ : Density) (p : ℝ × Collision)
    (c : ℝ) : gen B g m (c • φ) p = c * gen B g m φ p := by
  simp only [gen,jump,pairTest,Pi.smul_apply,smul_eq_mul]
  ring

def scalar (f : Path) (φ : Density) (t : ℝ) := obs φ (f t)

theorem scalar_sum (P : Lift γ b E T f g m) (h : IsTest φ) (k : IsTest ψ)
    {t d e : ℝ} (ht : t ∈ Ioo 0 T)
    (hd : HasDerivAt (scalar f φ) d t) (he : HasDerivAt (scalar f ψ) e t) :
    HasDerivAt (scalar f (φ+ψ)) (d+e) t := by
  refine (hd.add he).congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with r hr
  have hf := (P.initial r hr).1
  simp only [scalar,obs,Pi.add_apply,add_mul,integral_add (obs_integrable h hf) (obs_integrable k hf)]

theorem scalar_scale (c : ℝ) {t d : ℝ} (hd : HasDerivAt (scalar f φ) d t) :
    HasDerivAt (scalar f (c • φ)) (c*d) t := by
  have he : scalar f (c • φ) = fun t => c * scalar f φ t := by
    ext1 t
    simp only [scalar,obs,Pi.smul_apply,smul_eq_mul,mul_assoc,integral_const_mul]
  rw [he]
  exact hd.const_mul c

theorem zero_deriv (f : Path) (t : ℝ) : HasDerivAt (scalar f 0) 0 t := by
  have he : scalar f 0 = fun _ => 0 := by ext1; simp [scalar,obs]
  rw [he]
  exact hasDerivAt_const _ _

end Transport

end Kinetic
end
