module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.MetricJoin

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Transport

variable {B : Kernel} {E : ℝ} {f g : Path} {U V : Flux} {x y z : Density}

theorem join_bound (h : Leg B E 0 1 f U) (k : Leg B E 0 1 g V)
    (hx : f 0 =ᵐ[volume] x) (hy : f 1 =ᵐ[volume] g 0) (hz : g 1 =ᵐ[volume] z) :
    distB B E x z ≤ total (lengthRate B f U) 0 1 + total (lengthRate B g V) 0 1 := by
  let r : ℝ := 1/2
  have hr : 0 < r := by norm_num [r]
  have hr' : r < 1 := by norm_num [r]
  have ha : ∀ t ∈ Icc 0 r, 2*t+0 ∈ Icc (0:ℝ) 1 := by
    rintro t ⟨h₁,h₂⟩
    unfold r at h₂
    constructor <;> linarith
  have hb : ∀ t ∈ Icc r 1, 2*t+(-1) ∈ Icc (0:ℝ) 1 := by
    rintro t ⟨h₁,h₂⟩
    unfold r at h₁
    constructor <;> linarith
  have he : (fun t => f (2*t+0)) r =ᵐ[volume] (fun t => g (2*t+(-1))) r := by
    norm_num [r]
    exact hy
  have hj := (h.reparam two_ne_zero ha).joined (k.reparam two_ne_zero hb) he
  refine (dist_le_of_leg hj ?_ ?_).trans_eq ?_
  · simpa [join,hr.le] using hx
  · norm_num [join,hr'.not_ge]
    exact hz
  rw [join_total _ _ _ _ _ hr.le hr'.le,length_invariant _ _ _ two_ne_zero 0 hr.le,
    length_invariant _ _ _ two_ne_zero (-1) hr'.le]
  norm_num [r]

theorem dist_triangle (B : Kernel) (E : ℝ) (x y z : Density) :
    distB B E x z ≤ distB B E x y + distB B E y z := by
  rw [← tsub_le_iff_left]
  apply le_sInf
  rintro _ ⟨g,V,hg,hbg,hyg,hz,rfl⟩
  rw [tsub_le_iff_left,← tsub_le_iff_right]
  apply le_sInf
  rintro _ ⟨f,U,hf,hbf,hx,hyf,rfl⟩
  rw [tsub_le_iff_right]
  exact join_bound (Leg.from_curve hf hbf) (Leg.from_curve hg hbg) hx
    (hyf.trans hyg.symm) hz

theorem dist_self (B : Kernel) (hx : InBall E x) : distB B E x x = 0 := by
  have h : Leg B E 0 1 (fun _ => x) 0 := by
    refine ⟨hx.1.1.comp measurable_snd,measurable_const,fun _ _ => hx,?_⟩
    intro s t _ _ _ φ _
    have hz : tested 0 φ = 0 := by ext p; simp [tested]
    simp [hz]
  have hl := dist_le_of_leg h (x := x) (y := x) EventuallyEq.rfl EventuallyEq.rfl
  simp [total,lengthRate,actionB,quadratic] at hl
  exact hl

end Transport

end Kinetic
end
