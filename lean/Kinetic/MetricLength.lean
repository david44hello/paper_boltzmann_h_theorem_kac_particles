module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.MetricReparam

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Transport

variable {B : Kernel} {E a b s t T : ℝ} {f g : Path} {U : Flux} {x y : Density}

theorem dist_le_of_leg (h : Leg B E 0 1 g U) (hx : g 0 =ᵐ[volume] x) (hy : g 1 =ᵐ[volume] y) :
    distB B E x y ≤ total (lengthRate B g U) 0 1 := by
  rcases lt_or_eq_of_le (le_top : total (lengthRate B g U) 0 1 ≤ ⊤) with hi | hi
  · exact sInf_le ⟨g,U,h.curve zero_lt_one hi,h.ball,hx,hy,rfl⟩
  · exact hi.symm ▸ le_top

theorem Leg.bound (h : Leg B E a b g U) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hne : s ≠ t) (hx : g s =ᵐ[volume] x) (hy : g t =ᵐ[volume] y) :
    distB B E x y ≤ total (lengthRate B g U) (min s t) (max s t) := by
  have hk := sub_ne_zero.mpr hne.symm
  have hc : ∀ r ∈ Icc (0:ℝ) 1, (t-s)*r+s ∈ Icc a b := by
    rintro r ⟨hr,hr'⟩
    constructor
    · nlinarith only [mul_nonneg (sub_nonneg.mpr hs.1) (sub_nonneg.mpr hr'),
        mul_nonneg (sub_nonneg.mpr ht.1) hr]
    · nlinarith only [mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr hr'),
        mul_nonneg (sub_nonneg.mpr ht.2) hr]
  have hd := dist_le_of_leg (x := x) (y := y) (h.reparam hk hc)
    (by simpa only [mul_zero,zero_add] using hx) (by simpa only [mul_one,sub_add_cancel] using hy)
  refine hd.trans_eq ?_
  simpa only [mul_one,mul_zero,zero_add,sub_add_cancel] using
    length_invariant B g U hk s zero_le_one

theorem dist_reverse (B : Kernel) (E : ℝ) (x y : Density) :
    distB B E y x ≤ distB B E x y := by
  apply le_sInf
  rintro _ ⟨g,U,h,hb,hx,hy,rfl⟩
  change distB B E y x ≤ total (lengthRate B g U) 0 1
  simpa only [min_eq_right zero_le_one,max_eq_left zero_le_one] using
    (Leg.from_curve h hb).bound (s := 1) (t := 0) ⟨zero_le_one,le_rfl⟩
      ⟨le_rfl,zero_le_one⟩ one_ne_zero hy hx

theorem dist_symm (B : Kernel) (E : ℝ) (x y : Density) :
    distB B E x y = distB B E y x :=
  le_antisymm (dist_reverse B E y x) (dist_reverse B E x y)

end Transport

end Kinetic
end
