module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.MetricLength
public import Kinetic.MetricAdjacent

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Transport

def join {α : Type*} (r : ℝ) (f g : ℝ → α) (t : ℝ) := if t ≤ r then f t else g t

theorem join_meas {X : Type*} [MeasurableSpace X] {f g : ℝ → X → ℝ}
    (hf : Measurable (Function.uncurry f)) (hg : Measurable (Function.uncurry g)) (r : ℝ) :
    Measurable (Function.uncurry (join r f g)) := by
  have he : Function.uncurry (join r f g) =
      fun p : ℝ × X => if p.1 ≤ r then f p.1 p.2 else g p.1 p.2 := by
    ext p
    simp [Function.uncurry,join,ite_apply]
  rw [he]
  exact Measurable.ite (measurableSet_le measurable_fst measurable_const) hf hg

variable {B : Kernel} {E a b r : ℝ} {f g : Path} {U V : Flux}

theorem join_total (B : Kernel) (f g : Path) (U V : Flux) (ha : a ≤ r) (hb : r ≤ b) :
    total (lengthRate B (join r f g) (join r U V)) a b =
      total (lengthRate B f U) a r + total (lengthRate B g V) r b := by
  rw [total, interval_split ha hb,lintegral_add_measure]
  congr 1
  · apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ ht
    simp only [lengthRate,join,ite_eq_left ht.2]
  · apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ ht
    simp only [lengthRate,join,ite_eq_right ht.1.not_ge]

theorem Leg.joined (h : Leg B E a r f U) (k : Leg B E r b g V)
    (he : f r =ᵐ[volume] g r) : Leg B E a b (join r f g) (join r U V) := by
  have hb (t) (ht : t ∈ Icc a b) : InBall E (join r f g t) := by
    unfold join
    split_ifs with hj
    · exact h.ball t ⟨ht.1,hj⟩
    · exact k.ball t ⟨(not_le.mp hj).le,ht.2⟩
  have left (s t) (hs : a ≤ s) (hst : s < t) (ht : t ≤ r) :
      evolution (join r f g) (join r U V) s t := by
    apply evolution_transfer (h.evolves s t hs hst ht)
    · simp [join,hst.le.trans ht]
    · simp [join,ht]
    · exact fun _ hm => ite_eq_left (hm.2.trans ht)
  have right (s t) (hs : r ≤ s) (hst : s < t) (ht : t ≤ b) :
      evolution (join r f g) (join r U V) s t := by
    apply evolution_transfer (k.evolves s t hs hst ht)
    · rcases hs.eq_or_lt with rfl | hh
      · simpa [join] using he
      · simp [join,hh.not_ge]
    · simp [join,(hs.trans_lt hst).not_ge]
    · exact fun _ hm => ite_eq_right (hs.trans_lt hm.1).not_ge
  refine ⟨join_meas h.meas k.meas _,join_meas h.current k.current _,hb,?_⟩
  intro s t hs hst ht
  rcases le_or_gt t r with h₁ | h₁
  · exact left s t hs hst h₁
  rcases le_or_gt r s with h₂ | h₂
  · exact right s t h₂ hst ht
  have hi (x) (hx : x ∈ Icc a b) := (hb x hx).1.2.2.1
  exact evolution_join h₂.le h₁.le (hi s ⟨hs,hst.le.trans ht⟩)
    (hi r ⟨hs.trans h₂.le,h₁.le.trans ht⟩) (hi t ⟨hs.trans hst.le,ht⟩)
    (left s r hs h₂ le_rfl) (right r t le_rfl h₁ ht)

end Transport

end Kinetic
end
