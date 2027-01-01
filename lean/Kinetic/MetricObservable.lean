module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.MetricPrimitive
public import Kinetic.MetricLaw

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Transport

variable {γ E T : ℝ} {b : ℝ → ℝ} {φ : Density} {f : Path}

theorem ac_of_dist {F G : ℝ → ℝ} (ht : 0 < T) (h : AbsolutelyContinuousOnInterval G 0 T)
    (hd : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, dist (F s) (F t) ≤ dist (G s) (G t)) :
    AbsolutelyContinuousOnInterval F 0 T := by
  rw [absolutelyContinuousOnInterval_iff] at h ⊢
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := h ε hε
  refine ⟨δ,hδ,fun S hS hs => lt_of_le_of_lt (Finset.sum_le_sum ?_) (h S hS hs)⟩
  intro i hi
  have h' := hS.1 i hi
  rw [uIcc_of_le ht.le] at h'
  exact hd _ h'.1 _ h'.2

theorem obs_ac (hl : -4 ≤ γ) (hu : γ < 0) (hb : Angular b) (ht : 0 < T) (hφ : IsTest φ)
    (hf : ∀ t ∈ Icc 0 T, InBall E (f t)) (ha : MetricAC (power γ b) E T f) :
    AbsolutelyContinuousOnInterval (fun t => obs φ (f t)) 0 T := by
  obtain ⟨m,hc⟩ := ha
  obtain ⟨C,_,hC,h⟩ := weak_bound hl hu hb E hφ
  refine ac_of_dist ht ((primitive_ac ht hc.1).const_mul C.toReal) ?_
  intro s hs t ht'
  have hle := (h (f t) (f s)).trans (mul_le_mul_of_nonneg_right
    (dist_primitive hf hc ht' hs) (show 0 ≤ C by positivity))
  have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC.ne) hle
  rw [variation,ENNReal.toReal_ofReal (abs_nonneg _),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal dist_nonneg,dist_comm] at hh
  simp only [Real.dist_eq,← mul_sub,abs_mul,abs_of_nonneg ENNReal.toReal_nonneg,
    obs_sub hφ (hf t ht').1 (hf s hs).1]
  rw [mul_comm,← Real.dist_eq]
  exact hh

end Transport

end Kinetic
end
