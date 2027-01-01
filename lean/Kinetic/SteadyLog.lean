module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.SteadyDifferentiable
public import Kinetic.SteadySecant
public import Kinetic.SteadyB
public import Kinetic.CoordinateVolume
public import Kinetic.SmoothPositive

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Rest

variable {f L : Density} {δ : ℝ}

theorem log_sum_deriv (h : Differentiable ℝ L) (c : Vel) {q : ℝ → Vel} {v : Vel}
    (hq : HasDerivAt q v 0) :
    HasDerivAt (fun t => pairTest L c (q t)) ((1/2 : ℝ) *
      inner ℝ (gradient L (c+(1/2:ℝ) • q 0) - gradient L (c-(1/2:ℝ) • q 0)) v) 0 := by
  have hp := (hq.const_smul (1/2:ℝ)).const_add c
  have hm := (hq.const_smul (1/2:ℝ)).const_sub c
  have h₁ := (h _).hasFDerivAt.comp_hasDerivAt (0:ℝ) hp
  have h₂ := (h _).hasFDerivAt.comp_hasDerivAt (0:ℝ) hm
  refine (h₁.add h₂).congr_deriv ?_
  simp only [Pi.smul_apply,inner_sub_left,inner_gradient_left,map_neg,map_smul,smul_eq_mul]
  ring

theorem flat_parallel (hf : Admissible f) (hn : ¬ f =ᵐ[volume] 0) (h : Flat f)
    (hd : 0 < δ) (hl : Differentiable ℝ (Real.log ∘ smooth δ f)) :
    Parallel (gradient (Real.log ∘ smooth δ f)) := by
  intro x y i
  let L := Real.log ∘ smooth δ f
  let c := (1/2:ℝ) • (x+y)
  let k := x-y
  have hpos (v) := (smooth_positive hd hf.2.2.1 hf.2.1 hn v).1
  obtain ⟨R,hR,hr,hm⟩ := tangent_rotations i
  have h₀ := angular_derivative hd (binary_integrable hf.2.2.1) i R hR hr hm (c,k)
  rw [h δ hd i (c,k)] at h₀
  have he (t : ℝ) : pairSmoothed δ (binaryDensity f) (turn (R t) (c,k)) =
      pairValue (smooth δ f) c (R t k) := (binary_convolution hd _ _ _).symm
  have hh : ∀ t, 0 < pairSmoothed δ (binaryDensity f) (turn (R t) (c,k)) := by
    intro t
    rw [he]
    exact mul_pos (hpos _) (hpos _)
  have hlog : HasDerivAt (fun t => pairTest L c (R t k)) 0 0 := by
    have hg := h₀.log (hh 0).ne'
    simp only [he,pairValue,Real.log_mul (hpos _).ne' (hpos _).ne',zero_div] at hg
    exact hg
  have hg := log_sum_deriv hl c (hr k 0)
  have heq := hg.unique hlog
  have e₁ : c + (1/2:ℝ) • k = x := by unfold c k; module
  have e₂ : c - (1/2:ℝ) • k = y := by unfold c k; module
  simp only [hR,e₁,e₂] at heq
  exact (mul_eq_zero.mp heq).resolve_left (by norm_num)

end Rest

end Kinetic
end
