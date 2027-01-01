module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.SpinOrbit

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic


def north : Vel := EuclideanSpace.single 2 1

theorem north_norm : ‖north‖ = 1 := by simp [north]

theorem north_inner (x : Vel) : inner ℝ north x = x 2 := by
  simp [north,PiLp.inner_apply]

theorem axis_section {e : Vel} (he : ‖e‖ = 1) :
    ∃ v : ℝ → Vel, Measurable v ∧ ∀ p ∈ Icc (0:ℝ) 1,
      ‖v p‖ = 1 ∧ (1 - inner ℝ e (v p))/2 = p := by
  obtain ⟨R,hR⟩ := unit_transitive (north_norm.trans he.symm)
  let w (p : ℝ) : Vel := !₂[2*Real.sqrt (p*(1-p)),0,1-2*p]
  have hc : Continuous w := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
      (f := fun p => ![2*Real.sqrt (p*(1-p)),0,1-2*p]) ?_
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  refine ⟨fun p => R (w p), (R.continuous.comp hc).measurable, ?_⟩
  intro p h
  have hq := Real.sq_sqrt (mul_nonneg h.1 (sub_nonneg.mpr h.2))
  rw [R.norm_map,← hR,R.inner_map_map,north_inner]
  constructor
  · have hsq : ‖w p‖^2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [PiLp.inner_apply,Fin.sum_univ_three,Real.inner_apply]
      change 2*Real.sqrt (p*(1-p)) * (2*Real.sqrt (p*(1-p))) + 0*0 + (1-2*p)*(1-2*p) = 1
      linear_combination 4*hq
    nlinarith only [hsq,norm_nonneg (w p)]
  · change (1 - (1-2*p))/2 = p
    ring

end Kinetic
end
