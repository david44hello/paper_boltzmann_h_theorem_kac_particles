module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.RadialSwap
public import Kinetic.RadialLoss
public import Kinetic.RadialTesting

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Radial

variable {γ T : ℝ} {g : Path}

def side (γ : ℝ) (b : Bool) (u : Density) (z : Collision) :=
  ‖z.1.2‖^γ * if b then outgoing u z else incoming u z

theorem side_meas (hm : Measurable (Function.uncurry g)) (γ : ℝ) (b : Bool) :
    Measurable (fun p : ℝ × Collision => side γ b (g p.1) p.2) := by
  obtain ⟨h,h₁,h₂⟩ := joint_inputs (γ := γ) (b := fun _ => 1) measurable_const hm
  simp only [rate_one] at h
  cases b
  · exact h.mul h₁
  · exact h.mul h₂

theorem side_to_collision (γ : ℝ) (b : Bool) (u : Density) (v : Vel) :
    Matter.collision (Matter.power γ) u b v =
      ∫⁻ w : Vel, ∫⁻ σ, ENNReal.ofReal (side γ b u (raw.symm (v,w,σ))) ∂sphereLaw := by
  simp only [Matter.collision,side,raw_outgoing,raw_incoming]
  rfl

theorem rate_meas (hm : Measurable (Function.uncurry g)) (γ : ℝ) (b : Bool) :
    Measurable (fun z : Slab => Matter.collision (Matter.power γ) (g z.1) b z.2) := by
  let : IsProbabilityMeasure sphereLaw := ⟨sphere_univ⟩
  have hm' : Measurable (fun p : (Slab × Vel) × Direction =>
      (p.1.1.1, raw.symm (p.1.1.2,p.1.2,p.2))) :=
    measurable_fst.fst.fst.prodMk (raw.symm.measurable.comp (by fun_prop))
  have h : Measurable (fun p : (Slab × Vel) × Direction =>
      ENNReal.ofReal (side γ b (g p.1.1.1) (raw.symm (p.1.1.2,p.1.2,p.2)))) :=
    ((side_meas hm γ b).comp hm').ennreal_ofReal
  simp_rw [side_to_collision]
  exact (h.lintegral_prod_right' (ν := sphereLaw)).lintegral_prod_right'

theorem source_meas (hm : Measurable (Function.uncurry g)) (γ : ℝ) :
    Measurable (source γ g) :=
  (rate_meas hm γ true).ennreal_toReal.sub (rate_meas hm γ false).ennreal_toReal

end Radial

end Kinetic
end
