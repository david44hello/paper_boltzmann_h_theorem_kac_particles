module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem cosine_to_p {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ u in Ioo (-1:ℝ) 1, g ((1-u)/2)) / 2 = ∫⁻ p in Ioo (0:ℝ) 1, g p := by
  have he : (fun u : ℝ => (1-u)/2) '' Ioo (-1:ℝ) 1 = Ioo 0 1 := by
    ext p
    constructor
    · rintro ⟨u,⟨h₁,h₂⟩,rfl⟩
      constructor <;> linarith
    · rintro ⟨h₁,h₂⟩
      exact ⟨1-2*p,⟨by linarith,by linarith⟩,by ring⟩
  have hi : InjOn (fun u : ℝ => (1-u)/2) (Ioo (-1) 1) := by
    intro x _ y _ h
    linarith
  have hd : ∀ u ∈ Ioo (-1:ℝ) 1, HasDerivWithinAt (fun u : ℝ => (1-u)/2)
      (-1/2) (Ioo (-1) 1) u := fun u _ =>
    (((hasDerivAt_id' u).const_sub 1).div_const 2).hasDerivWithinAt
  rw [← he, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hd hi g]
  have hm : Measurable (fun u : ℝ => g ((1-u)/2)) := hg.comp (by fun_prop)
  have h₂ : ENNReal.ofReal |(-1:ℝ)/2| = (2:ℝ≥0∞)⁻¹ := by
    rw [abs_of_neg (by norm_num),show -((-1:ℝ)/2) = (2:ℝ)⁻¹ by norm_num,
      ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  rw [lintegral_const_mul _ hm, h₂, ENNReal.div_eq_inv_mul]

end Kinetic
end
