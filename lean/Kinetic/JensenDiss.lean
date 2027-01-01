module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.RotationCost
public import Kinetic.JensenIntegral

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem admissible_pair {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hf : diss 1 x y < ⊤) : (0 < x ∧ 0 < y) ∨ (x = 0 ∧ y = 0) := by
  by_cases h : x = y
  · rcases hx.eq_or_lt with hz | hz
    · exact Or.inr ⟨hz.symm, h.symm.trans hz.symm⟩
    · exact Or.inl ⟨hz, hz.trans_eq h⟩
  left
  have h0 : ¬(x = 0 ∨ y = 0) := by
    intro h0
    simp [diss, h, h0] at hf
  exact ⟨lt_of_le_of_ne hx (Ne.symm (not_or.mp h0).1), lt_of_le_of_ne hy (Ne.symm (not_or.mp h0).2)⟩

theorem diss_jensen {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F G : α → ℝ} (hf : Integrable F μ) (hg : Integrable G μ)
    (hmf : Measurable F) (hmg : Measurable G)
    (hp : ∀ z, 0 ≤ F z) (hq : ∀ z, 0 ≤ G z)
    (hF : 0 < ∫ z, F z ∂μ) (hG : 0 < ∫ z, G z ∂μ)
    (hfg : ∀ᵐ z ∂μ, (0 < F z ∧ 0 < G z) ∨ (F z = 0 ∧ G z = 0))
    {b : ℝ} (hb : 0 < b) :
    diss b (∫ z, F z ∂μ) (∫ z, G z ∂μ) ≤
      ∫⁻ z, ENNReal.ofReal (b * ((F z-G z)*Real.log (F z/G z))) ∂μ := by
  rw [positive_diss_eq hF hG]
  refine bound_of_finite_cost hb ((hmf.sub hmg).mul (hmf.div hmg).log)
    (ae_of_all _ fun z => j_nonneg (hp z) (hq z)) ?_
  intro hi
  exact mul_le_mul_of_nonneg_left (jensen_integral hf hg hF hG hfg hi
    (ae_of_all _ fun _ => le_rfl)) hb.le

theorem common_factor_pair {p x y : ℝ} (hp : 0 < p)
    (h : (0 < x ∧ 0 < y) ∨ (x = 0 ∧ y = 0)) :
    (0 < p*x ∧ 0 < p*y) ∨ (p*x = 0 ∧ p*y = 0) := by
  rcases h with h | h
  · exact Or.inl ⟨mul_pos hp h.1, mul_pos hp h.2⟩
  · simp [h.1, h.2]

end Kinetic
end
