module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model
public import Kinetic.LogMean
public import Kinetic.EntropyBound
public import Kinetic.MeanUpper
public import Kinetic.QuadSplit
public import Kinetic.MomentControl

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem quadratic_of_square {u M d : ℝ} (hm : 0 ≤ M) (hd : 0 ≤ d)
    (h : u^2 ≤ M*d) : quadratic u M ≤ ENNReal.ofReal d := by
  rcases hm.eq_or_lt with hM | hM
  · subst M
    have hu : u = 0 := by
      by_contra hne
      nlinarith only [h, hd, sq_pos_of_ne_zero hne]
    simp [quadratic, hu]
  · rw [quadratic_pos_formula hM]
    apply ENNReal.ofReal_le_ofReal
    exact (div_le_iff₀ hM).mpr (h.trans_eq (mul_comm M d))

theorem sum_quadratic_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u v m : α → ℝ} {f g : α → ℝ≥0∞} {C D : ℝ≥0∞} (hf : Measurable f)
    (hm : ∀ᵐ z ∂μ, 0 ≤ m z) (hu : ∀ᵐ z ∂μ, quadratic (u z) (m z) ≤ f z)
    (hv : ∀ᵐ z ∂μ, quadratic (v z) (m z) ≤ g z)
    (hi : (∫⁻ z, f z ∂μ) ≤ C) (hj : (∫⁻ z, g z ∂μ) ≤ D) :
    (∫⁻ z, quadratic (u z + v z) (m z) ∂μ) ≤ 2 * (C+D) := by
  calc
    _ ≤ ∫⁻ z, 2 * (f z + g z) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hm, hu, hv] with z hmz huz hvz
      exact (quadratic_split (x := u z) (y := v z) hmz).trans
        (mul_le_mul_of_nonneg_left (add_le_add huz hvz) (by positivity))
    _ = 2 * ((∫⁻ z, f z ∂μ) + ∫⁻ z, g z ∂μ) := by
      rw [lintegral_const_mul', lintegral_add_left hf] <;> simp
    _ ≤ 2 * (C+D) :=
      mul_le_mul_of_nonneg_left (add_le_add hi hj) (by positivity)

end Kinetic
end
