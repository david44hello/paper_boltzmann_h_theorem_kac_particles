module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.DampingSquare
public import Kinetic.MomentControl
public import Kinetic.PointCancellation

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

/-- The common weighted mass cancels without an inverse power of that mass in the
constant. Only the finite-dissipation case is used, including two zero inputs. -/
theorem gaussian_cancel_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {m d u : α → ℝ} {X Y q : ℝ}
    (hq : 0 < q) (hm : Integrable m μ) (hd : Integrable d μ)
    (hm₀ : ∀ᵐ x ∂μ, 0 ≤ m x) (hd₀ : ∀ᵐ x ∂μ, 0 ≤ d x)
    (hN : 0 < ∫ x, m x ∂μ)
    (hu : AEStronglyMeasurable u μ)
    (control : ∀ᵐ x ∂μ, (u x)^2 ≤ m x * d x)
    (difference : X-Y = q * ∫ x, u x ∂μ)
    (hX : q * (∫ x, m x ∂μ) ≤ X) (hY : q * (∫ x, m x ∂μ) ≤ Y) :
    (X-Y) * Real.log (X/Y) ≤ q * ∫ x, d x ∂μ := by
  obtain ⟨_, cs⟩ := weak_change_integrable hm hd hm₀ hd₀ hu control
  have hb : (∫ x, u x ∂μ)^2 ≤ (∫ x, m x ∂μ) * ∫ x, d x ∂μ :=
    le_trans (by
      rw [← sq_abs (∫ x, u x ∂μ)]
      exact pow_le_pow_left₀ (abs_nonneg _) abs_integral_le_integral_abs 2) cs
  apply cancel_mass hN hq hX hY
  rw [difference, mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left hb (sq_nonneg _)

theorem point_control {δ : ℝ} (hδ : 0 < δ) (h k : Vel) (hk : ‖k‖ ≤ δ)
    {x y p : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hfin : diss 1 x y < ⊤) :
    (p * radialFactor δ h * (Real.cosh (crossArg δ k h) - 1) * (x-y))^2 ≤
      (p * radialFactor δ h * ((x+y)/2)) *
        (p * (‖k‖ / δ)^4 * momentWeight (‖h‖/δ) * ((x-y) * Real.log (x/y))) := by
  by_cases hxy : x = y
  · simp [hxy]
  have hx' : 0 < x := lt_of_le_of_ne hx (by
    intro he
    rw [diss, if_neg (not_or.mpr ⟨one_ne_zero, hxy⟩), if_pos (Or.inl he.symm)] at hfin
    exact lt_irrefl _ hfin)
  have hy' : 0 < y := lt_of_le_of_ne hy (by
    intro he
    rw [diss, if_neg (not_or.mpr ⟨one_ne_zero, hxy⟩), if_pos (Or.inr he.symm)] at hfin
    exact lt_irrefl _ hfin)
  have e := mul_le_mul_of_nonneg_left (gaussian_point_square hδ h k hk hx' hy') (sq_nonneg p)
  simp only [mul_pow, sq_abs] at e
  convert e using 1 <;> ring
end Kinetic
end
