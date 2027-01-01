module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model
public import Kinetic.LogMean
public import Kinetic.EntropyBound
public import Kinetic.MeanExp
public import Kinetic.ExpTangent

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem mean_support {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) :
    ∃ A B : ℝ, logMean X Y = A*X+B*Y ∧
      ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → logMean x y ≤ A*x+B*y := by
  let a : ℝ → ℝ := fun t =>
    Real.exp (t * Real.log X + (1-t) * Real.log Y) * t / X
  let b : ℝ → ℝ := fun t =>
    Real.exp (t * Real.log X + (1-t) * Real.log Y) * (1-t) / Y
  have ha : Continuous a := by
    unfold a
    fun_prop
  have hb : Continuous b := by
    unfold b
    fun_prop
  have hlin (x y : ℝ) :
      (∫ t : ℝ in (0:ℝ)..1, a t * x + b t * y) =
        (∫ t : ℝ in (0:ℝ)..1, a t) * x +
        (∫ t : ℝ in (0:ℝ)..1, b t) * y := by
    have hax : Continuous (fun t => a t * x) := ha.mul continuous_const
    have hby : Continuous (fun t => b t * y) := hb.mul continuous_const
    rw [intervalIntegral.integral_add (hax.intervalIntegrable 0 1)
      (hby.intervalIntegrable 0 1), intervalIntegral.integral_mul_const,
      intervalIntegral.integral_mul_const]
  refine ⟨(∫ t : ℝ in (0:ℝ)..1, a t),
    (∫ t : ℝ in (0:ℝ)..1, b t), ?_, ?_⟩
  · rw [mean_exp hX hY, ← hlin X Y]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only [a, b]
    rw [div_mul_cancel₀ _ hX.ne', div_mul_cancel₀ _ hY.ne']
    ring
  · intro x y hx hy
    rw [← hlin x y]
    by_cases hz : x = 0 ∨ y = 0
    · have hm : logMean x y = 0 := by
        by_cases he : x = y
        · rw [logMean, if_pos he]
          exact hz.elim (fun h => h) (fun h => he.trans h)
        · rw [logMean, if_neg he, if_pos hz]
      rw [hm]
      apply intervalIntegral.integral_nonneg (show (0 : ℝ) ≤ 1 by norm_num)
      intro t ht
      have hat : 0 ≤ a t := by
        unfold a
        exact div_nonneg (mul_nonneg (Real.exp_pos _).le ht.1) hX.le
      have hbt : 0 ≤ b t := by
        unfold b
        exact div_nonneg
          (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr ht.2)) hY.le
      exact add_nonneg (mul_nonneg hat hx) (mul_nonneg hbt hy)
    · have hx' : 0 < x :=
        lt_of_le_of_ne hx (fun h => hz (Or.inl h.symm))
      have hy' : 0 < y :=
        lt_of_le_of_ne hy (fun h => hz (Or.inr h.symm))
      have hc : Continuous (fun t : ℝ =>
          Real.exp (t * Real.log x + (1-t) * Real.log y)) := by
        fun_prop
      have hd : Continuous (fun t => a t * x + b t * y) :=
        (ha.mul continuous_const).add (hb.mul continuous_const)
      rw [mean_exp hx' hy']
      exact intervalIntegral.integral_mono_on zero_le_one
        (hc.intervalIntegrable 0 1) (hd.intervalIntegrable 0 1)
        (fun t ht => exponential_tangent hX hY hx' hy' ht)

end Kinetic
end
