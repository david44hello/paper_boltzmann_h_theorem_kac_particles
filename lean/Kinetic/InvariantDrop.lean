module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.SymmetryKernel
public import Kinetic.TurnKernel

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

private def clipDrop (n : ℕ) (x : ℝ) : ℝ := max (-(n:ℝ)) (min (n:ℝ) x)

private theorem clipDrop_nonexpansive (n : ℕ) (x y : ℝ) :
    ‖clipDrop n x - clipDrop n y‖ ≤ ‖x - y‖ := by
  have mono (a b : ℝ) (h : a ≤ b) :
      0 ≤ clipDrop n b - clipDrop n a ∧ clipDrop n b - clipDrop n a ≤ b-a := by
    unfold clipDrop
    constructor
    · exact sub_nonneg.mpr (max_le_max le_rfl (min_le_min le_rfl h))
    have hi : min (n:ℝ) b ≤ min (n:ℝ) a + (b-a) := by
      rcases le_total (n:ℝ) a with hx|hx
      · rw [min_eq_left hx]
        linarith [min_le_left (n:ℝ) b]
      · rw [min_eq_right hx]
        linarith [min_le_right (n:ℝ) b]
    rw [sub_le_iff_le_add]
    exact max_le (by linarith [le_max_left (-(n:ℝ)) (min (n:ℝ) a)])
      (by linarith [le_max_right (-(n:ℝ)) (min (n:ℝ) a)])
  rw [Real.norm_eq_abs,Real.norm_eq_abs]
  rcases le_total y x with h|h
  · rw [abs_of_nonneg (mono _ _ h).1,abs_of_nonneg (sub_nonneg.mpr h)]
    exact (mono _ _ h).2
  · rw [abs_sub_comm,abs_sub_comm x,abs_of_nonneg (mono _ _ h).1,
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact (mono _ _ h).2

private theorem clipDrop_eventually (x : ℝ) : ∀ᶠ n : ℕ in atTop, clipDrop n x = x := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |x|)] with n hn
  exact (max_eq_right (show -(n:ℝ) ≤ min (n:ℝ) x from le_min (by linarith [abs_nonneg x])
    (abs_le.mp hn).1)).trans (min_eq_right (abs_le.mp hn).2)

/-- The rotation difference has zero integral even when the two terms separately
need not be integrable. The balls used in the exhaustion are invariant. -/
theorem rotation_difference_zero {F : Pair → ℝ} (R : Vel ≃ₗᵢ[ℝ] Vel)
    (hm : Measurable F) (hi : Integrable (fun z => F (turn R z) - F z)) :
    (∫ z, F (turn R z) - F z) = 0 := by
  let G (n : ℕ) : Pair → ℝ := (Metric.closedBall 0 (n:ℝ)).indicator (fun z => clipDrop n (F z))
  have hG (n : ℕ) : Integrable (G n) := by
    apply (integrable_indicator_iff measurableSet_closedBall).mpr
    have hc : Measurable (fun z => clipDrop n (F z)) :=
      measurable_const.max (measurable_const.min hm)
    refine (integrableOn_const (measure_closedBall_lt_top.ne) (C := (n:ℝ))).mono'
      hc.aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _,max_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (min_le_left _ _)⟩
  have hnot (z : Pair) : ‖turn R z‖ = ‖z‖ := by
    simp only [turn,Prod.norm_def,R.norm_map]
  have hRG (n : ℕ) : Integrable (fun z => G n (turn R z)) :=
    (turn_preserves R).integrable_comp_of_integrable (hG n)
  have ht : Tendsto (fun n => ∫ z, G n (turn R z) - G n z) atTop
      (𝓝 (∫ z, F (turn R z) - F z)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => ‖F (turn R z) - F z‖)
      (fun n => ((hRG n).sub (hG n)).aestronglyMeasurable) hi.norm ?_ ?_
    · intro n
      filter_upwards with z
      simp only [G,Set.indicator,Metric.mem_closedBall,dist_zero_right,hnot]
      split
      · exact clipDrop_nonexpansive _ _ _
      · simp
    · filter_upwards with z
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [clipDrop_eventually (F (turn R z)),clipDrop_eventually (F z),
        tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖z‖)] with n h₁ h₂ h₃
      simp [G,Set.indicator,Metric.mem_closedBall,hnot,h₁,h₂,h₃]
  have he (n) : (∫ z, G n (turn R z) - G n z) = 0 := by
    rw [integral_sub (hRG n) (hG n),rotate_integral,sub_self]
  simp_rw [he] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

end Kinetic
end
