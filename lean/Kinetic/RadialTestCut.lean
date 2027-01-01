module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model
public import Kinetic.TangentRotations
public import Kinetic.TestRotLimit

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

open scoped ContDiff

private def bump1D : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, by norm_num, by norm_num⟩

/-- Smooth cuts that depend only on the two norms. -/
theorem radial_test_family :
    ∃ χ : ℕ → Pair → ℝ, (∀ n, ContDiff ℝ ∞ (χ n)) ∧
      (∀ n, HasCompactSupport (χ n)) ∧ (∀ n, tsupport (χ n) ⊆ offAxis) ∧
      (∀ n z, χ n z ∈ Icc (0:ℝ) 1) ∧
      (∀ z ∈ offAxis, Tendsto (fun n => χ n z) atTop (𝓝 1)) ∧
      ∀ n (c k l : Vel), ‖l‖ = ‖k‖ → χ n (c,l) = χ n (c,k) := by
  let χ : ℕ → Pair → ℝ := fun n z =>
    bump1D (((n : ℝ) + 1)⁻¹ * ‖z.1‖ ^ 2) *
    bump1D (((n : ℝ) + 1)⁻¹ * ‖z.2‖ ^ 2) *
    (1 - bump1D (((n : ℝ) + 1) * ‖z.2‖ ^ 2))
  have hB_smooth : ContDiff ℝ ∞ bump1D := bump1D.contDiff
  have h_smooth : ∀ n, ContDiff ℝ ∞ (χ n) := by
    intro n
    have h1 : ContDiff ℝ ∞ fun z : Pair => ‖z.1‖ ^ 2 :=
      (contDiff_norm_sq ℝ).comp contDiff_fst
    have h2 : ContDiff ℝ ∞ fun z : Pair => ‖z.2‖ ^ 2 :=
      (contDiff_norm_sq ℝ).comp contDiff_snd
    exact ((hB_smooth.comp (contDiff_const.mul h1)).mul
      (hB_smooth.comp (contDiff_const.mul h2))).mul
      (contDiff_const.sub (hB_smooth.comp (contDiff_const.mul h2)))
  refine ⟨χ, h_smooth, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    let R : ℝ := 2 * ((n : ℝ) + 1) + 1
    have hK : IsCompact (Metric.closedBall (0 : Vel) R ×ˢ Metric.closedBall (0 : Vel) R) :=
      (isCompact_closedBall (0 : Vel) R).prod (isCompact_closedBall (0 : Vel) R)
    refine HasCompactSupport.of_support_subset_isCompact hK fun z hz => ?_
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hB1 : bump1D (((n : ℝ) + 1)⁻¹ * ‖z.1‖ ^ 2) ≠ 0 := by
      intro h0
      apply hz
      simp [χ, h0]
    have hB2 : bump1D (((n : ℝ) + 1)⁻¹ * ‖z.2‖ ^ 2) ≠ 0 := by
      intro h0
      apply hz
      simp [χ, h0]
    have h1 : ((n : ℝ) + 1)⁻¹ * ‖z.1‖ ^ 2 ∈ Function.support bump1D := hB1
    rw [bump1D.support_eq, mem_ball_zero_iff, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h1
    have h1' : ‖z.1‖ ^ 2 < 2 * ((n : ℝ) + 1) := by
      have h1'' : ((n : ℝ) + 1)⁻¹ * ‖z.1‖ ^ 2 < 2 := h1
      have hmul := mul_lt_mul_of_pos_left h1'' hpos
      rwa [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul, mul_comm ((n : ℝ) + 1) 2] at hmul
    have h2 : ((n : ℝ) + 1)⁻¹ * ‖z.2‖ ^ 2 ∈ Function.support bump1D := hB2
    rw [bump1D.support_eq, mem_ball_zero_iff, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h2
    have h2' : ‖z.2‖ ^ 2 < 2 * ((n : ℝ) + 1) := by
      have h2'' : ((n : ℝ) + 1)⁻¹ * ‖z.2‖ ^ 2 < 2 := h2
      have hmul := mul_lt_mul_of_pos_left h2'' hpos
      rwa [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul, mul_comm ((n : ℝ) + 1) 2] at hmul
    have h1R : ‖z.1‖ ≤ R := by
      dsimp only [R]
      nlinarith [sq_nonneg (‖z.1‖ - 1), norm_nonneg z.1]
    have h2R : ‖z.2‖ ≤ R := by
      dsimp only [R]
      nlinarith [sq_nonneg (‖z.2‖ - 1), norm_nonneg z.2]
    exact ⟨mem_closedBall_zero_iff.mpr h1R, mem_closedBall_zero_iff.mpr h2R⟩
  · intro n
    let C : Set Pair := {z : Pair | (1 : ℝ) ≤ ((n : ℝ) + 1) * ‖z.2‖ ^ 2}
    have hC_closed : IsClosed C :=
      isClosed_le continuous_const
        (continuous_const.mul ((continuous_norm.comp continuous_snd).pow 2))
    have hsupp : Function.support (χ n) ⊆ C := by
      intro z hz
      have h3 : 1 - bump1D (((n : ℝ) + 1) * ‖z.2‖ ^ 2) ≠ 0 := by
        intro h0
        apply hz
        simp [χ, h0]
      have hne1 : bump1D (((n : ℝ) + 1) * ‖z.2‖ ^ 2) ≠ 1 := by
        intro h1
        apply h3
        linarith
      by_contra hle
      have hlt : ((n : ℝ) + 1) * ‖z.2‖ ^ 2 < 1 := not_le.mp hle
      apply hne1
      apply bump1D.one_of_mem_closedBall
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact hlt.le
    have hC_sub : C ⊆ offAxis := by
      intro z hz h0
      have h1 : (1 : ℝ) ≤ ((n : ℝ) + 1) * ‖z.2‖ ^ 2 := hz
      rw [h0, norm_zero, zero_pow two_ne_zero, mul_zero] at h1
      linarith
    exact (closure_minimal hsupp hC_closed).trans hC_sub
  · intro n z
    have ha0 : 0 ≤ bump1D (((n : ℝ) + 1)⁻¹ * ‖z.1‖ ^ 2) := bump1D.nonneg
    have ha1 : bump1D (((n : ℝ) + 1)⁻¹ * ‖z.1‖ ^ 2) ≤ 1 := bump1D.le_one
    have hb0 : 0 ≤ bump1D (((n : ℝ) + 1)⁻¹ * ‖z.2‖ ^ 2) := bump1D.nonneg
    have hb1 : bump1D (((n : ℝ) + 1)⁻¹ * ‖z.2‖ ^ 2) ≤ 1 := bump1D.le_one
    have hc0 : 0 ≤ 1 - bump1D (((n : ℝ) + 1) * ‖z.2‖ ^ 2) := by
      have : bump1D (((n : ℝ) + 1) * ‖z.2‖ ^ 2) ≤ 1 := bump1D.le_one
      linarith
    have hc1 : 1 - bump1D (((n : ℝ) + 1) * ‖z.2‖ ^ 2) ≤ 1 := by
      have : 0 ≤ bump1D (((n : ℝ) + 1) * ‖z.2‖ ^ 2) := bump1D.nonneg
      linarith
    have hab0 : 0 ≤ bump1D (((n : ℝ) + 1)⁻¹ * ‖z.1‖ ^ 2) *
        bump1D (((n : ℝ) + 1)⁻¹ * ‖z.2‖ ^ 2) := mul_nonneg ha0 hb0
    have hab1 : bump1D (((n : ℝ) + 1)⁻¹ * ‖z.1‖ ^ 2) *
        bump1D (((n : ℝ) + 1)⁻¹ * ‖z.2‖ ^ 2) ≤ 1 := by nlinarith
    exact ⟨mul_nonneg hab0 hc0, by dsimp only [χ]; nlinarith⟩
  · intro z hz
    have hk_pos : 0 < ‖z.2‖ ^ 2 := by
      have hk : 0 < ‖z.2‖ := norm_pos_iff.mpr hz
      positivity
    obtain ⟨N₁, hN₁⟩ := exists_nat_ge (‖z.1‖ ^ 2)
    obtain ⟨N₂, hN₂⟩ := exists_nat_ge (‖z.2‖ ^ 2)
    obtain ⟨N₃, hN₃⟩ := exists_nat_ge (2 / ‖z.2‖ ^ 2)
    let N : ℕ := max N₁ (max N₂ N₃)
    refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩)
    have hn1 : (N₁ : ℝ) ≤ n := Nat.cast_le.mpr (le_trans (le_max_left _ _) hn)
    have hn2 : (N₂ : ℝ) ≤ n :=
      Nat.cast_le.mpr (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn)
    have hn3 : (N₃ : ℝ) ≤ n :=
      Nat.cast_le.mpr (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn)
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h1 : bump1D (((n : ℝ) + 1)⁻¹ * ‖z.1‖ ^ 2) = 1 := by
      apply bump1D.one_of_mem_closedBall
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left
        (by linarith : ‖z.1‖ ^ 2 ≤ (n : ℝ) + 1) (inv_nonneg.mpr hpos.le)
      rwa [inv_mul_cancel₀ hpos.ne'] at hmul
    have h2 : bump1D (((n : ℝ) + 1)⁻¹ * ‖z.2‖ ^ 2) = 1 := by
      apply bump1D.one_of_mem_closedBall
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left
        (by linarith : ‖z.2‖ ^ 2 ≤ (n : ℝ) + 1) (inv_nonneg.mpr hpos.le)
      rwa [inv_mul_cancel₀ hpos.ne'] at hmul
    have h3 : bump1D (((n : ℝ) + 1) * ‖z.2‖ ^ 2) = 0 := by
      have hle : 2 ≤ ((n : ℝ) + 1) * ‖z.2‖ ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_right
          (by linarith : 2 / ‖z.2‖ ^ 2 ≤ (n : ℝ) + 1) hk_pos.le
        rwa [div_mul_cancel₀ _ hk_pos.ne'] at hmul
      by_contra hne
      have hm : ((n : ℝ) + 1) * ‖z.2‖ ^ 2 ∈ Function.support bump1D := hne
      rw [bump1D.support_eq, mem_ball_zero_iff, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hm
      have hm' : ((n : ℝ) + 1) * ‖z.2‖ ^ 2 < 2 := hm
      linarith
    simp [χ, h1, h2, h3]
  · intro n c k l h
    simp only [χ,h]

theorem radial_test_cut :
    ∃ χ : ℕ → Pair → ℝ, (∀ n, ContDiff ℝ ∞ (χ n)) ∧
      (∀ n, HasCompactSupport (χ n)) ∧ (∀ n, tsupport (χ n) ⊆ offAxis) ∧
      (∀ n z, χ n z ∈ Icc (0:ℝ) 1) ∧
      (∀ z ∈ offAxis, Tendsto (fun n => χ n z) atTop (𝓝 1)) ∧
      ∀ n z i, rotationD (χ n) z i = 0 := by
  obtain ⟨χ,h_smooth,h₂,h₃,h₄,h₅,h₆⟩ := radial_test_family
  refine ⟨χ,h_smooth,h₂,h₃,h₄,h₅,fun n z i => ?_⟩
  obtain ⟨R,hR,hd,_⟩ := tangent_rotations i
  have h₁ := rotation_derivative ((h_smooth n).differentiable (by simp)) i R hR hd z
  have he : (fun t => χ n (z.1,R t z.2)) = fun _ => χ n z := by
    funext t
    exact h₆ n z.1 z.2 _ ((R t).norm_map _)
  rw [he] at h₁
  exact h₁.unique (hasDerivAt_const 0 (χ n z))

end Kinetic
end
