module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model
public import Kinetic.Landau

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem offAxis_exhaustion :
    ∃ K : ℕ → Set Pair, (∀ n, IsCompact (K n)) ∧ (∀ n, K n ⊆ offAxis) ∧
      (∀ z ∈ offAxis, ∃ n, K n ∈ 𝓝 z) ∧
      (∀ s : Set Pair, IsCompact s → s ⊆ offAxis → ∃ n, s ⊆ K n) := by
  let K : ℕ → Set Pair := fun n =>
    Metric.closedBall (0 : Pair) (n : ℝ) ∩ {z : Pair | (1 : ℝ) ≤ ((n : ℝ) + 1) * ‖z.2‖}
  let U : ℕ → Set Pair := fun n =>
    Metric.ball (0 : Pair) (n : ℝ) ∩ {z : Pair | (1 : ℝ) < ((n : ℝ) + 1) * ‖z.2‖}
  have hK_compact : ∀ n, IsCompact (K n) := fun n =>
    (isCompact_closedBall (0 : Pair) (n : ℝ)).inter_right
      (isClosed_le continuous_const (continuous_const.mul (continuous_norm.comp continuous_snd)))
  have hK_sub : ∀ n, K n ⊆ offAxis := by
    intro n z hz
    show z.2 ≠ 0
    intro h0
    have h1 : (1 : ℝ) ≤ ((n : ℝ) + 1) * ‖z.2‖ := hz.2
    rw [h0, norm_zero, mul_zero] at h1
    linarith
  have hU_open : ∀ n, IsOpen (U n) := fun n =>
    Metric.isOpen_ball.inter
      (isOpen_lt continuous_const (continuous_const.mul (continuous_norm.comp continuous_snd)))
  have hU_sub_K : ∀ n, U n ⊆ K n := fun n z hz =>
    ⟨Metric.ball_subset_closedBall hz.1, (show (1:ℝ) < ((n:ℝ)+1)*‖z.2‖ from hz.2).le⟩
  have hK_mono : Monotone K := by
    intro m n hmn z hz
    have hmn' : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
    refine ⟨Metric.closedBall_subset_closedBall hmn' hz.1, ?_⟩
    have h1 : (1 : ℝ) ≤ ((m : ℝ) + 1) * ‖z.2‖ := hz.2
    have h2 : ((m : ℝ) + 1) * ‖z.2‖ ≤ ((n : ℝ) + 1) * ‖z.2‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg z.2)
    exact le_trans h1 h2
  have hU_cover : ∀ z ∈ offAxis, ∃ n, z ∈ U n := by
    intro z hz
    have hz' : z.2 ≠ 0 := hz
    have hpos : 0 < ‖z.2‖ := norm_pos_iff.mpr hz'
    obtain ⟨n, hn⟩ := exists_nat_gt (max ‖z‖ ‖z.2‖⁻¹)
    refine ⟨n, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right]
      exact lt_of_le_of_lt (le_max_left _ _) hn
    · have hlt : ‖z.2‖⁻¹ < (n : ℝ) + 1 := by
        have := lt_of_le_of_lt (le_max_right _ _) hn
        linarith
      have hmul := mul_lt_mul_of_pos_right hlt hpos
      rw [inv_mul_cancel₀ (ne_of_gt hpos)] at hmul
      exact hmul
  refine ⟨K, hK_compact, hK_sub, ?_, ?_⟩
  · intro z hz
    obtain ⟨n, hzn⟩ := hU_cover z hz
    exact ⟨n, Filter.mem_of_superset ((hU_open n).mem_nhds hzn) (hU_sub_K n)⟩
  · intro s hs hsub
    have hcov : s ⊆ ⋃ n, U n := by
      intro z hzs
      obtain ⟨n, hzn⟩ := hU_cover z (hsub hzs)
      exact Set.mem_iUnion.mpr ⟨n, hzn⟩
    obtain ⟨t, ht⟩ := hs.elim_finite_subcover U hU_open hcov
    refine ⟨t.sup id, fun z hzs => ?_⟩
    obtain ⟨n, hnt, hzn⟩ := Set.mem_iUnion₂.mp (ht hzs)
    have hle : id n ≤ t.sup id := Finset.le_sup hnt
    exact hK_mono hle (hU_sub_K n hzn)

end Kinetic
end
