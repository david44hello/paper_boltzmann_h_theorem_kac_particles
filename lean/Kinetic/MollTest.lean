module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model
public import Kinetic.Landau
public import Kinetic.Moll

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

private lemma moll_contDiff (n : ℕ) (z : Pair) :
    ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (moll n z) := by
  have hb : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      ((bumpAt n).normed volume) := by
    apply ContDiffBump.contDiff_normed
  have hs : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : Pair => z - x) :=
    contDiff_const.sub contDiff_id
  exact hb.comp hs

private lemma moll_tsupport_subset (n : ℕ) (z : Pair) :
    tsupport (moll n z) ⊆ Metric.closedBall z (bumpAt n).rOut := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  have hx' : z - x ∈ Function.support ((bumpAt n).normed volume) := hx
  rw [ContDiffBump.support_normed_eq, Metric.mem_ball, dist_zero_right] at hx'
  rw [Metric.mem_closedBall, dist_eq_norm_sub']
  exact hx'.le

private lemma moll_hasCompactSupport (n : ℕ) (z : Pair) :
    HasCompactSupport (moll n z) := by
  change IsCompact (tsupport (moll n z))
  exact (isCompact_closedBall z (bumpAt n).rOut).of_isClosed_subset
    (isClosed_tsupport _) (moll_tsupport_subset n z)

private lemma moll_eventually_offAxis (z : Pair) (hz : z ∈ offAxis) :
    ∀ᶠ n in atTop, tsupport (moll n z) ⊆ offAxis := by
  have ho : IsOpen offAxis := by
    exact (isClosed_singleton : IsClosed ({0} : Set Vel)).isOpen_compl.preimage
      (continuous_snd : Continuous (Prod.snd : Pair → Vel))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hz)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hle : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hr : (bumpAt n).rOut < ε := by
    change 2 / ((n : ℝ) + 1) < ε
    apply (div_lt_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mpr
    rw [mul_comm ε]
    exact (div_lt_iff₀ hε).mp (by linarith)
  intro x hx
  apply hball
  exact Metric.mem_ball.mpr
    (lt_of_le_of_lt (Metric.mem_closedBall.mp (moll_tsupport_subset n z hx)) hr)

theorem moll_test (z : Pair) (hz : z ∈ offAxis) :
    ∀ᶠ n in atTop, ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (moll n z) ∧
      HasCompactSupport (moll n z) ∧ tsupport (moll n z) ⊆ offAxis := by
  filter_upwards [moll_eventually_offAxis z hz] with n hn
  exact ⟨moll_contDiff n z, moll_hasCompactSupport n z, hn⟩

end Kinetic
end
