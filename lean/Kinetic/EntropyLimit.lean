module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

/-- Finite entropy at one time suffices once regularized differences converge. -/
theorem recover_anchor {T : ℝ} {H : ℝ → ℝ} {F : ℝ → Prop} {u : ℕ → ℝ → ℝ}
    {J : ℝ → ℝ → ℝ} (anchor : ∃ a ∈ Icc 0 T, F a)
    (finite : ∀ t ∈ Icc 0 T, F t → Tendsto (fun n => u n t) atTop (𝓝 (H t)))
    (infinite : ∀ t ∈ Icc 0 T, ¬ F t → Tendsto (fun n => u n t) atTop atTop)
    (diff : ∀ s t, 0 ≤ s → s < t → t ≤ T →
      Tendsto (fun n => u n t - u n s) atTop (𝓝 (J s t))) :
    (∀ t ∈ Icc 0 T, F t) ∧ ∀ s t, 0 ≤ s → s < t → t ≤ T → H t - H s = J s t := by
  obtain ⟨a, ha, hFa⟩ := anchor
  have hanchor := finite a ha hFa
  have hF : ∀ t ∈ Icc 0 T, F t := by
    intro t ht
    have hlim : ∃ l : ℝ, Tendsto (fun n => u n t) atTop (𝓝 l) := by
      rcases lt_trichotomy t a with h | rfl | h
      · refine ⟨H a - J t a, ?_⟩
        have heq : (fun n => u n t) =
            (fun n => u n a - (u n a - u n t)) := by
          funext n
          ring
        rw [heq]
        exact hanchor.sub (diff t a ht.1 h ha.2)
      · exact ⟨_, hanchor⟩
      · refine ⟨J a t + H a, ?_⟩
        have heq : (fun n => u n t) =
            (fun n => (u n t - u n a) + u n a) := by
          funext n
          ring
        rw [heq]
        exact (diff a t ha.1 h ht.2).add hanchor
    obtain ⟨l, hl⟩ := hlim
    by_contra hn
    have hnear : ∀ᶠ x in 𝓝 l, x < l + 1 :=
      Iio_mem_nhds (show l < l + 1 by linarith)
    have hlt : ∀ᶠ n in atTop, u n t < l + 1 := hl.eventually hnear
    have hge : ∀ᶠ n in atTop, l + 1 ≤ u n t :=
      (infinite t ht hn).eventually (eventually_ge_atTop (l + 1))
    obtain ⟨n, hnlt, hnge⟩ := (hlt.and hge).exists
    exact (not_lt_of_ge hnge) hnlt
  refine ⟨hF, ?_⟩
  intro s t hs hst ht
  have hs' : s ∈ Icc 0 T := ⟨hs, hst.le.trans ht⟩
  have ht' : t ∈ Icc 0 T := ⟨hs.trans hst.le, ht⟩
  exact tendsto_nhds_unique
    ((finite t ht' (hF t ht')).sub (finite s hs' (hF s hs')))
    (diff s t hs hst ht)

end Kinetic
end
