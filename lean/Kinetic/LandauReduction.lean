module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.LandauSigned
public import Kinetic.LandauSharp

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic


theorem landau_chain_of_dual {a T : ℝ} (ha : 0 < a) (hu : a ≤ 4)
    (hdual : ∀ f V, CurveL (-a) f V T → ∀ δ, 0 < δ → δ ≤ 1 → LandauDual δ f V T) :
    ChainRuleL (-a) T := by
  intro f V h hc h0 G hg
  let u (n : ℕ) (t : ℝ) := entropy (smooth (reciprocalWidth n) (f t))
  let j (s t : ℝ) := (workL f V G s t).toReal - (workL f (-V) G s t).toReal
  have hr (t : ℝ) (ht : t ∈ Icc 0 T) := recover_entropy (h.1.2.2.1 t ht)
    reciprocalWidth_pos reciprocalWidth_le reciprocalWidth_limit
  have hi (s t : ℝ) (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T) :
      workL f V G s t < ⊤ ∧ workL f (-V) G s t < ⊤ ∧
      Tendsto (fun n => u n t - u n s) atTop (𝓝 (j s t)) := by
    have hlim := landau_width_time ha hu h hc hg hs ht
    have hsum := tendsto_finsetSum Finset.univ (fun i _ => (hlim i).2)
    have he := workL_signed_integral h.1.2.1 h.2.1 (selected_measurable h.1.2.1)
      (fun i => (hlim i).1)
    obtain ⟨hp,hn⟩ := workL_selected h hg hs ht
    unfold j
    rw [hp,hn,← he.2.2]
    refine ⟨he.1,he.2.1,(hsum.const_mul 2).congr' (Eventually.of_forall ?_)⟩
    intro n
    exact (landau_fixed_of_dual ha hu (reciprocalWidth_pos n) (reciprocalWidth_le n) h
      (hdual f V h _ (reciprocalWidth_pos n) (reciprocalWidth_le n)) s t hs hst ht).symm
  obtain ⟨h₁,h₂⟩ := recover_anchor (u := u) (J := j) (H := fun t => entropy (f t))
    (F := fun t => EntropyFinite (f t)) h0 (fun t ht => (hr t ht).1)
      (fun t ht => (hr t ht).2) (fun s t hs hst ht => (hi s t hs hst ht).2.2)
  refine ⟨h₁,?_⟩
  intro s t hs hst ht
  exact ⟨(hi s t hs hst ht).1,(hi s t hs hst ht).2.1,h₂ s t hs hst ht⟩

end Kinetic
end
