module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.TurnBudget
public import Kinetic.EntropyRecovery
public import Kinetic.EntropyLimit

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

def reciprocalWidth (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)
theorem reciprocalWidth_pos (n : ℕ) : 0 < reciprocalWidth n := by
  unfold reciprocalWidth
  positivity
theorem reciprocalWidth_le (n : ℕ) : reciprocalWidth n ≤ 1 := by
  unfold reciprocalWidth
  exact div_le_self zero_le_one (le_add_of_nonneg_left (by positivity))
theorem reciprocalWidth_limit : Tendsto reciprocalWidth atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

namespace TurnSystem
variable {X : Type*} [MeasurableSpace X] {ν : Measure X} [SFinite ν]
    {a B T : ℝ} (S : TurnSystem X ν a B)
    {f : Path} {U : Flux} {b : ℝ → ℝ}

/-- The fixed-width conclusion of the entropy regularization argument. -/
def fixedIdentity (f : Path) (T δ : ℝ) : Prop :=
  ∀ s t, 0 ≤ s → s < t → t ≤ T →
    entropy (smooth δ (f t)) - entropy (smooth δ (f s)) =
      (∫ τ in Ioc s t, ∫ r, S.J f δ (τ,r) ∂ν) / 4

/-- Preservation of the tested work by the angular change of variables. -/
def workIdentity (f : Path) (U : Flux) (T : ℝ) : Prop :=
  ∀ᵐ τ ∂volume.restrict (Ioc 0 T), Integrable (signedPower f U τ) collisionLaw →
    (∫ r, S.L f (τ,r) ∂ν) / 4 = powerAverage f U τ

theorem chain_from_fixed (ha : 0 < a) (hu : a ≤ 4) (hb : Angular b)
    (h : CurveB (power (-a) b) f U T) (hc : CrossFinite (power (-a) b) f U T)
    (h0 : ∃ t ∈ Icc 0 T, EntropyFinite (f t)) (hw : S.compares f U b T)
    (hw' : S.workIdentity f U T)
    (hδ : ∀ δ, 0 < δ → δ ≤ 1 → S.fixedIdentity f T δ) : ChainIdentity f U T := by
  let u (n : ℕ) (t : ℝ) := entropy (smooth (reciprocalWidth n) (f t))
  let j (s t : ℝ) := (workB f (-U) s t).toReal - (workB f U s t).toReal
  have hr (t : ℝ) (ht : t ∈ Icc 0 T) := recover_entropy (h.1.2.2.1 t ht)
    reciprocalWidth_pos reciprocalWidth_le reciprocalWidth_limit
  have hi (s t : ℝ) (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T) :
      Tendsto (fun n => u n t - u n s) atTop (𝓝 (j s t)) := by
    obtain ⟨_,_,hI,_,he⟩ := collision_work_identity hb h hc hs ht
    have hl := S.width_limit ha hu h.1 hs ht (S.active_of_curve hb h hw hs ht)
      (S.dissipation_budget hb h hw hc hs ht)
      reciprocalWidth_pos reciprocalWidth_limit
    have hx : (∫ τ in Ioc s t, ∫ r, S.L f (τ,r) ∂ν) / 4 = j s t := by
      rw [← integral_div, show j s t = _ from he.symm]
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc hs ht) hw', hI]
        with τ hwτ hIτ
      exact hwτ hIτ
    rw [← hx]
    refine (hl.div_const 4).congr' (Eventually.of_forall ?_)
    intro n
    exact (hδ _ (reciprocalWidth_pos n) (reciprocalWidth_le n) s t hs hst ht).symm
  obtain ⟨h₁,h₂⟩ := recover_anchor (u := u) (J := j) (H := fun t => entropy (f t))
    (F := fun t => EntropyFinite (f t)) h0 (fun t ht => (hr t ht).1)
      (fun t ht => (hr t ht).2) hi
  refine ⟨h₁,?_⟩
  intro s t hs hst ht
  obtain ⟨p,q⟩ := curve_work_finite hb h hc hs ht
  exact ⟨p,q,h₂ s t hs hst ht⟩

end TurnSystem

end Kinetic
end
