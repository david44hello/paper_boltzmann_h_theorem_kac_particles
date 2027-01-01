module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.NoCutTailSettle
public import Kinetic.KacFreeCompact

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.NoCut
open Weak Kinetic.Kac Kinetic.Tail

variable {γ : ℝ} {b : ℝ → ℝ}

/-- Lemma 13.6 for all kernels of the class. -/
theorem compacts_all (hγ : 0 ≤ γ) (hb : Angular b) (ha : 0 < angularMoment b 2) : Compacts γ b := by
  intro M κ hκ g hg hm hD
  obtain ⟨p,hp,h,hh,h1,⟨m,hm0,u,θ,hθ,he⟩,hl⟩ := Free.settle_compact hκ hγ hb ha hg hm hD
  have hM : Admissible (maxwellian m u θ) := gaussian_weighted (fun b hb => gauss_int hb) _ _ hm0 hθ
  have hm1 : m = 1 := by
    rw [← (maxwell_moments u hθ hM).1,← h1]
    exact (integral_congr_ae he).symm
  subst hm1
  refine ⟨p,hp,u,θ,hθ,hl.congr fun n => integral_congr_ae ?_⟩
  filter_upwards [he] with v hv
  rw [hv]

/-- A state with a small production and a bounded third moment has nearly the least entropy. -/
theorem static_hard (h : Steep γ b) : Static γ b := static_of (compacts_all h.lo h.ang h.act) h

/-- A state with a small production and a given tail of the energy has nearly the least entropy. -/
theorem static_tail (hγ : 0 ≤ γ) (hb : Angular b) (ha : 0 < angularMoment b 2) {ε : ℝ} (hε : 0 < ε) (E H : ℝ)
    {η : ℕ → ℝ} (hη : Tendsto η atTop (𝓝 0)) : ∃ δ > (0:ℝ), ∀ g, BoundedData E H g → (∀ n, farHeat n g ≤ ENNReal.ofReal (η n)) →
      productionB (power γ b) g ≤ ENNReal.ofReal δ → entropy g ≤ entropy (associated g) + ε :=
  static_core (compacts_all hγ hb ha) hγ hb ha hε E H hη

/-- The entropy of each curve tends to its minimum, if for Maxwell molecules the tails of the energy are
uniformly small. -/
theorem settles_hard_of (h : Steep γ b) (hW : γ = 0 → WarmTails b) : Settles γ b :=
  settles_of (compacts_all h.lo h.ang h.act) h hW

end Kinetic.NoCut
end
