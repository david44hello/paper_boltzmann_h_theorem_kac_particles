module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.MetricRelatedBound

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Transport

variable {γ E T : ℝ} {b : ℝ → ℝ} {φ ψ : Density} {f g : Path} {m : ℝ → ℝ}
variable {P : Lift γ b E T f g m} {U V : Space T} {d e : ℝ → ℝ}

def spanTests (P : Lift γ b E T f g m) : Submodule ℝ (Space T) where
  carrier := {U | ∃ d, Related P U d}
  zero_mem' := ⟨0,related_zero P⟩
  add_mem' := by
    rintro U V ⟨d,h⟩ ⟨e,k⟩
    exact ⟨d+e,h.add k⟩
  smul_mem' := by
    rintro c U ⟨d,h⟩
    exact ⟨c • d,h.scale c⟩

theorem Lift.representer (P : Lift γ b E T f g m) (afp : Reshetnyak) :
    ∃ H : Space T, (∀ᵐ t ∂times T, fiber H t ≤ rootSpeed m t) ∧
      ∀ U d, Related P U d → inner ℝ H U = ∫ t, d t ∂times T := by
  let S := spanTests P
  have hs (x : S) : ∃ d, Related P (x : Space T) d := x.property
  choose D hd using hs
  let I (x : S) := ∫ t, D x t ∂times T
  have he (x : S) {r : ℝ → ℝ} (h : Related P (x : Space T) r) :
      I x = ∫ t, r t ∂times T := integral_congr_ae ((hd x).unique h afp)
  let L : S →ₗ[ℝ] ℝ :=
    { toFun := I
      map_add' := by
        intro x y
        refine (he (x+y) ((hd x).add (hd y))).trans ?_
        exact integral_add (hd x).1 (hd y).1
      map_smul' := by
        intro c x
        refine (he (c • x) ((hd x).scale c)).trans ?_
        exact integral_const_mul c (D x) }
  have hL (x : S) : L x ≤ boundPair (rootSpeed m) (x : Space T) := by
    refine integral_mono_ae (hd x).1 (boundPair_int P.root_mem x) ?_
    filter_upwards [(hd x).bound afp] with t h
    exact (le_abs_self _).trans h
  have hp (t : ℝ) : 0 ≤ rootSpeed m t := Real.sqrt_nonneg _
  obtain ⟨H,hH,hb⟩ := extend_functional P.root_mem hp S L hL
  refine ⟨H,point_bound P.root_mem hp hb,?_⟩
  intro U d h
  let x : S := ⟨U,d,h⟩
  exact (hH x).trans (he x h)

end Transport

end Kinetic
end
