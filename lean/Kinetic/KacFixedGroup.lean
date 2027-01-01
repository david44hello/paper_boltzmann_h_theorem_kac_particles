module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacFixedLimit

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac.Fixed
open Flow

/-! The limits are a semigroup of contractions on `L¹`. -/

variable {n : ℕ} {γ : ℝ} {b : ℝ → ℝ} {B : Kernel}

theorem orbit_add (hB : Mild B) (F : Space n) (s t : ℝ) : orbit hB F (s+t) = orbit hB (orbit hB F t) s := by
  have e : (s+t) • total (n := n) hB = s • total hB + t • total hB := ContinuousLinearMap.ext fun v => add_smul s t (total hB v)
  have hc : Commute (s • total (n := n) hB) (t • total hB) := by
    refine ContinuousLinearMap.ext fun v => ?_
    change s • total hB (t • total hB v) = t • total hB (s • total hB v)
    have e₁ (c : ℝ) (w : Space n) : c • w = (c:ℂ) • w := (Complex.coe_smul c w).symm
    rw [e₁ s,e₁ t,e₁ t,e₁ s,map_smul,map_smul,smul_smul,smul_smul,mul_comm]
  let : NormedAlgebra ℚ (Space n →L[ℂ] Space n) := .restrictScalars ℚ ℂ _
  unfold orbit
  rw [e,NormedSpace.exp_add_of_commute hc]; rfl

/-- A semigroup of contractions. -/
structure Semi (S : ℝ → Space n →L[ℂ] Space n) : Prop where
  zero : S 0 = 1
  add : ∀ s t, 0 ≤ s → 0 ≤ t → S (s+t) = S s ∘L S t
  contract : ∀ t, 0 ≤ t → ‖S t‖ ≤ 1

/-- The limit of the semigroups with a cut-off. -/
theorem group_exists (hb : Measurable b) : ∃ S : ℝ → Space n →L[ℂ] Space n, Semi S ∧
    ∀ t, 0 ≤ t → ∀ F, Tendsto (cutOrbit γ hb F t) atTop (𝓝 (S t F)) := by
  have hM (r : ℝ) := mild_cutoff (γ := γ) hb (r := ENNReal.ofReal r) ENNReal.ofReal_lt_top
  have hn (r t : ℝ) (ht : 0 ≤ t) (F : Space n) : ‖cutOrbit γ hb F t r‖ ≤ ‖F‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (total_contract (hM r) ht))
  have hlin (r t : ℝ) (F G : Space n) : cutOrbit γ hb (F+G) t r = cutOrbit γ hb F t r + cutOrbit γ hb G t r := map_add _ _ _
  have hsub (r t : ℝ) (F G : Space n) : cutOrbit γ hb (F-G) t r = cutOrbit γ hb F t r - cutOrbit γ hb G t r := map_sub _ _ _
  have hmul (r t : ℝ) (c : ℂ) (F : Space n) : cutOrbit γ hb (c•F) t r = c • cutOrbit γ hb F t r := map_smul _ _ _
  choose w hw using fun (t : {t : ℝ // 0 ≤ t}) (F : Space n) => cut_limit (γ := γ) hb F t.2
  let T (t : {t : ℝ // 0 ≤ t}) : Space n →L[ℂ] Space n := LinearMap.mkContinuous
    { toFun := w t
      map_add' := fun F G => tendsto_nhds_unique (hw t (F+G)) (((hw t F).add (hw t G)).congr fun r => (hlin r t F G).symm)
      map_smul' := fun c F => tendsto_nhds_unique (hw t (c•F)) (((hw t F).const_smul c).congr fun r => (hmul r t c F).symm) } 1 fun F => by
    rw [one_mul]
    exact le_of_tendsto (hw t F).norm (Eventually.of_forall fun r => hn r t t.2 F)
  have hT (t) (F : Space n) : T t F = w t F := rfl
  let S (t : ℝ) : Space n →L[ℂ] Space n := if ht : 0 ≤ t then T ⟨t,ht⟩ else 1
  have hS (t) (ht : 0 ≤ t) (F : Space n) : Tendsto (cutOrbit γ hb F t) atTop (𝓝 (S t F)) := by
    have e : S t = T ⟨t,ht⟩ := dif_pos ht
    rw [e,hT]; exact hw ⟨t,ht⟩ F
  refine ⟨S,⟨?_,fun s t hs ht => ?_,fun t ht => ?_⟩,hS⟩
  · refine ContinuousLinearMap.ext fun F => ?_
    exact tendsto_nhds_unique (hS 0 le_rfl F) (tendsto_const_nhds.congr fun r => (orbit_zero (hM r) F).symm)
  · refine ContinuousLinearMap.ext fun F => ?_
    refine tendsto_nhds_unique (hS (s+t) (add_nonneg hs ht) F) ?_
    have h₁ := hS s hs (S t F)
    have h₂ : Tendsto (fun r => cutOrbit γ hb (cutOrbit γ hb F t r - S t F) s r) atTop (𝓝 0) :=
      squeeze_zero_norm (fun r => hn r s hs _) (tendsto_iff_norm_sub_tendsto_zero.mp (hS t ht F))
    have h₃ := h₂.add h₁
    rw [zero_add] at h₃
    refine h₃.congr fun r => ?_
    rw [hsub,sub_add_cancel]
    exact (orbit_add (hM r) F s t).symm
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun F => ?_
    rw [one_mul]
    exact le_of_tendsto (hS t ht F).norm (Eventually.of_forall fun r => hn r t ht F)

end Kinetic.Kac.Fixed
end
