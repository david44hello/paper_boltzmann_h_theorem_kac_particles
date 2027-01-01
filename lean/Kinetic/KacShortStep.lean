module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Short

/-- A map that keeps a class of functions and halves their distance on a set has a fixed point there. -/
theorem fixed_point {X E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {D : Set X} {G : (X → E) → Prop}
    {Φ : (X → E) → X → E} {r₀ : X → E} (h0 : G r₀) (hG : ∀ r, G r → G (Φ r)) {B : ℝ} (hB : ∀ x ∈ D, ‖Φ r₀ x - r₀ x‖ ≤ B)
    (hc : ∀ r s, G r → G s → ∀ δ, (∀ x ∈ D, ‖r x - s x‖ ≤ δ) → ∀ x ∈ D, ‖Φ r x - Φ s x‖ ≤ δ/2)
    (hlim : ∀ (u : ℕ → X → E) (r : X → E), (∀ n, G (u n)) → (∀ x ∉ D, r x = 0) →
      (∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ n, ∀ x ∈ D, ‖u n x - r x‖ ≤ ε n) → G r) :
    ∃ r, G r ∧ ∀ x ∈ D, Φ r x = r x := by
  classical
  let u (n : ℕ) : X → E := Φ^[n] r₀
  have hu (n) : u (n+1) = Φ (u n) := Function.iterate_succ_apply' _ _ _
  have hGu (n) : G (u n) := by
    induction n with
    | zero => exact h0
    | succ n ih => rw [hu]; exact hG _ ih
  have hstep (n) : ∀ x ∈ D, ‖u (n+1) x - u n x‖ ≤ B * (1/2)^n := by
    induction n with
    | zero => intro x hx; simpa [u] using hB x hx
    | succ n ih =>
      intro x hx
      rw [hu (n+1),hu n]
      have := hc _ _ (hGu (n+1)) (hGu n) _ ih x hx
      rw [hu n] at this
      refine this.trans (le_of_eq ?_)
      rw [pow_succ]; ring
  have hd (x) (hx : x ∈ D) (n) : dist (u n x) (u (n+1) x) ≤ B * (1/2)^n := by
    rw [dist_comm,dist_eq_norm]; exact hstep n x hx
  have hl (x) (hx : x ∈ D) : ∃ l, Tendsto (fun n => u n x) atTop (𝓝 l) :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (1/2:ℝ) B (by norm_num) (hd x hx))
  let r (x : X) : E := if hx : x ∈ D then Classical.choose (hl x hx) else 0
  have hr (x) (hx : x ∈ D) : Tendsto (fun n => u n x) atTop (𝓝 (r x)) := by
    simp only [r,dif_pos hx]
    exact Classical.choose_spec (hl x hx)
  have hnear (n) (x) (hx : x ∈ D) : ‖u n x - r x‖ ≤ 2*B*(1/2)^n := by
    have := dist_le_of_le_geometric_of_tendsto (1/2:ℝ) B (by norm_num) (hd x hx) (hr x hx) n
    rw [dist_eq_norm] at this
    refine this.trans (le_of_eq ?_)
    ring
  have hε : Tendsto (fun n : ℕ => 2*B*(1/2:ℝ)^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).const_mul (2*B)
  have hGr : G r := hlim u r hGu (fun x hx => dif_neg hx) ⟨_,hε,hnear⟩
  refine ⟨r,hGr,fun x hx => ?_⟩
  have h₁ : Tendsto (fun n => u (n+1) x) atTop (𝓝 (r x)) := (tendsto_add_atTop_iff_nat 1).mpr (hr x hx)
  have h₂ : Tendsto (fun n => u (n+1) x) atTop (𝓝 (Φ r x)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) (by
      have := hε.div_const 2
      rwa [zero_div] at this)
    rw [hu n]
    exact hc _ _ (hGu n) hGr _ (hnear n) x hx
  exact tendsto_nhds_unique h₂ h₁

end Kinetic.Short
end
