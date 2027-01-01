module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.SuperFlowStep

@[expose] public section
noncomputable section
open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal Topology NNReal
namespace Kinetic.Super.Flow

variable {m : ℕ}

/-- A chain of `N` steps of the length `Δ`. At the step `i` the position and the velocity have on the good set a law
below `J i`, and the velocity is zero on the bad set, whose probability is at most the sum of the errors. -/
structure Chain (J : ℕ → Measure ((Fin m → ℝ) × (Fin m → ℝ))) (Δ : ℝ) (e : ℕ → ℝ≥0∞) (N : ℕ) {Ω : Type} [MeasurableSpace Ω]
    (ρ : Measure Ω) (Y v : ℕ → Ω → Fin m → ℝ) (B : ℕ → Set Ω) : Prop where
  prob : IsProbabilityMeasure ρ
  ymeas : ∀ i, Measurable (Y i)
  vmeas : ∀ i, Measurable (v i)
  bmeas : ∀ i, MeasurableSet (B i)
  move : ∀ i < N, ∀ ω, Y (i+1) ω = Y i ω + Δ • v i ω
  low : ∀ i < N, (ρ.restrict (B i)).map (fun ω => (Y i ω,v i ω)) ≤ J i
  rest : ∀ i < N, ∀ ω, ω ∉ B i → v i ω = 0
  place : ∀ i ≤ N, (ρ.restrict (B i)).map (Y i) ≤ (J i).fst
  loss : ∀ i ≤ N, ρ (B i)ᶜ ≤ ∑ j ∈ Finset.range i, e j

theorem pull_map {Ω Ω' F : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace F] {ρ : Measure Ω} {ρ' : Measure Ω'}
    {π : Ω' → Ω} (hπ : MeasurePreserving π ρ' ρ) {B : Set Ω} (hB : MeasurableSet B) {g : Ω → F} (hg : Measurable g) :
    (ρ'.restrict (π ⁻¹' B)).map (fun ω => g (π ω)) = (ρ.restrict B).map g := by
  rw [← hπ.map_eq,Measure.restrict_map hπ.measurable hB,Measure.map_map hg hπ.measurable]
  rfl

theorem chain_exists (J : ℕ → Measure ((Fin m → ℝ) × (Fin m → ℝ))) [∀ i, IsProbabilityMeasure (J i)] (Δ : ℝ) (e : ℕ → ℝ≥0∞)
    (h : ∀ i S, MeasurableSet S → (J i).map (fun p => p.1 + Δ • p.2) S ≤ (J (i+1)).fst S + e i) (N : ℕ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ρ : Measure Ω) (Y v : ℕ → Ω → Fin m → ℝ) (B : ℕ → Set Ω), Chain J Δ e N ρ Y v B := by
  induction N with
  | zero =>
    refine ⟨Fin m → ℝ,inferInstance,(J 0).fst,fun _ => id,fun _ _ => 0,fun _ => univ,inferInstance,fun _ => measurable_id,
      fun _ => measurable_const,fun _ => MeasurableSet.univ,fun i hi => absurd hi (Nat.not_lt_zero i),
      fun i hi => absurd hi (Nat.not_lt_zero i),fun i hi => absurd hi (Nat.not_lt_zero i),fun i hi => ?_,fun i hi => ?_⟩
    · obtain rfl := Nat.le_zero.mp hi
      rw [Measure.restrict_univ,Measure.map_id]
    · simp
  | succ N ih =>
    obtain ⟨Ω,mΩ,ρ,Y,v,B,hc⟩ := ih
    have := hc.prob
    obtain ⟨Ω',mΩ',ρ',π,u,B',h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := step (h N) (hc.ymeas N) (hc.bmeas N) (hc.place N le_rfl)
    let Y' : ℕ → Ω' → Fin m → ℝ := fun i ω => if i ≤ N then Y i (π ω) else Y N (π ω) + Δ • u ω
    let v' : ℕ → Ω' → Fin m → ℝ := fun i ω => if i < N then v i (π ω) else u ω
    let C : ℕ → Set Ω' := fun i => if i ≤ N then π ⁻¹' B i else B'
    have y₁ {i} (hi : i ≤ N) : Y' i = fun ω => Y i (π ω) := funext fun ω => if_pos hi
    have y₂ : Y' (N+1) = fun ω => Y N (π ω) + Δ • u ω := funext fun ω => if_neg (by omega)
    have v₁ {i} (hi : i < N) : v' i = fun ω => v i (π ω) := funext fun ω => if_pos hi
    have v₂ : v' N = u := funext fun ω => if_neg (lt_irrefl N)
    have c₁ {i} (hi : i ≤ N) : C i = π ⁻¹' B i := if_pos hi
    have c₂ : C (N+1) = B' := if_neg (by omega)
    refine ⟨Ω',mΩ',ρ',Y',v',C,h₁,fun i => ?_,fun i => ?_,fun i => ?_,fun i hi ω => ?_,fun i hi => ?_,fun i hi ω hω => ?_,
      fun i hi => ?_,fun i hi => ?_⟩
    · by_cases hi : i ≤ N
      · rw [y₁ hi]; exact (hc.ymeas i).comp h₂.measurable
      · have : Y' i = fun ω => Y N (π ω) + Δ • u ω := funext fun ω => if_neg hi
        rw [this]; exact ((hc.ymeas N).comp h₂.measurable).add (h₃.const_smul Δ)
    · by_cases hi : i < N
      · rw [v₁ hi]; exact (hc.vmeas i).comp h₂.measurable
      · have : v' i = u := funext fun ω => if_neg hi
        rw [this]; exact h₃
    · by_cases hi : i ≤ N
      · rw [c₁ hi]; exact h₂.measurable (hc.bmeas i)
      · have : C i = B' := if_neg hi
        rw [this]; exact h₄
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
      · rw [y₁ (Nat.succ_le_of_lt h),y₁ h.le,v₁ h]; exact hc.move i h (π ω)
      · rw [y₂,y₁ le_rfl,v₂]
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
      · rw [c₁ h.le,y₁ h.le,v₁ h,pull_map h₂ (hc.bmeas i) ((hc.ymeas i).prodMk (hc.vmeas i))]; exact hc.low i h
      · rw [c₁ le_rfl,y₁ le_rfl,v₂]; exact h₅
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
      · rw [v₁ h]; rw [c₁ h.le] at hω; exact hc.rest i h (π ω) hω
      · rw [v₂]; rw [c₁ le_rfl] at hω; exact h₆ ω hω
    · rcases Nat.le_succ_iff.mp hi with h | rfl
      · rw [c₁ h,y₁ h,pull_map h₂ (hc.bmeas i) (hc.ymeas i)]; exact hc.place i h
      · rw [c₂,y₂]; exact h₇
    · rcases Nat.le_succ_iff.mp hi with h | rfl
      · rw [c₁ h,← preimage_compl,h₂.measure_preimage (hc.bmeas i).compl.nullMeasurableSet]; exact hc.loss i h
      · rw [c₂,Finset.sum_range_succ]; exact h₈.trans (add_le_add (hc.loss N le_rfl) le_rfl)

end Kinetic.Super.Flow
end
