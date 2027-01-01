module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

private theorem measurable_real_sInf_of_lt {X : Type*} [MeasurableSpace X]
    (s : X → Set ℝ)
    (h : ∀ a : ℝ, MeasurableSet {x | ∃ y ∈ s x, y < a}) :
    Measurable fun x => sInf (s x) := by
  have hne : MeasurableSet {x | (s x).Nonempty} := by
    have heq : {x | (s x).Nonempty} =
        ⋃ n : ℕ, {x | ∃ y ∈ s x, y < (n : ℝ)} := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_iUnion]
      constructor
      · rintro ⟨y, hy⟩
        obtain ⟨n, hn⟩ := exists_nat_gt y
        exact ⟨n, y, hy, hn⟩
      · rintro ⟨n, y, hy, _⟩
        exact ⟨y, hy⟩
    rw [heq]
    exact MeasurableSet.iUnion fun n => h (n : ℝ)
  have hbd : MeasurableSet {x | BddBelow (s x)} := by
    have heq : {x | BddBelow (s x)} =
        ⋃ n : ℕ, {x | ∃ y ∈ s x, y < -(n : ℝ)}ᶜ := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_compl_iff]
      constructor
      · rintro ⟨b, hb⟩
        obtain ⟨n, hn⟩ := exists_nat_gt (-b)
        refine ⟨n, ?_⟩
        rintro ⟨y, hy, hlt⟩
        have hby : b ≤ y := hb hy
        linarith
      · rintro ⟨n, hn⟩
        refine ⟨-(n : ℝ), ?_⟩
        intro y hy
        exact le_of_not_gt fun hlt => hn ⟨y, hy, hlt⟩
    rw [heq]
    exact MeasurableSet.iUnion fun n => (h (-(n : ℝ))).compl
  let good : Set X := {x | (s x).Nonempty} ∩ {x | BddBelow (s x)}
  have hg : MeasurableSet good := hne.inter hbd
  have hzero : ∀ x, x ∉ good → sInf (s x) = 0 := by
    intro x hx
    by_cases hn : (s x).Nonempty
    · exact Real.sInf_of_not_bddBelow fun hb => hx ⟨hn, hb⟩
    · rw [Set.not_nonempty_iff_eq_empty.mp hn, Real.sInf_empty]
  apply measurable_of_Iio
  intro a
  change MeasurableSet {x | sInf (s x) < a}
  have heq : {x | sInf (s x) < a} =
      (good ∩ {x | ∃ y ∈ s x, y < a}) ∪
        (goodᶜ ∩ {_x : X | (0 : ℝ) < a}) := by
    ext x
    change sInf (s x) < a ↔
      (x ∈ good ∧ (∃ y ∈ s x, y < a)) ∨ (x ∉ good ∧ 0 < a)
    by_cases hx : x ∈ good
    · constructor
      · intro hlt
        refine Or.inl ⟨hx, ?_⟩
        by_contra hn
        apply (not_le_of_gt hlt)
        apply le_csInf hx.1
        intro y hy
        exact le_of_not_gt fun hya => hn ⟨y, hy, hya⟩
      · rintro (⟨_, y, hy, hya⟩ | ⟨hn, _⟩)
        · exact lt_of_le_of_lt (csInf_le hx.2 hy) hya
        · exact (hn hx).elim
    · simp [hx, hzero x hx]
  have hc : MeasurableSet {_x : X | (0 : ℝ) < a} := by
    by_cases ha : (0 : ℝ) < a <;> simp [ha]
  rw [heq]
  exact (hg.inter (h a)).union (hg.compl.inter hc)

theorem measurable_coord_limit {X : Type*} [MeasurableSpace X] {u : ℕ → X → ℝ}
    (hu : ∀ n, Measurable (u n)) :
    Measurable fun x => limsup (fun n => u n x) atTop := by
  change Measurable fun x => sInf {y : ℝ | ∀ᶠ n in atTop, u n x ≤ y}
  apply measurable_real_sInf_of_lt
  intro a
  have heq :
      {x | ∃ y ∈ {y : ℝ | ∀ᶠ n in atTop, u n x ≤ y}, y < a} =
        ⋃ q : {q : ℚ // (q : ℝ) < a}, ⋃ N : ℕ,
          ⋂ n : {n : ℕ // N ≤ n}, {x | u n.val x ≤ (q.val : ℝ)} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_iInter]
    constructor
    · rintro ⟨y, hy, hya⟩
      obtain ⟨q, hyq, hqa⟩ := exists_rat_btwn hya
      obtain ⟨N, hN⟩ := eventually_atTop.1 hy
      refine ⟨⟨q, hqa⟩, N, ?_⟩
      intro n
      exact le_trans (hN n.val n.property) hyq.le
    · rintro ⟨q, N, hN⟩
      refine ⟨(q.val : ℝ), ?_, q.property⟩
      exact eventually_atTop.2 ⟨N, fun n hn => hN ⟨n, hn⟩⟩
  rw [heq]
  exact MeasurableSet.iUnion fun q =>
    MeasurableSet.iUnion fun N =>
      MeasurableSet.iInter fun n =>
        measurableSet_le (hu n.val) measurable_const

theorem coordinate_limit_real (x : ℝ) (u : ℕ → ℝ) (hu : Tendsto u atTop (𝓝 x)) :
    limsup u atTop = x := by
  exact hu.limsup_eq

end Kinetic
end
