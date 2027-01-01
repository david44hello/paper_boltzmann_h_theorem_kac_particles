module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model
public import Kinetic.Smoothing

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

private lemma exists_layer (b : ℝ → ℝ) :
    ∃ s : ℝ → ℝ, Antitone s ∧ (∀ r, s r ∈ Icc (0:ℝ) 1) ∧
      (∀ r p, 0 < p → p < s r → ∃ q, q ∈ Ioo (0:ℝ) 1 ∧ r < b q ∧ p < q) ∧
      (∀ r q, q ∈ Ioo (0:ℝ) 1 → r < b q → q ≤ s r) := by
  have hle1 : ∀ r, ∀ q ∈ insert (0:ℝ) {q | q ∈ Ioo (0:ℝ) 1 ∧ r < b q}, q ≤ 1 := by
    intro r q hq
    rcases hq with hq | hq
    · rw [hq]
      exact zero_le_one
    · exact hq.1.2.le
  have hbdd : ∀ r, BddAbove (insert (0:ℝ) {q | q ∈ Ioo (0:ℝ) 1 ∧ r < b q}) :=
    fun r => ⟨1, fun q hq => hle1 r q hq⟩
  have hne : ∀ r, (insert (0:ℝ) {q | q ∈ Ioo (0:ℝ) 1 ∧ r < b q}).Nonempty :=
    fun r => ⟨0, mem_insert _ _⟩
  refine ⟨fun r => sSup (insert (0:ℝ) {q | q ∈ Ioo (0:ℝ) 1 ∧ r < b q}), ?_, ?_, ?_, ?_⟩
  · intro r r' h
    refine csSup_le_csSup (hbdd r) (hne r') ?_
    intro q hq
    rcases hq with hq | hq
    · exact Or.inl hq
    · exact Or.inr ⟨hq.1, h.trans_lt hq.2⟩
  · intro r
    exact ⟨le_csSup (hbdd r) (mem_insert _ _), csSup_le (hne r) (hle1 r)⟩
  · intro r p hp h
    obtain ⟨q, hq, hpq⟩ := exists_lt_of_lt_csSup (hne r) h
    rcases hq with hq | hq
    · rw [hq] at hpq
      exact absurd hpq (not_lt.mpr hp.le)
    · exact ⟨q, hq.1, hq.2, hpq⟩
  · intro r q hq h
    exact le_csSup (hbdd r) (Or.inr ⟨hq, h⟩)

private lemma layer_iff {b s : ℝ → ℝ} (hm : AntitoneOn b (Ioo 0 1))
    (hex : ∀ r p, 0 < p → p < s r → ∃ q, q ∈ Ioo (0:ℝ) 1 ∧ r < b q ∧ p < q)
    (hle : ∀ r q, q ∈ Ioo (0:ℝ) 1 → r < b q → q ≤ s r)
    {p : ℝ} (hpI : p ∈ Ioo (0:ℝ) 1) (hc : ContinuousAt b p) (r : ℝ) :
    p < s r ↔ r < b p := by
  constructor
  · intro h
    obtain ⟨q, hq, hrq, hpq⟩ := hex r p hpI.1 h
    exact hrq.trans_le (hm hpI hq hpq.le)
  · intro h
    have h1 : ∀ᶠ q in 𝓝 p, q ∈ Ioo (0:ℝ) 1 := isOpen_Ioo.mem_nhds hpI
    have h2 : ∀ᶠ q in 𝓝 p, r < b q := hc.eventually (lt_mem_nhds h)
    have h3 : ∀ᶠ q in 𝓝[>] p, q ∈ Ioo (0:ℝ) 1 ∧ r < b q :=
      (h1.and h2).filter_mono nhdsWithin_le_nhds
    have h4 : ∀ᶠ q in 𝓝[>] p, p < q := self_mem_nhdsWithin
    obtain ⟨q, hq, hpq⟩ := (h3.and h4).exists
    exact lt_of_lt_of_le hpq (hle r q hq.1 hq.2)

private lemma layer_integral (a : ℝ) :
    ∫⁻ r in Ioi (0:ℝ), (Iio a).indicator (1 : ℝ → ℝ≥0∞) r = ENNReal.ofReal a := by
  have hset : Iio a ∩ Ioi (0:ℝ) = Ioo 0 a := by
    ext x
    constructor
    · intro h
      exact ⟨h.2, h.1⟩
    · intro h
      exact ⟨h.2, h.1⟩
  rw [lintegral_indicator_one measurableSet_Iio, Measure.restrict_apply measurableSet_Iio,
    hset, Real.volume_Ioo, sub_zero]

theorem angular_layers {b : ℝ → ℝ} (hm : AntitoneOn b (Ioo 0 1))
    (hp : ∀ p ∈ Ioo (0:ℝ) 1, 0 ≤ b p) :
    ∃ s : ℝ → ℝ, Measurable s ∧ (∀ r, s r ∈ Icc 0 1) ∧
      ∀ᵐ p ∂volume.restrict (Ioo (0:ℝ) 1),
        ENNReal.ofReal (b p) =
          ∫⁻ r in Ioi (0:ℝ), if p < s r then (1:ℝ≥0∞) else 0 := by
  obtain ⟨s, hanti, hIcc, hex, hle⟩ := exists_layer b
  refine ⟨s, hanti.measurable, hIcc, ?_⟩
  have hz : ∀ᵐ p ∂volume.restrict (Ioo (0:ℝ) 1),
      p ∉ {x ∈ Ioo (0:ℝ) 1 | ¬ContinuousWithinAt b (Ioo (0:ℝ) 1) x} :=
    hm.countable_not_continuousWithinAt.ae_notMem _
  filter_upwards [hz, ae_restrict_mem measurableSet_Ioo] with p hpc hpI
  have hcw : ContinuousWithinAt b (Ioo (0:ℝ) 1) p := by
    by_contra h
    exact hpc ⟨hpI, h⟩
  have hc : ContinuousAt b p := hcw.continuousAt (isOpen_Ioo.mem_nhds hpI)
  have hfun : ∀ r, (if p < s r then (1:ℝ≥0∞) else 0) =
      (Iio (b p)).indicator (1 : ℝ → ℝ≥0∞) r := by
    intro r
    have key := layer_iff hm hex hle hpI hc r
    by_cases h : r < b p
    · have hmem : r ∈ Iio (b p) := h
      rw [indicator_of_mem hmem, if_pos (key.2 h), Pi.one_apply]
    · have hmem : r ∉ Iio (b p) := h
      rw [indicator_of_notMem hmem, if_neg (fun h' => h (key.1 h'))]
  calc ENNReal.ofReal (b p)
      = ∫⁻ r in Ioi (0:ℝ), (Iio (b p)).indicator (1 : ℝ → ℝ≥0∞) r :=
        (layer_integral (b p)).symm
    _ = ∫⁻ r in Ioi (0:ℝ), if p < s r then (1:ℝ≥0∞) else 0 :=
        lintegral_congr fun r => (hfun r).symm

end Kinetic
end
