module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem integrated_time {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p n a d r : α → ℝ≥0∞}
    (hp : Measurable p) (hn : Measurable n) (ha : Measurable a) (hd : Measurable d)
    (hr : Measurable r)
    (e : ∀ᵐ x ∂μ, 2 * p x + r x = a x + d x + 2 * n x) :
    2 * (∫⁻ x, p x ∂μ) + (∫⁻ x, r x ∂μ) =
     (∫⁻ x, a x ∂μ) + (∫⁻ x, d x ∂μ) + 2 * (∫⁻ x, n x ∂μ) := by
  have h2p : Measurable (fun x => (2 : ℝ≥0∞) * p x) :=
    measurable_const.mul hp
  have had : Measurable (fun x => a x + d x) :=
    ha.add hd
  have h : (∫⁻ x, 2 * p x + r x ∂μ) =
      (∫⁻ x, a x + d x + 2 * n x ∂μ) :=
    lintegral_congr_ae e
  rw [lintegral_add_left h2p, lintegral_add_left had,
      lintegral_add_left ha, lintegral_const_mul _ hp,
      lintegral_const_mul _ hn] at h
  exact h

theorem gap_of_polar {a d p n r : ℝ≥0∞} (ha : a < ⊤) (hd : d < ⊤)
    (hp : p < ⊤) (hn : n < ⊤) (e : 2*p+r = a+d+2*n) :
    let gap := n.toReal - p.toReal + (d.toReal+a.toReal)/2
    0 ≤ gap ∧ (gap = 0 ↔ r = 0) := by
  rw [two_mul, two_mul] at e
  have hpp : p + p < ⊤ := ENNReal.add_lt_top.mpr ⟨hp, hp⟩
  have hnn : n + n < ⊤ := ENNReal.add_lt_top.mpr ⟨hn, hn⟩
  have had : a + d < ⊤ := ENNReal.add_lt_top.mpr ⟨ha, hd⟩
  have hfin : p + p + r < ⊤ := by
    rw [e]
    exact ENNReal.add_lt_top.mpr ⟨had, hnn⟩
  have hr : r < ⊤ := (ENNReal.add_lt_top.mp hfin).2
  have he := congrArg ENNReal.toReal e
  rw [ENNReal.toReal_add hpp.ne hr.ne,
      ENNReal.toReal_add had.ne hnn.ne,
      ENNReal.toReal_add hp.ne hp.ne,
      ENNReal.toReal_add ha.ne hd.ne,
      ENNReal.toReal_add hn.ne hn.ne] at he
  intro gap
  have hgap : gap = r.toReal / 2 := by
    dsimp only [gap]
    linarith only [he]
  rw [hgap]
  constructor
  · exact div_nonneg ENNReal.toReal_nonneg (by norm_num)
  · constructor
    · intro h
      have h0 : r.toReal = 0 := by linarith only [h]
      have hrr := ENNReal.ofReal_toReal hr.ne
      rw [h0, ENNReal.ofReal_zero] at hrr
      exact hrr.symm
    · intro h
      rw [h]
      simp

end Kinetic
end
