module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.InnerMotion
public import Kinetic.InnerRate
public import Kinetic.OuterRate
public import Kinetic.ShiftEntropy

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

def motionKernel (δ a B : ℝ) (R : Vel ≃ₗᵢ[ℝ] Vel) (F : Pair → ℝ)
    (x z : Pair) : ℝ≥0∞ :=
  ENNReal.ofReal (gCenter δ (x.1-z.1)) * ENNReal.ofReal (shiftJ δ R x.2 z.2) *
    (ENNReal.ofReal (B * δ^(-a)) * ENNReal.ofReal (F z))

theorem inner_motion_bound {δ B a ψ : ℝ} {w : Vel → ℝ} (hw : PowerWeight a B w)
    (ha : 0 < a) (hu : a ≤ 4) (hd : 0 < δ) (hd' : δ ≤ 1) (hψ : 0 ≤ ψ)
    {F : Pair → ℝ} (hf : Integrable F) (hm : Measurable F) (hp : ∀ z, 0 ≤ F z)
    (he : evenPair F) (hn : ¬ (F =ᵐ[volume] 0)) (R : Vel ≃ₗᵢ[ℝ] Vel) (c k : Vel)
    (hk : 0 < ‖k‖) (hi : ‖k‖ ≤ δ) (hR : ‖k-R k‖ ≤ ψ*‖k‖) :
    diss (w k) (smoothPair δ F c k) (smoothPair δ F c (R k)) ≤
      ∫⁻ z, gaussianKernel δ δ (fun _ => 0) (c,k) z *
        (ENNReal.ofReal (B * Real.exp 81 * δ ^ (-a-2) * ψ^2) * ENNReal.ofReal (F z)) := by
  refine le_trans (inner_motion hd hψ hf hm hp he hn R c k hi hR (hw.pos hk))
    (lintegral_mono_ae ?_)
  filter_upwards [pair_norm_pos] with z hz
  have hc := (center_bound hd (c-z.1)).1.le
  have hq := (rel_bound hd k).1.le
  have hB := zero_le_one.trans hw.one_le
  have hs : 0 ≤ B * Real.exp 81 * δ ^ (-a-2) * ψ^2 := by positivity
  simp only [gaussianKernel, sub_zero, ← ENNReal.ofReal_mul hc,
    ← ENNReal.ofReal_mul hs, ← ENNReal.ofReal_mul (mul_nonneg hc hq)]
  apply ENNReal.ofReal_le_ofReal
  have h := mul_le_mul_of_nonneg_left (inner_rate (ψ := ψ) hw ha hu hd hd' hk hz hi)
    (mul_nonneg (mul_nonneg hc hq) (hp z))
  unfold motionCost
  convert h using 1 <;> ring

theorem outer_motion_bound {δ B a : ℝ} {w : Vel → ℝ} (hw : PowerWeight a B w)
    (ha : 0 < a) (hd : 0 < δ)
    {F : Pair → ℝ} (hf : Integrable F) (hm : Measurable F) (hp : ∀ z, 0 ≤ F z)
    (he : evenPair F) (hn : ¬ (F =ᵐ[volume] 0)) (R : Vel ≃ₗᵢ[ℝ] Vel) (c k : Vel)
    (ho : δ ≤ ‖k‖) :
    diss (w k) (smoothPair δ F c k) (smoothPair δ F c (R k)) ≤
      ∫⁻ z, motionKernel δ a B R F (c,k) z := by
  let g : Vel → Pair → ℝ := fun l z => gCenter δ (c-z.1) * gRel δ (l-z.2) * F z
  have hg (l : Vel) : Integrable (g l) := pair_integrable hf hd c l false
  have hmg (l : Vel) : Measurable (g l) := by unfold g gCenter gRel; fun_prop
  have hg' (l : Vel) (z : Pair) : 0 ≤ g l z :=
    mul_nonneg (mul_nonneg (center_bound hd _).1.le (rel_bound hd _).1.le) (hp _)
  have hh (l : Vel) : 0 < ∫ z, g l z := positive_smoothing hf hp he hn hd c l
  refine le_trans (diss_jensen (hg k) (hg (R k)) (hmg k) (hmg (R k)) (hg' k)
    (hg' (R k)) (hh k) (hh (R k)) ?_ (hw.pos (hd.trans_le ho))) (lintegral_mono_ae ?_)
  · filter_upwards with z
    rcases (hp z).eq_or_lt with hz | hz
    · exact Or.inr (by simp [g, ← hz])
    · exact Or.inl ⟨mul_pos (mul_pos (center_bound hd _).1 (rel_bound hd _).1) hz,
        mul_pos (mul_pos (center_bound hd _).1 (rel_bound hd _).1) hz⟩
  · filter_upwards with z
    have hc := (center_bound hd (c-z.1)).1.le
    have hq : 0 ≤ shiftJ δ R k z.2 := j_nonneg (rel_bound hd _).1.le (rel_bound hd _).1.le
    have hB := zero_le_one.trans hw.one_le
    have hs : 0 ≤ B * δ^(-a) := by positivity
    simp only [g, motionKernel, j_homogeneous_right (hp z), j_homogeneous hc,
      ← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_mul hs,
      ← ENNReal.ofReal_mul (mul_nonneg hc hq)]
    apply ENNReal.ofReal_le_ofReal
    have h := mul_le_mul_of_nonneg_right (outer_rate hw ha hd ho)
      (mul_nonneg (mul_nonneg hc hq) (hp z))
    unfold shiftJ at *
    convert h using 1 <;> ring

end Kinetic
end
