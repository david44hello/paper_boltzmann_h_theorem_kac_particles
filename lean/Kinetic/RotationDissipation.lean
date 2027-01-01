module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.InnerCancellation
public import Kinetic.OuterCancellation
public import Kinetic.ScaleInner

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem inner_convolution {δ a B : ℝ} {w : Vel → ℝ} (hw : PowerWeight a B w)
    (ha : 0 < a) (hu : a ≤ 4) (hd : 0 < δ) {F : Pair → ℝ} (hf : Integrable F)
    (hm : Measurable F) (hp : ∀ z, 0 ≤ F z) (he : evenPair F) (hn : ¬ (F =ᵐ[volume] 0))
    (R : Vel ≃ₗᵢ[ℝ] Vel) (c k : Vel) (hk : 0 < ‖k‖) (hi : ‖k‖ ≤ δ)
    (hfin : ∀ᵐ z : Pair, diss 1 (F z) (F (turn R z)) < ⊤) :
    diss (w k) (smoothPair δ F c k) (smoothPair δ F c (R k)) ≤
      ∫⁻ z : Pair, gaussianKernel δ δ (fun _ => 0) (c,k) z *
        (ENNReal.ofReal (B^2 * Real.exp 81) * diss (w z.2) (F z) (F (turn R z))) := by
  refine le_trans (inner_extended hd hf hm hp he hn R c k hi (hw.pos hk) hfin)
    (lintegral_mono_ae ?_)
  filter_upwards [pair_norm_pos] with z hz
  simp only [gaussianKernel, sub_zero]
  have hc := (center_bound hd (c-z.1)).1.le
  have hq := (rel_bound hd k).1.le
  refine lift_weight_bound hc hq (by positivity) ?_
  have h := mul_le_mul_of_nonneg_left (inner_singular_bound hw ha hu hd hk hz hi)
    (mul_nonneg (mul_nonneg hc hq) (localJ_nonneg hp R z))
  unfold innerCost localJ
  unfold localJ at h
  convert h using 1 <;> ring

def pairSmoothed (δ : ℝ) (F : Pair → ℝ) (x : Pair) : ℝ := smoothPair δ F x.1 x.2

def preservationConstant (B : ℝ) : ℝ := B^2 * Real.exp 81 + 8 * B^2 * Real.exp 24

/-- Proposition 3.3(a). No second moment or upper bound on the width is required. -/
theorem rotation_dissipation {δ a B : ℝ} {w : Vel → ℝ} (hw : PowerWeight a B w)
    (ha : 0 < a) (hu : a ≤ 4) (hd : 0 < δ) {F : Pair → ℝ} (hf : Integrable F)
    (hm : Measurable F) (hp : ∀ z, 0 ≤ F z) (he : evenPair F) (R : Vel ≃ₗᵢ[ℝ] Vel) :
    rotD R w (pairSmoothed δ F) ≤ ENNReal.ofReal (preservationConstant B) * rotD R w F := by
  by_cases hn : F =ᵐ[volume] 0
  · simp [rotD, pairSmoothed, smoothPair_zero hn, diss]
  have hb : 0 < B := zero_lt_one.trans_le hw.one_le
  by_cases ht : rotD R w F = ⊤
  · have hpos : 0 < preservationConstant B := by unfold preservationConstant; positivity
    rw [ht, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hpos).ne']
    exact le_top
  have hfin := finite_input hw hm (lt_top_iff_ne_top.mpr ht)
  let Q : Pair → ℝ≥0∞ := fun z => diss (w z.2) (F z) (F (turn R z))
  have hq : Measurable Q := measurable_diss (hw.measurable.comp measurable_snd) hm
    (hm.comp (turn_preserves R).measurable)
  have hy : Measurable (fun _ : Pair => (0 : Vel)) := measurable_const
  unfold preservationConstant
  rw [ENNReal.ofReal_add (by positivity) (by positivity), add_mul]
  refine split_cost (cost_measurable hq (measurable_gaussianKernel hy))
    (gaussian_transfer hd hd hy hq _)
    (gaussian_transfer hd (s := 2*δ) (by positivity) measurable_snd hq _) ?_
  filter_upwards [pair_norm_pos] with x hx
  rcases le_total ‖x.2‖ δ with hi|ho
  · exact Or.inl (inner_convolution hw ha hu hd hf hm hp he hn R x.1 x.2 hx hi hfin)
  · exact Or.inr (outer_convolution hw ha hu hd hf hm hp he hn R x.1 x.2 ho hfin)

end Kinetic
end
