module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.JensenDiss
public import Kinetic.DilationJ
public import Kinetic.ScaleOuter
public import Kinetic.GaussianTransfer
public import Kinetic.SplitCost

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem outer_extended {δ : ℝ} (hd : 0 < δ) {F : Pair → ℝ} (hf : Integrable F)
    (hm : Measurable F) (hp : ∀ z, 0 ≤ F z) (he : evenPair F) (hn : ¬ (F =ᵐ[volume] 0))
    (R : Vel ≃ₗᵢ[ℝ] Vel) (c k : Vel) {b : ℝ} (hb : 0 < b)
    (hfin : ∀ᵐ z : Pair, diss 1 (F z) (F (turn R z)) < ⊤) :
    diss b (smoothPair δ F c k) (smoothPair δ F c (R k)) ≤
      ∫⁻ z : Pair, ENNReal.ofReal
        (b * (gCenter δ (c-z.1) * gRel δ (k-z.2) * localJ F R z)) := by
  let G : Pair → ℝ := fun z => F (turn R z)
  have hg : Integrable G := (turn_preserves R).integrable_comp_of_integrable hf
  have hmg : Measurable G := hm.comp (turn_preserves R).measurable
  let p : Pair → ℝ := fun z => gCenter δ (c-z.1) * gRel δ (k-z.2)
  have hmp : Measurable p := by unfold p gCenter gRel; fun_prop
  have hp' (z : Pair) : 0 < p z := mul_pos (center_bound hd _).1 (rel_bound hd _).1
  have hi : Integrable (fun z => p z * F z) := pair_integrable hf hd c k false
  have hj : Integrable (fun z => p z * G z) := pair_integrable hg hd c k false
  have hx := positive_smoothing hf hp he hn hd c k
  have hy := positive_smoothing hf hp he hn hd c (R k)
  rw [smoothing_turn R δ c k F] at hy ⊢
  refine le_trans (diss_jensen hi hj (hmp.mul hm) (hmp.mul hmg)
    (fun z => mul_nonneg (hp' z).le (hp z)) (fun z => mul_nonneg (hp' z).le (hp _))
    hx hy ?_ hb) ?_
  · filter_upwards [hfin] with z hz
    exact common_factor_pair (hp' z) (admissible_pair (hp z) (hp _) hz)
  · apply lintegral_mono
    intro z
    dsimp only
    rw [j_homogeneous (hp' z).le]
    exact le_rfl

theorem outer_convolution {δ a B : ℝ} {w : Vel → ℝ} (hw : PowerWeight a B w)
    (ha : 0 < a) (hu : a ≤ 4) (hd : 0 < δ) {F : Pair → ℝ} (hf : Integrable F)
    (hm : Measurable F) (hp : ∀ z, 0 ≤ F z) (he : evenPair F) (hn : ¬ (F =ᵐ[volume] 0))
    (R : Vel ≃ₗᵢ[ℝ] Vel) (c k : Vel) (hk : δ ≤ ‖k‖)
    (hfin : ∀ᵐ z : Pair, diss 1 (F z) (F (turn R z)) < ⊤) :
    diss (w k) (smoothPair δ F c k) (smoothPair δ F c (R k)) ≤
      ∫⁻ z : Pair, gaussianKernel δ (2*δ) Prod.snd (c,k) z *
        (ENNReal.ofReal (8 * B^2 * Real.exp 24) * diss (w z.2) (F z) (F (turn R z))) := by
  refine le_trans (outer_extended hd hf hm hp he hn R c k (hw.pos (hd.trans_le hk)) hfin)
    (lintegral_mono_ae ?_)
  filter_upwards [pair_norm_pos] with z hz
  have hc := (center_bound hd (c-z.1)).1.le
  have hq := (rel_bound (δ := 2*δ) (by positivity) (k-z.2)).1.le
  refine lift_weight_bound hc hq (by positivity) ?_
  have h := mul_le_mul_of_nonneg_left (outer_singular_bound hw ha hu hd hz hk)
    (mul_nonneg hc (localJ_nonneg hp R z))
  unfold localJ at *
  convert h using 1 <;> ring

end Kinetic
end
