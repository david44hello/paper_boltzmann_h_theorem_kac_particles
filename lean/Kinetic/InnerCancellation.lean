module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.RotationCost
public import Kinetic.MassDifference
public import Kinetic.LocalCancellation

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

def innerCost (δ : ℝ) (c k : Vel) (F : Pair → ℝ) (R : Vel ≃ₗᵢ[ℝ] Vel)
    (z : Pair) : ℝ :=
  gCenter δ (c-z.1) * (‖k‖/δ)^4 * momentWeight (‖z.2‖/δ) * localJ F R z

theorem innerCost_nonneg {δ : ℝ} (hd : 0 < δ) {F : Pair → ℝ} (hp : ∀ z, 0 ≤ F z)
    (R : Vel ≃ₗᵢ[ℝ] Vel) (c k : Vel) (z : Pair) : 0 ≤ innerCost δ c k F R z := by
  refine mul_nonneg ?_ (localJ_nonneg hp R _)
  have hc := (center_bound hd (c-z.1)).1
  unfold momentWeight
  positivity

theorem inner_transfer {δ : ℝ} (hd : 0 < δ) {F : Pair → ℝ} (hf : Integrable F)
    (hp : ∀ z, 0 ≤ F z) (he : evenPair F) (hn : ¬ (F =ᵐ[volume] 0))
    (R : Vel ≃ₗᵢ[ℝ] Vel) (c k : Vel) (hk : ‖k‖ ≤ δ)
    (hfin : ∀ᵐ z : Pair, diss 1 (F z) (F (turn R z)) < ⊤)
    (hi : Integrable (innerCost δ c k F R)) :
    (smoothPair δ F c k - smoothPair δ F c (R k)) *
      Real.log (smoothPair δ F c k / smoothPair δ F c (R k)) ≤
      gRel δ k * ∫ z, innerCost δ c k F R z := by
  let G : Pair → ℝ := fun z => F (turn R z)
  have hg : Integrable G := (turn_preserves R).integrable_comp_of_integrable hf
  have hg' : evenPair G := even_turn R he
  have hN : localMass δ c G = localMass δ c F := mass_turn R δ c F
  have hg0 : ∀ z, 0 ≤ G z := fun z => hp _
  obtain ⟨hm, hmean⟩ := localMass_avg hf hg hd c hN
  obtain ⟨hu, hdiff⟩ := smoothPair_residual hf hg he hg' hd c k hN
  rw [smoothing_turn R δ c k F]
  apply gaussian_cancel_integral (rel_bound hd k).1 hm hi _ _ _ hu.aestronglyMeasurable _ hdiff
  · rw [hmean]
    exact smoothPair_lower hf he hp hd c k
  · rw [hmean, ← hN]
    exact smoothPair_lower hg hg' hg0 hd c k
  · filter_upwards with z
    exact mul_nonneg (mul_nonneg (center_bound hd _).1.le (Real.exp_pos _).le)
      (div_nonneg (add_nonneg (hp z) (hg0 z)) (by norm_num))
  · exact ae_of_all _ (innerCost_nonneg hd hp R c k)
  · rw [hmean]
    exact localMass_pos hf hp hn hd c
  · filter_upwards [hfin] with z hz
    exact point_control hd z.2 k hk (p := gCenter δ (c-z.1)) (hp z) (hg0 z) hz

theorem inner_extended {δ : ℝ} (hd : 0 < δ) {F : Pair → ℝ} (hf : Integrable F)
    (hm : Measurable F) (hp : ∀ z, 0 ≤ F z) (he : evenPair F) (hn : ¬ (F =ᵐ[volume] 0))
    (R : Vel ≃ₗᵢ[ℝ] Vel) (c k : Vel) (hk : ‖k‖ ≤ δ) {b : ℝ} (hb : 0 < b)
    (hfin : ∀ᵐ z : Pair, diss 1 (F z) (F (turn R z)) < ⊤) :
    diss b (smoothPair δ F c k) (smoothPair δ F c (R k)) ≤
      ∫⁻ z, ENNReal.ofReal ((b * gRel δ k) * innerCost δ c k F R z) := by
  have hx := positive_smoothing hf hp he hn hd c k
  have hy := positive_smoothing hf hp he hn hd c (R k)
  rw [positive_diss_eq hx hy]
  refine bound_of_finite_cost (mul_pos hb (rel_bound hd k).1) ?_
    (ae_of_all _ (innerCost_nonneg hd hp R c k)) ?_
  · unfold innerCost
    refine Measurable.mul ?_ (localJ_measurable hm R)
    unfold gCenter momentWeight
    fun_prop
  · intro hi
    rw [mul_assoc b]
    exact mul_le_mul_of_nonneg_left (inner_transfer hd hf hp he hn R c k hk hfin hi) hb.le

end Kinetic
end
