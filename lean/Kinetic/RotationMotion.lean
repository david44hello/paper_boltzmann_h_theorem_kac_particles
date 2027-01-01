module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.MotionBounds
public import Kinetic.IntegrateBound

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem measurable_motionKernel {δ B a : ℝ} {F : Pair → ℝ} (hm : Measurable F)
    (R : Vel ≃ₗᵢ[ℝ] Vel) :
    Measurable (Function.uncurry (motionKernel δ a B R F)) := by
  have hr := R.continuous.measurable
  unfold Function.uncurry motionKernel gCenter shiftJ gRel
  fun_prop

theorem motion_column {δ B a ψ : ℝ} (hd : 0 < δ) (hb : 0 ≤ B)
    {R : Vel ≃ₗᵢ[ℝ] Vel} (hR : ∀ k, ‖k - R k‖ ≤ ψ * ‖k‖)
    (F : Pair → ℝ) (z : Pair) :
    (∫⁻ x, motionKernel δ a B R F x z) ≤
      ENNReal.ofReal (B * δ ^ (-a-2) * ψ^2) *
      ENNReal.ofReal (‖z.2‖^2 * F z) := by
  have hq : Measurable (fun k => ENNReal.ofReal (shiftJ δ R k z.2)) := by
    have hr := R.continuous.measurable
    unfold shiftJ gRel
    fun_prop
  have hp : Measurable (fun c => ENNReal.ofReal (gCenter δ (c-z.1))) := by
    unfold gCenter
    fun_prop
  have hf := relative_real_unit hd
  refine (integrate_marginals hp hq (center_unit hd _) _).trans_le ?_
  rw [shiftJ_integral hd R z.2 hf.1 hf.2, ENNReal.ofReal_mul (sq_nonneg _),
    ← mul_assoc, ← mul_assoc, mul_comm (ENNReal.ofReal (_ / _))]
  apply mul_le_mul_left
  have hc : 0 ≤ B * δ ^ (-a) := by positivity
  have hc' : 0 ≤ B * δ ^ (-a-2) * ψ^2 := by positivity
  rw [← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_mul hc']
  exact ENNReal.ofReal_le_ofReal (shift_rate hb hd (norm_nonneg _) (inverse_move hR _))

theorem motion_integral {δ B a ψ : ℝ} (hd : 0 < δ) (hb : 0 ≤ B)
    {R : Vel ≃ₗᵢ[ℝ] Vel} (hR : ∀ k, ‖k - R k‖ ≤ ψ * ‖k‖)
    {F : Pair → ℝ} (hm : Measurable F) :
    (∫⁻ x, ∫⁻ z, motionKernel δ a B R F x z) ≤
      ENNReal.ofReal (B * δ ^ (-a-2) * ψ^2) *
      ∫⁻ z : Pair, ENNReal.ofReal (‖z.2‖^2 * F z) :=
  bounded_transfer (by fun_prop) (measurable_motionKernel hm R)
    (motion_column hd hb hR F)

def pairMoment (F : Pair → ℝ) : ℝ≥0∞ :=
  ∫⁻ z : Pair, ENNReal.ofReal ((1 + ‖z.2‖^2) * F z)

theorem mass_moment_bounds {F : Pair → ℝ} (hp : ∀ z, 0 ≤ F z) :
    (∫⁻ z, ENNReal.ofReal (F z)) ≤ pairMoment F ∧
    (∫⁻ z : Pair, ENNReal.ofReal (‖z.2‖^2 * F z)) ≤ pairMoment F := by
  constructor <;> apply lintegral_mono <;> intro z <;> apply ENNReal.ofReal_le_ofReal
  · exact le_mul_of_one_le_left (hp z) (le_add_of_nonneg_right (sq_nonneg _))
  · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (hp z)

/-- Proposition 3.3(b). The displacement bound holds for the rotation angle itself. -/
theorem rotation_motion {δ B a ψ : ℝ} {w : Vel → ℝ} (hw : PowerWeight a B w)
    (ha : 0 < a) (hu : a ≤ 4) (hd : 0 < δ) (hd' : δ ≤ 1) (hψ : 0 ≤ ψ)
    {F : Pair → ℝ} (hf : Integrable F) (hm : Measurable F) (hp : ∀ z, 0 ≤ F z)
    (he : evenPair F) {R : Vel ≃ₗᵢ[ℝ] Vel} (hR : ∀ k, ‖k-R k‖ ≤ ψ*‖k‖) :
    rotD R w (pairSmoothed δ F) ≤
      ENNReal.ofReal ((B * Real.exp 81 + B) * δ ^ (-a - 2) * ψ^2) * pairMoment F := by
  by_cases hn : F =ᵐ[volume] 0
  · simp [rotD, pairSmoothed, smoothPair_zero hn, diss]
  have hb := zero_le_one.trans hw.one_le
  have hy : Measurable (fun _ : Pair => (0 : Vel)) := measurable_const
  have hq : Measurable (fun z => ENNReal.ofReal (F z)) := hm.ennreal_ofReal
  have bm := mass_moment_bounds hp
  rw [add_mul, add_mul, ENNReal.ofReal_add (by positivity) (by positivity), add_mul]
  refine split_cost (cost_measurable hq (measurable_gaussianKernel hy))
    ((gaussian_transfer hd hd hy hq _).trans (mul_le_mul_right bm.1 _))
    ((motion_integral hd hb hR hm).trans (mul_le_mul_right bm.2 _)) ?_
  filter_upwards [pair_norm_pos] with x hx
  rcases le_total ‖x.2‖ δ with hi | ho
  · exact Or.inl (inner_motion_bound hw ha hu hd hd' hψ hf hm hp he hn R x.1 x.2 hx hi (hR x.2))
  · exact Or.inr (outer_motion_bound hw ha hd hf hm hp he hn R x.1 x.2 ho)

end Kinetic
end
