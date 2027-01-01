module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Transport

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ}

def size (μ : Measure X) (f : X → ℝ) := Real.sqrt (∫ x, f x ^ 2 ∂μ)

theorem size_sq (μ : Measure X) (f : X → ℝ) :
    size μ f ^ 2 = ∫ x, f x ^ 2 ∂μ :=
  Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))

theorem size_congr (h : f =ᵐ[μ] g) : size μ f = size μ g := by
  unfold size
  rw [integral_congr_ae (show (fun x => f x ^ 2) =ᵐ[μ] (fun x => g x ^ 2) from
    h.mono fun _ h => congrArg (· ^ 2) h)]

theorem size_const (μ : Measure X) (f : X → ℝ) (c : ℝ) :
    size μ (fun x => c * f x) = |c| * size μ f := by
  simp only [size,mul_pow,integral_const_mul,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]

theorem inner_mul (U V : Lp ℝ 2 μ) :
    inner ℝ U V = ∫ x, U x * V x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards with x
  change V x * U x = _
  exact mul_comm _ _

theorem size_eq_norm (U : Lp ℝ 2 μ) : size μ U = ‖U‖ := by
  rw [size,show (fun x => U x ^ 2) = (fun x => U x * U x) by ext1; rw [sq],
    ← inner_mul,real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]

theorem size_toLp (hf : MemLp f 2 μ) : size μ f = ‖hf.toLp f‖ :=
  (size_congr hf.coeFn_toLp.symm).trans (size_eq_norm _)

theorem size_add (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    size μ (fun x => f x + g x) ≤ size μ f + size μ g := by
  rw [size_toLp hf,size_toLp hg]
  refine le_trans (le_of_eq ?_) (norm_add_le _ _)
  rw [← size_eq_norm]
  apply size_congr
  filter_upwards [Lp.coeFn_add (hf.toLp f) (hg.toLp g),hf.coeFn_toLp,hg.coeFn_toLp]
    with x h h₁ h₂
  rw [h,Pi.add_apply,h₁,h₂]

theorem size_product (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, f x * g x ∂μ) ≤ size μ f * size μ g := by
  rw [size_toLp hf,size_toLp hg]
  refine le_trans ?_ (norm_inner_le_norm (𝕜 := ℝ) _ _)
  rw [inner_mul,Real.norm_eq_abs]
  refine le_trans (le_of_eq ?_) (le_abs_self _)
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with x h₁ h₂
  rw [h₁,h₂]

end Transport

end Kinetic
end
