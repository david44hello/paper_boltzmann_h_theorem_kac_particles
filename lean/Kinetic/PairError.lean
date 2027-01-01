module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem pair_error {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f F g G d : α → ℝ} {ε : ℝ}
    (hf : Integrable f μ) (hF : Integrable F μ) (hg : Integrable g μ)
    (hG : Integrable G μ) (hd : Integrable d μ)
    (hε : 0 < ε) (hg₀ : ∀ z, 0 ≤ g z) (hd₀ : ∀ z, 0 ≤ d z)
    (hb : ∀ᵐ z ∂μ, (f z)^2 ≤ g z * d z) :
    (∫ z, |f z-F z| ∂μ) ≤ (∫ z, min |f z-F z| (ε⁻¹ * G z + |F z|) ∂μ) +
      ε⁻¹ * (∫ z, |g z-G z| ∂μ) + ε * ∫ z, d z ∂μ := by
  have hi : Integrable (fun z => |f z-F z|) μ := (hf.sub hF).abs
  have hj : Integrable (fun z => min |f z-F z| (ε⁻¹*G z+|F z|)) μ :=
    hi.inf ((hG.const_mul _).add hF.abs)
  have hk : Integrable (fun z => ε⁻¹ * |g z-G z|) μ := (hg.sub hG).abs.const_mul _
  have hs : Integrable (fun z => min |f z-F z| (ε⁻¹*G z+|F z|) + ε⁻¹ * |g z-G z|) μ := hj.add hk
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add hj hk,
    ← integral_add hs (hd.const_mul ε)]
  apply integral_mono_ae hi (hs.add (hd.const_mul ε))
  filter_upwards [hb] with z hz
  simp only [Pi.add_apply]
  have hx := inv_nonneg.mpr hε.le
  have hy := mul_nonneg hε.le (hd₀ z)
  rw [← min_add_add_right, ← min_add_add_right, le_min_iff]
  refine ⟨by linarith only [hy, mul_nonneg hx (abs_nonneg (g z-G z))], ?_⟩
  have hxy : (ε⁻¹*g z) * (ε*d z) = g z*d z := by field_simp
  have hle : |f z| ≤ ε⁻¹*g z + ε*d z := by
    apply le_of_sq_le_sq _ (add_nonneg (mul_nonneg hx (hg₀ z)) hy)
    rw [sq_abs]
    nlinarith only [hz,hxy,sq_nonneg (ε⁻¹*g z - ε*d z),sq_nonneg (f z)]
  have hxg := mul_le_mul_of_nonneg_left (le_abs_self (g z-G z)) hx
  linarith only [hxg, hle, abs_sub (f z) (F z)]

end Kinetic
end
