module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

private theorem angular_image :
    (fun θ : ℝ => (1 - Real.cos θ) / 2) '' Ioo (0:ℝ) Real.pi = Ioo (0:ℝ) 1 := by
  ext p
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    have h1 : Real.cos θ < Real.cos 0 :=
      Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ (Ioo_subset_Icc_self hθ) hθ.1
    have h2 : Real.cos Real.pi < Real.cos θ :=
      Real.strictAntiOn_cos (Ioo_subset_Icc_self hθ) ⟨Real.pi_pos.le, le_rfl⟩ hθ.2
    rw [Real.cos_zero] at h1
    rw [Real.cos_pi] at h2
    show (0:ℝ) < (1 - Real.cos θ) / 2 ∧ (1 - Real.cos θ) / 2 < 1
    constructor <;> linarith
  · rintro ⟨h0, h1⟩
    have hc : Real.cos (Real.arccos (1 - 2 * p)) = 1 - 2 * p :=
      Real.cos_arccos (by linarith) (by linarith)
    refine ⟨Real.arccos (1 - 2 * p), ⟨?_, ?_⟩, ?_⟩
    · refine lt_of_le_of_ne (Real.arccos_nonneg _) ?_
      intro h
      rw [← h, Real.cos_zero] at hc
      linarith
    · refine lt_of_le_of_ne (Real.arccos_le_pi _) ?_
      intro h
      rw [h, Real.cos_pi] at hc
      linarith
    · show (1 - Real.cos (Real.arccos (1 - 2 * p))) / 2 = p
      rw [hc]
      ring

private theorem angular_hasDeriv (θ : ℝ) :
    HasDerivAt (fun x : ℝ => (1 - Real.cos x) / 2) (Real.sin θ / 2) θ := by
  have h : HasDerivAt (fun x : ℝ => (1 - Real.cos x) / 2) (-(-Real.sin θ) / 2) θ :=
    ((Real.hasDerivAt_cos θ).const_sub (1:ℝ)).div_const 2
  rw [neg_neg] at h
  exact h

private theorem angular_injOn :
    InjOn (fun θ : ℝ => (1 - Real.cos θ) / 2) (Ioo (0:ℝ) Real.pi) := by
  intro x hx y hy hxy
  have hxy' : (1 - Real.cos x) / 2 = (1 - Real.cos y) / 2 := hxy
  have hcos : Real.cos x = Real.cos y := by linarith
  exact Real.injOn_cos (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy) hcos

theorem angular_moment_change {b : ℝ → ℝ} (hb : Measurable b)
    (hp : ∀ θ ∈ Ioo 0 Real.pi, 0 ≤ b θ) :
    (∫⁻ p in Ioo (0:ℝ) 1, ENNReal.ofReal (b (Real.arccos (1-2*p)) *
      Real.arccos (1-2*p)^2)) =
    ∫⁻ θ in Ioo (0:ℝ) Real.pi,
      ENNReal.ofReal (b θ * θ ^ (2:ℝ) * Real.sin θ / 2) := by
  have hderiv : ∀ θ ∈ Ioo (0:ℝ) Real.pi,
      HasDerivWithinAt (fun x : ℝ => (1 - Real.cos x) / 2) (Real.sin θ / 2)
        (Ioo (0:ℝ) Real.pi) θ :=
    fun θ _ => (angular_hasDeriv θ).hasDerivWithinAt
  rw [← angular_image]
  refine (lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hderiv
    angular_injOn (fun p : ℝ => ENNReal.ofReal (b (Real.arccos (1-2*p)) *
      Real.arccos (1-2*p)^2))).trans ?_
  refine setLIntegral_congr_fun measurableSet_Ioo ?_
  intro θ hθ
  show ENNReal.ofReal |Real.sin θ / 2| *
      ENNReal.ofReal (b (Real.arccos (1 - 2 * ((1 - Real.cos θ) / 2))) *
        Real.arccos (1 - 2 * ((1 - Real.cos θ) / 2)) ^ 2) =
      ENNReal.ofReal (b θ * θ ^ (2:ℝ) * Real.sin θ / 2)
  have hcos : 1 - 2 * ((1 - Real.cos θ) / 2) = Real.cos θ := by ring
  have harc : Real.arccos (Real.cos θ) = θ := Real.arccos_cos hθ.1.le hθ.2.le
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hhalf : 0 < Real.sin θ / 2 := by linarith
  have hsq : θ ^ (2:ℝ) = θ ^ 2 := by
    first
      | exact Real.rpow_two θ
      | exact_mod_cast Real.rpow_natCast θ 2
  rw [hcos, harc, abs_of_pos hhalf, ← ENNReal.ofReal_mul hhalf.le, hsq]
  congr 1
  ring

end Kinetic
end
