module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.MetricDerivative
public import Kinetic.MetricFiber

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Transport

variable {γ E T : ℝ} {b : ℝ → ℝ} {φ : Density} {f g : Path} {m : ℝ → ℝ}

def amp (B : Kernel) (g : Path) (m : ℝ → ℝ) (p : ℝ × Collision) :=
  Real.sqrt (m p.1 * mobility B g p.1 p.2)

def gen (B : Kernel) (g : Path) (m : ℝ → ℝ) (φ : Density) (p : ℝ × Collision) :=
  amp B g m p * jump φ p.2 / 2

theorem amp_meas (hb : Angular b) (hg : Measurable (Function.uncurry g))
    (hm : Measurable m) (γ : ℝ) :
    Measurable (amp (power γ b) g m) := by
  obtain ⟨hr,hx,hy⟩ := joint_inputs (γ := γ) hb.1 hg
  exact ((hm.comp measurable_fst).mul (measurable_mobility hr hx hy)).sqrt

theorem mobility_nn {t : ℝ} (h : Admissible (g t)) (γ : ℝ) (b : ℝ → ℝ)
    (z : Collision) : 0 ≤ mobility (power γ b) g t z :=
  mul_nonneg (rate_nonneg _ _ _) (mean_nonneg (mul_nonneg (h.2.1 _) (h.2.1 _))
    (mul_nonneg (h.2.1 _) (h.2.1 _)))

theorem gen_sq {t : ℝ} (h : Admissible (g t)) (hm : 0 ≤ m t)
    (γ : ℝ) (b : ℝ → ℝ) (φ : Density) (z : Collision) :
    gen (power γ b) g m φ (t,z) ^ 2 = m t / 4 * dual γ b φ (g t) z := by
  simp only [gen,amp,div_pow,mul_pow,Real.sq_sqrt (mul_nonneg hm (mobility_nn h γ b z))]
  unfold dual scaledJump mobility
  ring

theorem dual_integrable (hl : -4 ≤ γ) (hu : γ < 0) (hb : Angular b) (hφ : IsTest φ)
    {u : Density} (h : InBall E u) : Integrable (dual γ b φ u) collisionLaw := by
  have hi := mean_integrable (incoming_weight hl hu hb hφ h) (outgoing_weight hl hu hb hφ h)
  simp only [incomingWeight,outgoingWeight,mean_scale (scaled_nn _ _ _ _)] at hi
  exact hi

theorem dualSize_finite (hl : -4 ≤ γ) (hu : γ < 0) (hb : Angular b) (hφ : IsTest φ)
    {u : Density} (h : InBall E u) : dualSize γ b φ u < ⊤ := by
  obtain ⟨C,_,hc,hC⟩ := bounded_dualSize hl hu hb E hφ
  exact (hC _ h).trans_lt hc

theorem dualSize_real (hl : -4 ≤ γ) (hu : γ < 0) (hb : Angular b) (hφ : IsTest φ)
    {u : Density} (h : InBall E u) :
    (dualSize γ b φ u).toReal = Real.sqrt ((∫ z, dual γ b φ u z ∂collisionLaw) / 4) := by
  rw [dualSize,← ofReal_integral_eq_lintegral_ofReal (dual_integrable hl hu hb hφ h)
    (ae_of_all _ (dual_nn _ _ _ h.1.2.1)),← ENNReal.toReal_rpow,ENNReal.toReal_div,
    ENNReal.toReal_ofReal (integral_nonneg (dual_nn _ _ _ h.1.2.1)),
    ENNReal.toReal_ofNat,Real.sqrt_eq_rpow]

theorem gen_size (hl : -4 ≤ γ) (hu : γ < 0) (hb : Angular b) (hφ : IsTest φ)
    {t : ℝ} (h : InBall E (g t)) (hm : 0 ≤ m t) :
    size collisionLaw (fun z => gen (power γ b) g m φ (t,z)) =
      Real.sqrt (m t) * (dualSize γ b φ (g t)).toReal := by
  simp only [size,gen_sq h.1 hm,integral_const_mul,dualSize_real hl hu hb hφ h]
  rw [← Real.sqrt_mul hm]
  congr 1
  ring

end Transport

end Kinetic
end
