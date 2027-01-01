module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.MetricGenerator
public import Kinetic.MetricRestriction

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Transport

structure Lift (γ : ℝ) (b : ℝ → ℝ) (E T : ℝ) (f g : Path) (m : ℝ → ℝ) : Prop where
  lo : -4 ≤ γ
  hi : γ < 0
  angles : Angular b
  initial : ∀ t ∈ Icc 0 T, InBall E (f t)
  ac : MetricAC (power γ b) E T f
  bound : EnergyBound g T
  agrees : Agrees T f g
  ball : ∀ t ∈ Icc 0 T, InBall E (g t)
  speed : IsSpeed (power γ b) E T f (fun t => ENNReal.ofReal (m t))
  meas : Measurable m
  int : Integrable m (times T)
  nonneg : ∀ᵐ t ∂times T, 0 ≤ m t

variable {γ E T : ℝ} {b : ℝ → ℝ} {φ ψ : Density} {f g : Path} {m : ℝ → ℝ}

def rootSpeed (m : ℝ → ℝ) (t : ℝ) := Real.sqrt (m t)

theorem Lift.root_mem (P : Lift γ b E T f g m) : MemLp (rootSpeed m) 2 (times T) := by
  rw [memLp_two_iff_integrable_sq (show Measurable (rootSpeed m) from P.meas.sqrt).aestronglyMeasurable]
  exact P.int.congr (P.nonneg.mono fun t ht => (Real.sq_sqrt ht).symm)

theorem Lift.gen_mem (P : Lift γ b E T f g m) (hφ : IsTest φ) :
    MemLp (gen (power γ b) g m φ) 2 (slab T) := by
  let := collision_sigma_finite
  have hm : Measurable (gen (power γ b) g m φ) :=
    ((amp_meas P.angles P.bound.2.1 P.meas γ).mul
      ((jump_meas hφ).comp measurable_snd)).div_const _
  obtain ⟨C,_,hc,hC⟩ := bounded_dualSize P.lo P.hi P.angles E hφ
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable,
    integrable_prod_iff (hm.pow_const (2:ℕ)).aestronglyMeasurable]
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioc,P.nonneg] with t ht hmt
    have h := P.ball t (Ioc_subset_Icc_self ht)
    simp only [gen_sq h.1 hmt]
    exact (dual_integrable P.lo P.hi P.angles hφ h).const_mul _
  · refine (P.int.mul_const (C.toReal ^ 2)).mono'
      (hm.pow_const (2:ℕ)).norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc,P.nonneg] with t ht hmt
    have h := P.ball t (Ioc_subset_Icc_self ht)
    simp only [Real.norm_of_nonneg (sq_nonneg _)]
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => sq_nonneg _)),← size_sq,
      gen_size P.lo P.hi P.angles hφ h hmt,mul_pow,Real.sq_sqrt hmt]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ENNReal.toReal_nonneg
      (ENNReal.toReal_mono hc.ne (hC _ h)) _) hmt

def Lift.vector (P : Lift γ b E T f g m) (hφ : IsTest φ) : Space T :=
  (P.gen_mem hφ).toLp _

theorem Lift.vector_ae (P : Lift γ b E T f g m) (hφ : IsTest φ) :
    ∀ᵐ t ∂times T, ∀ᵐ z ∂collisionLaw, P.vector hφ (t,z) = gen (power γ b) g m φ (t,z) := by
  let := collision_sigma_finite
  exact Measure.ae_ae_of_ae_prod (P.gen_mem hφ).coeFn_toLp

end Transport

end Kinetic
end
