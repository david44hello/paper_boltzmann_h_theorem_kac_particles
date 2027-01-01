module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.LandauAdjoint

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic


theorem landau_regularized_work {a T s t δ η : ℝ} {f : Path} {V : CurrentL}
    (ha : 0 < a) (hu : a ≤ 4) (h : CurveL (-a) f V T)
    (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T) (hd : 0 < δ) (hd' : δ ≤ 1) (he : 0 < η) :
    regEntropy (f t) heavyTail δ η - regEntropy (f s) heavyTail δ η =
      2 * ∑ i : Fin 3, ∫ τ in Ioc s t, pairAdjoint δ (logProfile f δ η τ) (fun z => V τ z i) i := by
  have hw := landau_curve_arc ha hu h hs ht
  have hI := (angular_against_integral
    (angular_against_integrable hd hd' h.2.1 hw (L := fun _ _ => 1) measurable_const
      zero_le_one (fun _ _ v => by simpa using velocityLog_one v))).1
  simp only [one_mul] at hI
  obtain ⟨C,hC,hb⟩ := uniform_log_bound h.1 hd hd' he
  obtain ⟨hl,eq⟩ := angular_against_integral (angular_against_integrable hd hd' h.2.1 hw
    (logProfile_meas h.1.2.1 δ η) hC (fun τ hτ => hb _ ⟨hs.trans hτ.1.le,hτ.2.trans ht⟩))
  refine (smooth_entropy_derivative (Z := gaussianL δ V) h.1 heavyTail_admissible hd hd' he
    (smooth_floor_pos hd) hs hst ht hI hl ?_).trans eq
  filter_upwards with v
  intro r hr
  rcases hr.1.eq_or_lt with e|e
  · subst r
    simp
  exact (gaussianL_increment ha hu h hs e (hr.2.trans ht) hd v).2

theorem component_action_le {f : Density} (hf : Admissible f) (a : ℝ) (V : VectorField)
    (i : Fin 3) :
    scalarAction a (binaryDensity f) (fun z => V z i) ≤ actionL (-a) f V := by
  rw [actionL_scalar,scalarAction_formula,scalarAction_formula,two_mul]
  refine le_trans ?_ le_add_self
  apply lintegral_mono
  intro z
  exact mul_le_mul_right (quadratic_component (binary_nonneg hf.2.1 z) (V z) i) _

end Kinetic
end
