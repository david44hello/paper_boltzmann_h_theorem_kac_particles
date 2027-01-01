module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

private theorem continuous_gronwall_aux {g : ℝ → ℝ} {a T C : ℝ}
    (ht : 0 ≤ T) (hc : 0 ≤ C) (hg : Continuous g)
    (bound : ∀ t ∈ Icc 0 T, g t ≤ a + C * ∫ s in (0 : ℝ)..t, g s) :
    g T ≤ Real.exp (C * T) * a := by
  let p : ℝ → ℝ := fun t => a + C * ∫ s in (0 : ℝ)..t, g s
  have hp (t : ℝ) : HasDerivAt p (C * g t) t := by
    have hd : HasDerivAt (fun x : ℝ => ∫ s in (0 : ℝ)..x, g s) (g t) t :=
      intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
        hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
    exact (hd.const_mul C).const_add a
  let z : ℝ → ℝ := fun t => Real.exp (-(C * t)) * p t
  have hz (t : ℝ) :
      HasDerivAt z (Real.exp (-(C * t)) * (C * (g t - p t))) t := by
    have he : HasDerivAt (fun x : ℝ => Real.exp (-(C * x)))
        (Real.exp (-(C * t)) * (-C)) t := by
      simpa only [mul_one, neg_mul] using ((hasDerivAt_id' t).const_mul (-C)).exp
    rw [show Real.exp (-(C * t)) * (C * (g t - p t)) =
        Real.exp (-(C * t)) * (-C) * p t +
          Real.exp (-(C * t)) * (C * g t) by ring]
    exact he.mul (hp t)
  have hdiff : Differentiable ℝ z := fun t => (hz t).differentiableAt
  have hanti : AntitoneOn z (Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
      hdiff.continuous.continuousOn hdiff.differentiableOn ?_
    intro t hmem
    rw [(hz t).deriv]
    have hgp : g t ≤ p t := bound t (interior_subset hmem)
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (mul_nonpos_of_nonneg_of_nonpos hc (sub_nonpos.mpr hgp))
  have hT : T ∈ Icc (0 : ℝ) T := ⟨ht, le_rfl⟩
  have hzero : z 0 = a := by simp [z, p]
  have hzT : z T ≤ z 0 := hanti ⟨le_rfl, ht⟩ hT ht
  rw [hzero] at hzT
  calc
    g T ≤ p T := bound T hT
    _ = Real.exp (C * T) * z T := by
      dsimp only [z]
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (C * T) * a :=
      mul_le_mul_of_nonneg_left hzT (Real.exp_pos _).le

/-- Integral Gronwall bound without a differentiability assumption on h. -/
theorem weak_Gronwall {h : ℝ → ℝ} {T C : ℝ} (ht : 0 ≤ T) (hc : 0 ≤ C)
    (hi : IntervalIntegrable h volume 0 T)
    (ineq : ∀ t ∈ Icc 0 T, h t ≤ h 0 + C * ∫ s in (0 : ℝ)..t, h s) :
    h T ≤ Real.exp (C*T) * h 0 := by
  let f : ℝ → ℝ := fun t => h 0 + C * ∫ s in (0 : ℝ)..t, h s
  have hf : ContinuousOn f (Icc 0 T) := by
    have hprim : ContinuousOn (fun t : ℝ => ∫ s in (0 : ℝ)..t, h s)
        (uIcc 0 T) := by
      have hioc : IntegrableOn h (Ioc 0 T) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).1 hi
      have hicc : IntegrableOn h (uIcc 0 T) volume := by
        rw [uIcc_of_le ht]
        have heq : Ioc (0 : ℝ) T =ᵐ[volume] Icc 0 T := Ioc_ae_eq_Icc
        rw [IntegrableOn, ← Measure.restrict_congr_set heq]
        exact hioc
      exact intervalIntegral.continuousOn_primitive_interval hicc
    rw [uIcc_of_le ht] at hprim
    exact continuousOn_const.add (continuousOn_const.mul hprim)
  let r : ℝ → ℝ := fun t => max 0 (min t T)
  have hr : Continuous r :=
    continuous_const.max (continuous_id.min continuous_const)
  have hrmem (t : ℝ) : r t ∈ Icc (0 : ℝ) T :=
    ⟨le_max_left _ _, max_le ht (min_le_right _ _)⟩
  let g : ℝ → ℝ := f ∘ r
  have hg : Continuous g := by
    rw [← continuousOn_univ]
    exact hf.comp hr.continuousOn (fun t _ => hrmem t)
  have hgf (t : ℝ) (hmem : t ∈ Icc (0 : ℝ) T) : g t = f t := by
    change f (max 0 (min t T)) = f t
    rw [min_eq_left hmem.2, max_eq_right hmem.1]
  have hle (t : ℝ) (hmem : t ∈ Icc (0 : ℝ) T) : h t ≤ g t := by
    rw [hgf t hmem]
    exact ineq t hmem
  refine (hle T ⟨ht, le_rfl⟩).trans
    (continuous_gronwall_aux (a := h 0) ht hc hg ?_)
  intro t hmem
  have hit : IntervalIntegrable h volume 0 t := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hmem.1).2
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).1 hi).mono_set
      (fun s hs => ⟨hs.1, hs.2.trans hmem.2⟩)
  have hint : (∫ s in (0 : ℝ)..t, h s) ≤ ∫ s in (0 : ℝ)..t, g s := by
    refine intervalIntegral.integral_mono_on hmem.1 hit (hg.intervalIntegrable 0 t) ?_
    intro s hs
    exact hle s ⟨hs.1, hs.2.trans hmem.2⟩
  rw [hgf t hmem]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hint hc)

end Kinetic
end
