module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Moll
public import Kinetic.MollJoint
public import Kinetic.MollLimit

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

open scoped ContDiff

private theorem integrate_factors {u v w : (ℝ × Pair) × Pair → ℝ}
    (hu : Measurable u) (hv : Measurable v) (hw : Measurable w) :
    Measurable (fun p : ℝ × Pair => -(∫ x : Pair, u (p,x) * v (p,x) * w (p,x))) :=
  (((hu.mul hv).mul hw).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable.neg

private theorem endpoint_joint {f : Path} (hf : Measurable (Function.uncurry f)) (a : ℝ) :
    Measurable fun p : (ℝ × Pair) × Pair => f p.1.1 (p.2.1 + a • p.2.2) := by
  exact hf.comp (show Measurable (fun p : (ℝ × Pair) × Pair =>
    (p.1.1, p.2.1 + a • p.2.2)) from
      (continuous_fst.fst.prodMk (continuous_snd.fst.add
        (continuous_snd.snd.const_smul a))).measurable)

private theorem moll_kernel (k : Pair × Pair → ℝ) (hk : Continuous k) :
    Measurable fun p : (ℝ × Pair) × Pair => k (p.1.2, p.2) :=
  (hk.comp (continuous_fst.snd.prodMk continuous_snd)).measurable

theorem smoothed_joint {f : Path} (hf : Measurable (Function.uncurry f))
    (n : ℕ) (i : Fin 3) :
    Measurable fun p : ℝ × Pair => smoothed n (f p.1) i p.2 := by
  have h₁ := endpoint_joint hf (1/2)
  have h₂ := endpoint_joint hf (-(1/2))
  simp only [neg_smul, ← sub_eq_add_neg] at h₂
  exact integrate_factors h₁ h₂ (moll_kernel _ (rotation_joint_continuous n i))

theorem selected_measurable {f : Path} (hf : Measurable (Function.uncurry f)) :
    Measurable (Function.uncurry (selectedPath f)) := by
  let F : ℝ × Pair → Fin 3 → ℝ := fun x i => limsup (fun n => smoothed n (f x.1) i x.2) atTop
  have hF : Measurable F := by
    apply measurable_pi_lambda
    intro i
    exact measurable_coord_limit fun n => smoothed_joint hf n i
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).measurable.comp hF


end Kinetic
end
