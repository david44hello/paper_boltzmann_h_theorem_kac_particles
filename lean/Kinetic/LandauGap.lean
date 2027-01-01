module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.LandauPolar
public import Kinetic.LandauBudget
public import Kinetic.IntegrateTime
public import Kinetic.FluxZero
public import Kinetic.Gradient

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic


def workAtL (f : Density) (V G : VectorField) :=
  2 * ∫⁻ z : Pair, ENNReal.ofReal (inner ℝ (V z) (G z) / binaryDensity f z)

theorem measurable_workAtL {f : Path} {V G : CurrentL}
    (hf : Measurable (Function.uncurry f)) (hv : Measurable (Function.uncurry V))
    (hg : Measurable (Function.uncurry G)) :
    Measurable (fun t => workAtL (f t) (V t) (G t)) := by
  have hi : Continuous (fun p : Vel × Vel => inner ℝ p.1 p.2) :=
    continuous_fst.inner continuous_snd
  have hm := (hi.measurable.comp (hv.prodMk hg)).div (binary_family hf)
  exact (hm.ennreal_ofReal.lintegral_prod_right' (ν := volume)).const_mul 2

theorem measurable_naturalL (γ : ℝ) {G : CurrentL}
    (hg : Measurable (Function.uncurry G)) :
    Measurable (Function.uncurry (naturalL γ G)) :=
  (show Measurable (fun p : ℝ × Pair => -(‖p.2.2‖ ^ γ)) by fun_prop).smul hg

theorem actionL_zero {f : Density} {V : VectorField} (hf : Admissible f)
    (hv : Measurable V) (γ : ℝ) :
    actionL γ f V = 0 ↔ V =ᵐ[volume] 0 := by
  let r := radialPower (-γ)
  have hm : Measurable (fun z : Pair => r z.2 * binaryDensity f z) :=
    ((radialPower_weight (-γ)).1.comp measurable_snd).mul (binary_measurable hf.1)
  have hn (z : Pair) : 0 ≤ r z.2 * binaryDensity f z :=
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (mul_nonneg (hf.2.1 _) (hf.2.1 _))
  have he : actionL γ f V =
      2 * ∫⁻ z : Pair, quadratic ‖V z‖ (r z.2 * binaryDensity f z) := by
    have ha := actionL_scalar (-γ) f V
    rw [neg_neg] at ha
    rw [ha]
    congr 1
    apply lintegral_congr
    intro z
    change quadratic ‖V z‖ (r z.2 * logMean (binaryDensity f z) (binaryDensity f z)) = _
    simp only [logMean,ite_true]
  rw [he,mul_eq_zero,integrated_zero hv.norm hm hn]
  simp [Filter.EventuallyEq]

theorem landau_gap_at (γ : ℝ) {f : Density} {V G : VectorField}
    (hf : Admissible f) (hv : Measurable V) (hg : Measurable G)
    (hz : ∀ᵐ z : Pair, binaryDensity f z = 0 → G z = 0) :
    2 * workAtL f (-V) G + actionL γ f (V - fun z => (-(‖z.2‖ ^ γ)) • G z) =
      actionL γ f V + productionWith γ f G + 2 * workAtL f V G := by
  let W : VectorField := V - fun z => (-(‖z.2‖ ^ γ)) • G z
  let c (a : ℝ) (U : VectorField) (z : Pair) :=
    ENNReal.ofReal (‖z.2‖^a) * quadratic ‖U z‖ (binaryDensity f z)
  let p (U : VectorField) (z : Pair) := ENNReal.ofReal (inner ℝ (U z) (G z) / binaryDensity f z)
  have hw : Measurable W := hv.sub
    ((show Measurable (fun z : Pair => -(‖z.2‖ ^ γ)) by fun_prop).smul hg)
  have hc (a : ℝ) {U : VectorField} (hu : Measurable U) : Measurable (c a U) :=
    (show Measurable (fun z : Pair => ENNReal.ofReal (‖z.2‖ ^ a)) by fun_prop).mul
      (measurable_action_density hu.norm (binary_measurable hf.1))
  have hp {U : VectorField} (hu : Measurable U) : Measurable (p U) := by
    have hi : Continuous (fun q : Vel × Vel => inner ℝ q.1 q.2) :=
      continuous_fst.inner continuous_snd
    exact ((hi.measurable.comp (hu.prodMk hg)).div (binary_measurable hf.1)).ennreal_ofReal
  have h : ∀ᵐ z : Pair, 2 * p (-V) z + c (-γ) W z = c (-γ) V z + c γ G z + 2 * p V z := by
    filter_upwards [hz,pair_norm_pos] with z h₀ hk
    have hn : 0 ≤ binaryDensity f z := mul_nonneg (hf.2.1 _) (hf.2.1 _)
    obtain he | he := landau_polar (Real.rpow_pos_of_pos hk γ) hn (V z) (G z)
    · simpa only [p,c,W,Pi.neg_apply,inner_neg_left,neg_div,Real.rpow_neg hk.le,
        Pi.sub_apply,neg_smul,sub_neg_eq_add] using he
    · simp [p,c,W,h₀ he,quadratic]
  have he := integrated_time (μ := volume) (hp (U := -V) hv.neg) (hp hv)
    (hc (-γ) hv) (hc γ hg) (hc (-γ) hw) h
  have he' := congrArg (fun x : ℝ≥0∞ => 2*x) he
  simp only [mul_add] at he'
  exact he'

end Kinetic
end
