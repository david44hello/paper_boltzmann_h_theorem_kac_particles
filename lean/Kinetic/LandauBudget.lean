module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.LandauScalar
public import Kinetic.RotationFamily
public import Kinetic.MixedWork

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic


def curveCostL (γ : ℝ) (f : Path) (V : CurrentL) (t : ℝ) := actionL γ (f t) (V t)

theorem measurable_curveCostL {f : Path} {V : CurrentL}
    (hf : Measurable (Function.uncurry f)) (hv : Measurable (Function.uncurry V)) (γ : ℝ) :
    Measurable (curveCostL γ f V) := by
  have h₁ : Measurable (fun p : ℝ × Pair => ENNReal.ofReal (‖p.2.2‖^(-γ))) := by fun_prop
  have h₂ := measurable_action_density hv.norm (binary_family hf)
  exact ((h₁.mul h₂).lintegral_prod_right' (ν := volume)).const_mul 2

theorem finite_curveCostL {γ T : ℝ} {f : Path} {V : CurrentL} (h : CurveL γ f V T) :
    ∀ᵐ τ ∂volume.restrict (Ioc 0 T), actionL γ (f τ) (V τ) < ⊤ := by
  have hm : Measurable (fun τ => curveCostL γ f V τ ^ (1/2 : ℝ)) :=
    (measurable_curveCostL h.1.2.1 h.2.1 γ).pow_const _
  filter_upwards [ae_lt_top hm (μ := volume.restrict (Ioc 0 T)) h.2.2.1.ne] with τ ht
  apply lt_top_iff_ne_top.mpr
  intro he
  rw [curveCostL,he,ENNReal.top_rpow_of_pos (by norm_num)] at ht
  exact lt_irrefl _ ht

def arcCurrent (V : CurrentL) (p : ℝ × Pair) := ‖V p.1 p.2‖ * arcWeight p.2

theorem landau_curve_arc {a T s t : ℝ} {f : Path} {V : CurrentL}
    (ha : 0 < a) (hu : a ≤ 4) (h : CurveL (-a) f V T) (hs : 0 ≤ s) (ht : t ≤ T) :
    Integrable (arcCurrent V) ((volume.restrict (Ioc s t)).prod volume) := by
  obtain ⟨M,hM⟩ := h.1.2.2.2
  let C := arcFactor a * (10*M^2)
  have hC : 0 ≤ C := mul_nonneg (sq_nonneg _) (by positivity)
  let A := curveCostL (-a) f V
  have hm : Measurable (fun τ => A τ ^ (1/2 : ℝ)) :=
    (measurable_curveCostL h.1.2.1 h.2.1 _).pow_const _
  have hi := integrable_toReal_of_lintegral_ne_top hm.aemeasurable
    (show (∫⁻ τ in Ioc (0:ℝ) T, A τ ^ (1/2 : ℝ)) ≠ ⊤ from h.2.2.1.ne)
  have hj := hi.mono_measure (Measure.restrict_mono (Ioc_subset_Ioc hs ht) le_rfl)
  have hV : Measurable (arcCurrent V) := h.2.1.norm.mul (arcWeight_meas.comp measurable_snd)
  have hp (p) : 0 ≤ arcCurrent V p := mul_nonneg (norm_nonneg _) (arcWeight_nonneg _)
  have hb : ∀ᵐ τ ∂volume.restrict (Ioc s t),
      Integrable (fun z => arcCurrent V (τ,z)) ∧
      ‖∫ z, ‖arcCurrent V (τ,z)‖‖ ≤ Real.sqrt C * (A τ ^ (1/2:ℝ)).toReal := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae_restrict_of_subset
      (Ioc_subset_Ioc hs ht) (finite_curveCostL h)] with τ hτ hA
    have hτ' : τ ∈ Icc 0 T := ⟨hs.trans hτ.1.le,hτ.2.trans ht⟩
    have hslice : Measurable (V τ) :=
      h.2.1.comp (show Measurable (fun z : Pair => (τ,z)) by fun_prop)
    obtain ⟨hiτ,hbτ⟩ := landau_arc_cs ha hu (h.1.2.2.1 _ hτ') (hM τ hτ') hslice hA
    refine ⟨hiτ,?_⟩
    have hc := work_sqrt_control (a := A τ) (d := 1) (x := ∫ z, arcCurrent V (τ,z)) hC
      (by rw [sq_abs, ENNReal.toReal_one,mul_one,mul_comm]; exact hbτ)
    simp only [Real.norm_of_nonneg (hp _)]
    simpa only [crossRoot,mul_one] using hc
  rw [integrable_prod_iff hV.aestronglyMeasurable]
  exact ⟨hb.mono (fun _ e => e.1), (hj.const_mul (Real.sqrt C)).mono'
    hV.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable (hb.mono (fun _ e => e.2))⟩

end Kinetic
end
