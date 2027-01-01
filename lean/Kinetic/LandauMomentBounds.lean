module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.MomentBudget

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic


def angularSecond (φ : Density) (i : Fin 3) (z : Pair) :=
  rotationD (fun x => testL φ x i) z i

theorem angularSecond_limit {p : Density} {φ : ℕ → Density} {M : ℝ}
    (h : MomentTests p φ M) (z : Pair) (i : Fin 3) :
    ∀ᶠ n in atTop, angularSecond (φ n) i z = 0 := by
  obtain ⟨hp,_,hl,hφ,he,_⟩ := h
  filter_upwards [he (z.1 + (1/2:ℝ) • z.2),he (z.1 - (1/2:ℝ) • z.2)] with n h₁ h₂
  have ha : Continuous (fun z : Pair => z.1 + (1/2:ℝ) • z.2) := by fun_prop
  have hb : Continuous (fun z : Pair => z.1 - (1/2:ℝ) • z.2) := by fun_prop
  have hh : (fun x => testL (φ n) x i) =ᶠ[𝓝 z] (fun _ => (0:ℝ)) := by
    filter_upwards [ha.continuousAt.eventually (h₁.fderiv (𝕜 := ℝ)),
      hb.continuousAt.eventually (h₂.fderiv (𝕜 := ℝ))]
      with x hx hy
    have hzero := congrArg (fun v : Vel => v i) (hl x)
    rw [testL_component (hφ n).1,hx,hy,← testL_component hp]
    exact hzero
  change fderiv ℝ (fun x => testL (φ n) x i) z (0,tangent i z.2) = 0
  rw [hh.fderiv_eq]
  simp

def directTermL (V : CurrentL) (φ : Density) (i : Fin 3) (p : ℝ × Pair) :=
  V p.1 p.2 i * testL φ p.2 i

def nearTermL (V : CurrentL) (φ : Density) (i : Fin 3) (p : ℝ × Pair) :=
  nearAxis p.2 * directTermL V φ i p

def farTermL (γ : ℝ) (f : Path) (φ : Density) (i : Fin 3) (p : ℝ × Pair) :=
  outerRateL γ p.2 * angularSecond φ i p.2 * binaryDensity (f p.1) p.2

theorem directTermL_measurable {V : CurrentL} (hv : Measurable (Function.uncurry V))
    {φ : Density} (h : IsTest φ) (i : Fin 3) : Measurable (directTermL V φ i) :=
  (component_measurable hv i).mul ((smooth_testL h.1 i).continuous.measurable.comp measurable_snd)

theorem nearTermL_measurable {V : CurrentL} (hv : Measurable (Function.uncurry V))
    {φ : Density} (h : IsTest φ) (i : Fin 3) : Measurable (nearTermL V φ i) :=
  (nearAxis_smooth.continuous.measurable.comp measurable_snd).mul (directTermL_measurable hv h i)

theorem farTermL_measurable {f : Path} (hf : Measurable (Function.uncurry f))
    {φ : Density} (h : IsTest φ) (γ : ℝ) (i : Fin 3) : Measurable (farTermL γ f φ i) :=
  (((outerRateL_smooth γ).continuous.measurable.comp measurable_snd).mul
    ((smooth_rotationD (smooth_testL h.1 i) i).continuous.measurable.comp measurable_snd)).mul
      (binary_family hf)

theorem nearTermL_bound {φ : Density} (h : IsTest φ) {M : ℝ} (hM : 0 ≤ M)
    (hb : GradientBound φ M) (V : CurrentL) (i : Fin 3) (p : ℝ × Pair) :
    ‖nearTermL V φ i p‖ ≤ 2*M * arcCurrent V p := by
  rw [nearTermL,directTermL,norm_mul,Real.norm_of_nonneg (nearAxis_mem _).1,norm_mul,
    Real.norm_eq_abs (testL _ _ _)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (PiLp.norm_apply_le _ _)
    (angular_first_bound h.1 hM hb _ _) (abs_nonneg _) (norm_nonneg _))
      (nearAxis_mem p.2).1).trans ?_
  calc
    _ = (‖V p.1 p.2‖ * M) * (nearAxis p.2 * ‖p.2.2‖^2) := by ring
    _ ≤ (‖V p.1 p.2‖ * M) * (2 * arcWeight p.2) :=
      mul_le_mul_of_nonneg_left (nearAxis_bound _) (by positivity)
    _ = _ := by unfold arcCurrent; ring

theorem farTermL_bound {φ : Density} (h : IsTest φ) {M : ℝ} (hM : 0 ≤ M)
    (hb : GradientBound φ M) {γ : ℝ} (hγ : γ ≤ 0) (f : Path) (i : Fin 3)
    (p : ℝ × Pair) (hf : Admissible (f p.1)) :
    ‖farTermL γ f φ i p‖ ≤ M * pairBudget f p := by
  have h₀ := binary_nonneg hf.2.1 p.2
  rw [farTermL,norm_mul,Real.norm_of_nonneg h₀,norm_mul,
    Real.norm_of_nonneg (outerRateL_mem hγ _).1,Real.norm_eq_abs,pairBudget,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_left (abs_nonneg _) (outerRateL_mem hγ _).2).trans
      ((angular_second_bound h.1 hM hb _ _).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hM))) h₀

end Kinetic
end
