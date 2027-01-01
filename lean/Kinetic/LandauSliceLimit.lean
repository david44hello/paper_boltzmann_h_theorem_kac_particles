module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.LandauCutLimit

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic


def widthFactor := actionConstant 1 * preservationConstant 1

theorem widthFactor_nonneg : 0 ≤ widthFactor := by
  exact mul_nonneg (actionConstant_nonneg _) (by unfold preservationConstant; positivity)

def componentWork (f : Density) (V G : VectorField) (i : Fin 3) :=
  scalarWork (binaryDensity f) (fun z => G z i) (fun z => V z i)

theorem landau_slice_limit {a : ℝ} (ha : 0 < a) (hu : a ≤ 4)
    {f : Density} {V G : VectorField} (hf : Admissible f)
    (hv : Measurable V) (hg : Measurable G) (hA : actionL (-a) f V < ⊤)
    (hD : actionL (-a) f V ≠ 0 → AngularGradient f G ∧ actionL a f G < ⊤)
    (i : Fin 3) {d : ℕ → ℝ} (hd : ∀ n, 0 < d n) (ht : Tendsto d atTop (𝓝 0)) :
    Integrable (componentWork f V G i) ∧
    (∫ z, |componentWork f V G i z|)^2 ≤ (actionL (-a) f V).toReal * (actionL a f G).toReal ∧
    (∀ n, |landauFixed (d n) i f (fun z => V z i)|^2 ≤
      widthFactor * (actionL (-a) f V).toReal * (actionL a f G).toReal) ∧
    Tendsto (fun n => landauFixed (d n) i f (fun z => V z i)) atTop
      (𝓝 (∫ z, componentWork f V G i z)) := by
  let F := binaryDensity f
  let U := fun z => V z i
  let H := fun z => G z i
  have hm : Measurable F := binary_measurable hf.1
  have hp : ∀ z, 0 ≤ F z := binary_nonneg hf.2.1
  have hi : Integrable F := binary_integrable hf.2.2.1
  have hU : Measurable U := component_measurable hv i
  have hG : Measurable H := component_measurable hg i
  have h₁ := component_action_le hf a V i
  have hfin : scalarAction a F U < ⊤ := h₁.trans_lt hA
  have he (n) : landauFixed (d n) i f U = smoothScalarIntegral (d n) i F U := by
    rw [landauFixed,binary_smoothing (hd n)]
    rfl
  change _ ∧ _ ∧ (∀ n, |landauFixed (d n) i f U|^2 ≤ _) ∧
    Tendsto (fun n => landauFixed (d n) i f U) _ _
  simp_rw [he]
  by_cases hz : actionL (-a) f V = 0
  · have hzero : scalarAction a F U = 0 := nonpos_iff_eq_zero.mp (h₁.trans hz.le)
    have hn (n) : smoothScalarIntegral (d n) i F U = 0 := by
      have hs := landau_action_smoothing ha hu (hd n) hi hm hp (binary_even f) hU hfin
      rw [hzero,mul_zero] at hs
      exact scalarIntegral_zero (smoothPair_meas hm _) (smoothPair_nonneg hp (hd n))
        (smoothFlux_meas hU _) (nonpos_iff_eq_zero.mp hs) _
    have heq : componentWork f V G i =ᵐ[volume] 0 := by
      filter_upwards [(actionL_zero hf hv _).mp hz] with z hvz
      simp [componentWork,scalarWork,hvz]
    refine ⟨integrable_zero _ _ _ |>.congr heq.symm, ?_, ?_, ?_⟩
    · rw [integral_eq_zero_of_ae (heq.mono fun z h => abs_eq_zero.mpr h)]
      simp [hz]
    · simp [hn,hz]
    · rw [integral_eq_zero_of_ae heq]
      simp_rw [hn]
      exact tendsto_const_nhds
  obtain ⟨hw,hD'⟩ := hD hz
  have h₂ := component_action_le hf (-a) G i
  rw [neg_neg] at h₂
  have hfin' : scalarAction (-a) F H < ⊤ := h₂.trans_lt hD'
  have hb := mul_le_mul (ENNReal.toReal_mono hA.ne h₁)
    (ENNReal.toReal_mono hD'.ne h₂) ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hcs := scalar_work_cs hm hp hU hm hG (fun _ => le_rfl) hfin hfin'
  have hpres (δ) (hδ : 0 < δ) := landau_preservation hδ ha hu hf hg hw i hfin'
  refine ⟨hcs.1,hcs.2.trans hb,?_,scalar_integral_limit (i := i) ha hu hi hm hp
    (binary_even f) hU hG hfin hfin' ?_ hpres hd ht⟩
  · intro n
    have h := (smooth_scalar_bound ha hu (hd n) hi hm hp (binary_even f) hU hfin hfin' i
      (hpres _ (hd n))).2
    refine (abs_integral_sq _).trans (h.trans ?_)
    rw [mul_assoc widthFactor]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hb widthFactor_nonneg)
    unfold widthFactor F U H
    ring
  · intro δ hδ
    funext z
    exact angularSmooth_weak hδ ha hu hf hg hw i hfin' z.1 z.2

end Kinetic
end
