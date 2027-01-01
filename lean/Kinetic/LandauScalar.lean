module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.ArcControl
public import Kinetic.LandauChain

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic


def radialPower (a : ℝ) (k : Vel) := ‖k‖ ^ (-a)

theorem radialPower_weight (a : ℝ) : PowerWeight a 1 (radialPower a) := by
  refine ⟨by unfold radialPower; fun_prop, le_rfl, ?_, ?_⟩ <;>
    intro k hk <;> simp [radialPower]

def scalarAction (a : ℝ) (F U : Pair → ℝ) :=
  rotA (LinearIsometryEquiv.refl ℝ Vel) (radialPower a) F U

theorem quadratic_weight {a : ℝ} {k : Vel} (hk : 0 < ‖k‖) (u x : ℝ) :
    quadratic u (radialPower a k * x) = ENNReal.ofReal (‖k‖^a) * quadratic u x := by
  have h : 0 < ‖k‖ ^ a := Real.rpow_pos_of_pos hk _
  rw [radialPower,Real.rpow_neg hk.le]
  by_cases hu : u = 0
  · simp [quadratic,hu]
  by_cases hx : x = 0
  · simp [quadratic,hu,hx,ENNReal.mul_top (ENNReal.ofReal_pos.mpr h).ne']
  have hw := mul_ne_zero (inv_ne_zero h.ne') hx
  rw [quadratic,ite_eq_right hu,ite_eq_right hw,quadratic,ite_eq_right hu,
    ite_eq_right hx, ← ENNReal.ofReal_mul h.le]
  congr 1
  field_simp

theorem scalarAction_formula (a : ℝ) (F U : Pair → ℝ) :
    scalarAction a F U = ∫⁻ z : Pair, ENNReal.ofReal (‖z.2‖^a) * quadratic (U z) (F z) := by
  apply lintegral_congr_ae
  filter_upwards [pair_norm_pos] with z hz
  change quadratic (U z) (radialPower a z.2 * logMean (F z) (F z)) = _
  simp only [logMean,ite_true]
  exact quadratic_weight hz _ _

theorem actionL_scalar (a : ℝ) (f : Density) (V : VectorField) :
    actionL (-a) f V = 2 * scalarAction a (binaryDensity f) (fun z => ‖V z‖) := by
  rw [actionL,neg_neg,scalarAction_formula]
  rfl

theorem productionWith_scalar (a : ℝ) (f : Density) (G : VectorField) :
    productionWith (-a) f G = 2 * scalarAction (-a) (binaryDensity f) (fun z => ‖G z‖) := by
  rw [productionWith,scalarAction_formula]
  rfl

/-- Proposition 4.2(c) is the identity-rotation case of the quadratic estimate. -/
theorem landau_action_smoothing {a δ : ℝ} (ha : 0 < a) (hu : a ≤ 4) (hd : 0 < δ)
    {F U : Pair → ℝ} (hf : Integrable F) (hm : Measurable F) (hp : ∀ z, 0 ≤ F z)
    (he : evenPair F) (hU : Measurable U) (hfin : scalarAction a F U < ⊤) :
    scalarAction a (pairSmoothed δ F) (Function.uncurry (smoothFlux δ U)) ≤
      ENNReal.ofReal (actionConstant 1) * scalarAction a F U :=
  rotation_action (radialPower_weight a) ha hu hd hf hm hp he hU hfin

theorem landau_arc_cs {a M : ℝ} (ha : 0 < a) (hu : a ≤ 4)
    {f : Density} (hf : Admissible f) (hM : mass f + energy f ≤ M) {V : VectorField}
    (hV : Measurable V) (hfin : actionL (-a) f V < ⊤) :
    Integrable (fun z => ‖V z‖ * arcWeight z) ∧
    (∫ z, ‖V z‖ * arcWeight z)^2 ≤
      (actionL (-a) f V).toReal * (arcFactor a * (10*M^2)) := by
  rw [actionL_scalar] at hfin ⊢
  have hc : scalarAction a (binaryDensity f) (fun z => ‖V z‖) ≤
      2 * scalarAction a (binaryDensity f) (fun z => ‖V z‖) := by
    rw [two_mul]
    exact le_add_self
  have h := arc_cs (radialPower_weight a) ha hu hf hM hV.norm (R := LinearIsometryEquiv.refl ℝ Vel)
    (hc.trans_lt hfin)
  have he (z) := abs_of_nonneg (mul_nonneg (norm_nonneg (V z)) (arcWeight_nonneg z))
  simp only [he,one_mul] at h
  exact ⟨h.1,h.2.trans (mul_le_mul_of_nonneg_right (ENNReal.toReal_mono hfin.ne hc)
    (mul_nonneg (sq_nonneg _) (by positivity)))⟩

end Kinetic
end
