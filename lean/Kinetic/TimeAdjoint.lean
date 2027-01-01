module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.RawWeight

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace TurnSystem
variable {X : Type*} [MeasurableSpace X] {ν : Measure X} [SFinite ν]
    {a B s t δ : ℝ} (S : TurnSystem X ν a B)

def flowAgainst (δ : ℝ) (L : Path) (p : ((ℝ × X) × Pair) × Vel) :=
  L p.1.1.1 p.2 * S.rawFlow δ p

def adjoint (δ : ℝ) (L : Path) (x : ℝ × X) : ℝ :=
  ∫ z, ∫ v, S.flowAgainst δ L ((x,z),v)

theorem integrable_against (hb : weightedTestBound δ) (hw : Integrable S.W (testMeasure ν s t))
    {L : Path} (hl : Measurable (Function.uncurry L))
    {C : ℝ} (h : ∀ τ ∈ Ioc s t, ∀ v, |L τ v| ≤ C * velocityLog v) :
    Integrable (S.flowAgainst δ L) ((testMeasure ν s t).prod volume) := by
  have hm : Measurable (fun p : ((ℝ × X) × Pair) × Vel => L p.1.1.1 p.2) :=
    hl.comp (show Measurable (fun p : ((ℝ × X) × Pair) × Vel =>
      (p.1.1.1,p.2)) by fun_prop)
  refine ((S.integrable_raw_weight hb hw).const_mul C).mono'
    (hm.mul (S.measurable_rawFlow δ)).aestronglyMeasurable ?_
  unfold testMeasure
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem measurableSet_Ioc)))] with p hp
  rw [flowAgainst, Real.norm_eq_abs, abs_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h _ hp _) (abs_nonneg _)

theorem integral_against {L : Path}
    (hi : Integrable (S.flowAgainst δ L) ((testMeasure ν s t).prod volume)) :
    Integrable (fun p : ℝ × Vel => L p.1 p.2 * S.Z δ p.1 p.2)
      ((volume.restrict (Ioc s t)).prod volume) ∧
    (∫ τ in Ioc s t, ∫ v, L τ v * S.Z δ τ v) =
      (∫ τ in Ioc s t, ∫ r, S.adjoint δ L (τ,r) ∂ν) / 4 := by
  unfold testMeasure at hi
  obtain ⟨hj,he⟩ := integrate_two_before_velocity hi
  have hx : (fun p : ℝ × Vel => L p.1 p.2 * S.Z δ p.1 p.2) =
      fun p => (∫ r, ∫ z, S.flowAgainst δ L (((p.1,r),z),p.2) ∂volume ∂ν) / 4 := by
    funext p
    simp only [Z,flowAgainst,rawFlow,integral_const_mul,mul_div_assoc]
  have hI : Integrable (fun p : ℝ × Vel => L p.1 p.2 * S.Z δ p.1 p.2)
      ((volume.restrict (Ioc s t)).prod volume) := by
    rw [hx]
    exact hj.div_const _
  refine ⟨hI,?_⟩
  refine Eq.trans (integral_prod _ hI).symm ?_
  rw [hx, integral_div, he, integral_prod _ hi, integral_prod _ hi.integral_prod_left,
    integral_prod _ hi.integral_prod_left.integral_prod_left]
  rfl

end TurnSystem

end Kinetic
end
