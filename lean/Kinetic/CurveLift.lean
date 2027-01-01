module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.LiftCriterion
public import Kinetic.FoldCosts
public import Kinetic.RateTransport

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic


namespace AngleFactor
variable {b c : ℝ → ℝ} (A : AngleFactor c) {μ : Measure ℝ} [SFinite μ]
  (hm : AngularMixture A.base μ) {a T τ : ℝ} {V U : Flux} (hv : Measurable (Function.uncurry V))
  {f : Path}

include hv in
theorem current_vanishes (hc : Angular c) (hf : Measurable (Function.uncurry f))
    (hfin : (∫⁻ z, cost (power (-a) c) f V τ z ∂collisionLaw) < ⊤) :
    ∀ᵐ z ∂collisionLaw, A.density z = 0 → V τ z = 0 := by
  have hq := slice_measurable (measurable_cost (γ := -a) hc hf hv) τ
  filter_upwards [ae_lt_top hq hfin.ne, impact_regular] with z hz hθ
  intro h₀
  have hr := A.product a hθ.1
  rw [h₀,zero_mul] at hr
  by_contra hn
  simp only [cost,mobility,← hr,zero_mul,quadratic,ite_eq_right hn,ite_true,lt_self_iff_false] at hz

theorem transfer (hc : Angular c) (hf : Measurable (Function.uncurry f))
    (hp : preparedAt a b c f U V τ)
    (hfin : (∫⁻ z, cost (power (-a) b) f U τ z ∂collisionLaw) < ⊤) :
    (A.system hm a hv).preservesAt U τ := by
  intro J hJ he hi
  obtain ⟨hj,heq⟩ := hp.2.2 J he hi
  have h₀ := A.current_vanishes hv hc hf (hp.1.trans_lt hfin)
  have hg : Measurable (fun z => V τ z * J z) := (slice_measurable hv τ).mul hJ
  have hvan : ∀ᵐ z ∂collisionLaw, A.density z = 0 → V τ z * J z = 0 :=
    h₀.mono (fun z hz h => by rw [hz h,zero_mul])
  obtain ⟨hint,hh⟩ := weighted_measure_exchange (μ := (spinLaw μ).prod volume)
    spinCollision_meas A.density_meas A.density_nonneg (fun _ h => hm.integrate h) hg hj hvan
  have ht : (fun p : Spin × Pair => (A.system hm a hv).U (τ,p.1) p.2 * J (spinCollision p)) =
      (fun p => V τ (spinCollision p) * J (spinCollision p) / A.density (spinCollision p)) := by
    funext p
    exact div_mul_eq_mul_div _ _ _
  rw [ht]
  exact ⟨hint,hh.trans heq⟩

theorem compares (hf : EnergyBound f T)
    (hp : ∀ᵐ τ ∂volume.restrict (Ioc 0 T), preparedAt a b c f U V τ) :
    (A.system hm a hv).compares f U b T := by
  filter_upwards [hp,ae_restrict_mem measurableSet_Ioc] with τ hpτ ht
  have h := (hf.2.2.1 τ ⟨ht.1.le,ht.2⟩).1
  exact ⟨(A.action_le hm a hv h).trans hpτ.1, (A.heat_eq hm a hv h).trans_le hpτ.2.1⟩

end AngleFactor

end Kinetic
end
