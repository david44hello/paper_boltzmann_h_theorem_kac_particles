module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacWeakTime

@[expose] public section
noncomputable section
open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac
open Weak

variable {n : ℕ → ℕ} {P : ∀ k, ℝ → Law (n k + 2)} {Q : ℝ → ProbabilityMeasure Cloud}

/-- The averages of bounded continuous functions in the limit are measurable in the time. -/
theorem limit_average (hm : ∀ k, Measurable (Function.uncurry (P k)))
    (hs : ∀ k t, 0 ≤ t → SymmetricProb (P k t))
    (hQ : ∀ t, 0 ≤ t → Tendsto (fun k => cloudLaw (P k t)) atTop (𝓝 (Q t)))
    {χ : Cloud → ℝ} (hχ : Continuous χ) (hb : ∃ c, ∀ μ, |χ μ| ≤ c) :
    Measurable (fun t => ∫ μ, χ μ ∂(Q (max t 0) : Measure Cloud)) := by
  obtain ⟨c,hc⟩ := hb
  let f (k : ℕ) (t : ℝ) : ℝ := ∫ V, P k (max t 0) V * χ (cloud V)
  have hf (k) : Measurable (f k) := by
    have h : Measurable (fun x : ℝ × State (n k + 2) => P k (max x.1 0) x.2 * χ (cloud x.2)) :=
      ((hm k).comp ((measurable_fst.max measurable_const).prodMk measurable_snd)).mul
        ((hχ.measurable.comp cloud_meas).comp measurable_snd)
    exact h.stronglyMeasurable.integral_prod_right'.measurable
  refine measurable_of_tendsto_metrizable hf (tendsto_pi_nhds.mpr fun t => ?_)
  have h0 : 0 ≤ max t 0 := le_max_right _ _
  have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (hQ _ h0)
    (BoundedContinuousFunction.ofNormedAddCommGroup χ hχ c hc)
  refine h.congr fun k => ?_
  exact cloudLaw_integral (hs k _ h0) hχ.measurable

/-- The limit laws form a measurable family. -/
theorem law_meas (hm : ∀ k, Measurable (Function.uncurry (P k)))
    (hs : ∀ k t, 0 ≤ t → SymmetricProb (P k t))
    (hQ : ∀ t, 0 ≤ t → Tendsto (fun k => cloudLaw (P k t)) atTop (𝓝 (Q t))) :
    Measurable (fun t => (Q (max t 0) : Measure Cloud)) := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure (S := {F : Set Cloud | IsClosed F})
    ((BorelSpace.measurable_eq (α := Cloud)).trans borel_eq_generateFrom_isClosed)
    (fun _ h₁ _ h₂ _ => IsClosed.inter h₁ h₂) fun F hF => ?_
  have hF' : IsClosed F := hF
  refine measurable_of_tendsto_metrizable (fun j => ?_) (tendsto_pi_nhds.mpr fun t =>
    HasOuterApproxClosed.tendsto_lintegral_apprSeq hF' (Q (max t 0) : Measure Cloud))
  have h := (limit_average hm hs hQ (χ := fun μ => (hF'.apprSeq j μ : ℝ))
    (NNReal.continuous_coe.comp (hF'.apprSeq j).continuous) ⟨1,fun μ => by
      rw [abs_of_nonneg (NNReal.coe_nonneg _)]
      exact_mod_cast HasOuterApproxClosed.apprSeq_apply_le_one hF' j μ⟩).ennreal_ofReal
  convert h using 1
  funext t
  rw [← BoundedContinuousFunction.toReal_lintegral_coe_eq_integral,ENNReal.ofReal_toReal]
  exact (BoundedContinuousFunction.lintegral_lt_top_of_nnreal _ _).ne

/-- The limit laws as a kernel. Before the time zero it is the law at zero. -/
def lawKernel (Q : ℝ → ProbabilityMeasure Cloud) (h : Measurable (fun t => (Q (max t 0) : Measure Cloud))) :
    ProbabilityTheory.Kernel ℝ Cloud := ⟨fun t => (Q (max t 0) : Measure Cloud),h⟩

instance (h : Measurable (fun t => (Q (max t 0) : Measure Cloud))) : IsMarkovKernel (lawKernel Q h) :=
  ⟨fun t => (Q (max t 0)).2⟩

theorem lawKernel_at (h : Measurable (fun t => (Q (max t 0) : Measure Cloud))) {t : ℝ} (ht : 0 ≤ t) :
    lawKernel Q h t = (Q t : Measure Cloud) := by
  change ((Q (max t 0) : ProbabilityMeasure Cloud) : Measure Cloud) = _
  rw [max_eq_left ht]

end Kinetic.Kac
end
