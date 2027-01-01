module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacTopo
public import Kinetic.WeightedGaussian
public import Kinetic.MaxwellMoments

@[expose] public section
noncomputable section
open MeasureTheory Filter Set ProbabilityTheory Kinetic.Tail
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac

/-- A Maxwellian with mass one is a state with a positive density. -/
theorem maxwell_state (u : Vel) {θ : ℝ} (hθ : 0 < θ) : Admissible (maxwellian 1 u θ) ∧
    mass (maxwellian 1 u θ) = 1 ∧ ∀ v, 0 < maxwellian 1 u θ v := by
  have h : Admissible (maxwellian 1 u θ) := gaussian_weighted (fun b hb => gauss_int hb) _ _ one_pos hθ
  exact ⟨h,(maxwell_moments u hθ h).1,maxwell_pos u one_pos hθ⟩

theorem densityLaw_prob {f : Density} (hf : Admissible f) (hm : mass f = 1) : IsProbabilityMeasure (densityLaw f) := by
  constructor
  rw [densityLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hf.2.2.1 (ae_of_all _ hf.2.1)]
  change ENNReal.ofReal (mass f) = 1
  rw [hm,ENNReal.ofReal_one]

/-- A fixed Gaussian density with mass one. -/
def still : Density := maxwellian 1 0 1

theorem still_state : Admissible still ∧ mass still = 1 ∧ ∀ v, 0 < still v := maxwell_state 0 one_pos

instance : IsProbabilityMeasure (densityLaw still) := densityLaw_prob still_state.1 still_state.2.1

/-- A density of an absolutely continuous cloud, measurable in both variables. -/
def dens (μ : Cloud) (v : Vel) : ℝ :=
  (Kernel.rnDeriv selfKernel (Kernel.const Cloud (densityLaw still)) μ v).toReal * still v

theorem dens_meas : Measurable (Function.uncurry dens) :=
  (Kernel.measurable_rnDeriv _ _).ennreal_toReal.mul (still_state.1.1.comp measurable_snd)

theorem dens_one (μ : Cloud) : Measurable (dens μ) := dens_meas.comp measurable_prodMk_left

theorem dens_nn (μ : Cloud) (v : Vel) : 0 ≤ dens μ v :=
  mul_nonneg ENNReal.toReal_nonneg (still_state.2.2 v).le

theorem dens_spec {μ : Cloud} (h : (μ : Measure Vel) ≪ volume) : (μ : Measure Vel) = densityLaw (dens μ) := by
  let η := densityLaw still
  haveI : IsProbabilityMeasure η := inferInstanceAs (IsProbabilityMeasure (densityLaw still))
  have hs : Measurable (fun v => ENNReal.ofReal (still v)) := still_state.1.1.ennreal_ofReal
  have hv : (volume : Measure Vel) ≪ η := withDensity_absolutelyContinuous' hs.aemeasurable
    (ae_of_all _ fun v => by simpa using still_state.2.2 v)
  have hk : Kernel.rnDeriv selfKernel (Kernel.const Cloud η) μ =ᵐ[η] (μ : Measure Vel).rnDeriv η :=
    Kernel.rnDeriv_eq_rnDeriv_measure (κ := selfKernel) (η := Kernel.const Cloud η) (a := μ)
  haveI : Measure.HaveLebesgueDecomposition (μ : Measure Vel) η :=
    Measure.haveLebesgueDecomposition_of_sigmaFinite _ _
  have h₁ : (μ : Measure Vel) = η.withDensity ((μ : Measure Vel).rnDeriv η) :=
    (Measure.withDensity_rnDeriv_eq _ _ (h.trans hv)).symm
  have hm : Measurable (Kernel.rnDeriv selfKernel (Kernel.const Cloud η) μ) := Kernel.measurable_rnDeriv_right _ _ _
  rw [← withDensity_congr_ae hk] at h₁
  have hfin : ∀ᵐ v ∂(volume : Measure Vel), Kernel.rnDeriv selfKernel (Kernel.const Cloud η) μ v < ⊤ := by
    refine hv.ae_le ?_
    filter_upwards [hk,(μ : Measure Vel).rnDeriv_lt_top η] with v h₁ h₂
    rwa [h₁]
  have h₂ : η.withDensity (Kernel.rnDeriv selfKernel (Kernel.const Cloud η) μ) =
      volume.withDensity ((fun v => ENNReal.ofReal (still v)) * Kernel.rnDeriv selfKernel (Kernel.const Cloud η) μ) :=
    (withDensity_mul _ hs hm).symm
  refine h₁.trans (h₂.trans (withDensity_congr_ae ?_))
  filter_upwards [hfin] with v hv'
  change ENNReal.ofReal (still v) * _ = ENNReal.ofReal (dens μ v)
  rw [dens,ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hv'.ne,mul_comm]

theorem dens_of {μ : Cloud} {f : Density} (hf : Measurable f) (h0 : ∀ v, 0 ≤ f v)
    (h : (μ : Measure Vel) = densityLaw f) : dens μ =ᵐ[volume] f := by
  have hac : (μ : Measure Vel) ≪ volume := h ▸ withDensity_absolutelyContinuous _ _
  have h₁ := (dens_spec hac).symm.trans h
  have h₂ := (withDensity_eq_iff_of_sigmaFinite (dens_one μ).ennreal_ofReal.aemeasurable
    hf.ennreal_ofReal.aemeasurable).mp h₁
  filter_upwards [h₂] with v hv
  exact (ENNReal.ofReal_eq_ofReal_iff (dens_nn μ v) (h0 v)).mp hv

theorem avg_dens {μ : Cloud} (h : (μ : Measure Vel) ≪ volume) (φ : Density) :
    avg φ μ = ∫ v, φ v * dens μ v := by
  unfold avg
  conv_lhs => rw [dens_spec h]
  rw [densityLaw,integral_withDensity_eq_integral_toReal_smul (dens_one μ).ennreal_ofReal
    (ae_of_all _ fun V => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  simp only [ENNReal.toReal_ofReal (dens_nn μ v),smul_eq_mul]
  ring

theorem dens_lintegral {μ : Cloud} (h : (μ : Measure Vel) ≪ volume) {F : Vel → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ v, F v ∂(μ : Measure Vel)) = ∫⁻ v, F v * ENNReal.ofReal (dens μ v) := by
  conv_lhs => rw [dens_spec h]
  rw [densityLaw,lintegral_withDensity_eq_lintegral_mul _ (dens_one μ).ennreal_ofReal hF]
  exact lintegral_congr fun v => mul_comm _ _

/-- The facts about the density of a cloud with finite energy. -/
theorem dens_state {μ : Cloud} (h : (μ : Measure Vel) ≪ volume) (hw : warmth μ < ⊤) :
    Admissible (dens μ) ∧ mass (dens μ) = 1 ∧ energy (dens μ) = (warmth μ).toReal := by
  have h₁ := dens_lintegral h (F := fun _ => 1) measurable_const
  simp only [one_mul,lintegral_const,measure_univ] at h₁
  have h₂ := dens_lintegral h (F := fun v => ENNReal.ofReal (‖v‖^2)) (by fun_prop)
  have h₃ (v) : ENNReal.ofReal (‖v‖^2) * ENNReal.ofReal (dens μ v) = ENNReal.ofReal (‖v‖^2 * dens μ v) :=
    (ENNReal.ofReal_mul (by positivity)).symm
  simp_rw [h₃] at h₂
  have hm₁ : Measurable (dens μ) := dens_one μ
  have hm₂ : Measurable (fun v => ‖v‖^2 * dens μ v) := (by fun_prop : Measurable fun v : Vel => ‖v‖^2).mul hm₁
  have n₂ (v) : 0 ≤ ‖v‖^2 * dens μ v := mul_nonneg (by positivity) (dens_nn μ v)
  have i₁ : Integrable (dens μ) := ⟨hm₁.aestronglyMeasurable,by
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (dens_nn μ)),← h₁]; exact ENNReal.one_lt_top⟩
  have i₂ : Integrable (fun v => ‖v‖^2 * dens μ v) := ⟨hm₂.aestronglyMeasurable,by
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ n₂),← h₂]; exact hw⟩
  refine ⟨⟨hm₁,dens_nn μ,i₁,i₂⟩,?_,?_⟩
  · rw [mass,integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (dens_nn μ)) hm₁.aestronglyMeasurable,← h₁]
    rfl
  · rw [energy,integral_eq_lintegral_of_nonneg_ae (ae_of_all _ n₂) hm₂.aestronglyMeasurable,← h₂]
    rfl

end Kinetic.Kac
end
