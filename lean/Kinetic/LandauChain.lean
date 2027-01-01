module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Statement
public import Kinetic.GradientUnique
public import Kinetic.Axis
public import Kinetic.LandauRate
public import Kinetic.LandauWork
public import Kinetic.RootBound

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem production_eq_of_gradient {f : Density} {G : VectorField} {γ : ℝ}
    (hg : AngularGradient f G) : productionL γ f = productionWith γ f G := by
  classical
  have he : ∃ H, AngularGradient f H := ⟨G, hg⟩
  unfold productionL
  rw [dif_pos he]
  unfold productionWith
  congr 1
  apply lintegral_congr_ae
  filter_upwards [offAxis_full, angularGradient_unique (Classical.choose_spec he) hg] with z hz eq
  rw [eq hz]

theorem landau_work_at {f : Density} {G : VectorField}
    (γ : ℝ) (hf : ∀ v, 0 ≤ f v) (hg : AngularGradient f G) :
    let V : VectorField := fun z => (-(‖z.2‖ ^ γ)) • G z
    (2 * ∫⁻ z : Pair, ENNReal.ofReal (inner ℝ (V z) (G z) / pairValue f z.1 z.2)) = 0 ∧
    (2 * ∫⁻ z : Pair, ENNReal.ofReal (inner ℝ (-V z) (G z) / pairValue f z.1 z.2)) =
      productionL γ f := by
  dsimp only
  rw [production_eq_of_gradient hg]
  constructor
  · have hzero : (∫⁻ z : Pair, ENNReal.ofReal (inner ℝ ((-(‖z.2‖ ^ γ)) • G z)
        (G z) / pairValue f z.1 z.2)) = 0 := by
      rw [← lintegral_zero (μ := (volume : Measure Pair))]
      apply lintegral_congr_ae
      filter_upwards [hg.2.1] with z hz
      exact (natural_landau_work γ z f (G z) (mul_nonneg (hf _) (hf _)) hz).2
    rw [hzero, mul_zero]
  · unfold productionWith
    congr 1
    apply lintegral_congr_ae
    filter_upwards [hg.2.1] with z hz
    rw [inner_neg_left, neg_div]
    exact (natural_landau_work γ z f (G z) (mul_nonneg (hf _) (hf _)) hz).1

theorem landau_balance_of_identity {γ T : ℝ} {f : Path} {G : CurrentL}
    (hf : EnergyBound f T)
    (hg : ∀ᵐ t ∂volume.restrict (Ioc 0 T), AngularGradient (f t) (G t))
    (chain : ChainIdentityL f (naturalL γ G) G T) :
    Balance f (productionL γ ∘ f) T := by
  refine ⟨chain.1, ?_⟩
  intro s t hs hst ht
  rcases hst.eq_or_lt with he | he
  · subst t
    simp [total]
  have hsub : Ioc s t ⊆ Ioc 0 T := Ioc_subset_Ioc hs ht
  have hgood := ae_restrict_of_ae_restrict_of_subset hsub hg
  have hpos : workL f (naturalL γ G) G s t = 0 := by
    unfold workL total
    rw [← lintegral_zero (μ := (volume.restrict (Ioc s t) : Measure ℝ))]
    apply lintegral_congr_ae
    filter_upwards [hgood, ae_restrict_mem measurableSet_Ioc] with τ hτ h
    exact (landau_work_at γ (hf.2.2.1 τ (Ioc_subset_Icc_self (hsub h))).2.1 hτ).1
  have hneg : workL f (-naturalL γ G) G s t = total (productionL γ ∘ f) s t := by
    apply lintegral_congr_ae
    filter_upwards [hgood, ae_restrict_mem measurableSet_Ioc] with τ hτ h
    exact (landau_work_at γ (hf.2.2.1 τ (Ioc_subset_Icc_self (hsub h))).2.1 hτ).2
  obtain ⟨_, hfin, eq⟩ := chain.2 s t hs he ht
  rw [hneg] at hfin eq
  rw [hpos, ENNReal.toReal_zero] at eq
  exact ⟨hfin, by linarith⟩
end Kinetic
end
