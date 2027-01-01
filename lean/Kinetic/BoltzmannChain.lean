module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.CurveLift
public import Kinetic.Boltzmann

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic


/-- Lift the original collision current, combining reverse outgoing directions if necessary.
The same lift works for every Gaussian width. -/
theorem lift_curve {a T : ℝ} {b : ℝ → ℝ} {f : Path} {U : Flux}
    (ha : 0 < a) (hu : a ≤ 4) (hb : Angular b) (h : CurveB (power (-a) b) f U T) :
    ∃ (c : ℝ → ℝ) (A : AngleFactor c) (μ : Measure ℝ) (hm : AngularMixture A.base μ)
        (V : Flux) (hv : Measurable (Function.uncurry V)),
      let P := A.system hm a hv
      P.compares f U b T ∧ P.workIdentity f U T ∧ P.continuity f T := by
  obtain ⟨c,V,hc,hc',hv,hp⟩ := prepare_curve hb h
  obtain ⟨A⟩ := angle_factor hc.1 hc'
  obtain ⟨μ,hm⟩ := A.good.mixture
  letI := hm.finite
  let P := A.system hm a hv
  have hw := A.compares hm hv h.1 hp
  have hx : ∀ᵐ τ ∂volume.restrict (Ioc 0 T), P.preservesAt U τ := by
    filter_upwards [hp,action_finite_ae hb h] with τ hτ hi
    exact A.transfer hm hv hc h.1.2.1 hτ hi
  exact ⟨c,A,μ,hm,V,hv,hw,P.work_of_transfer h.1 rfl hx,
    P.continuity_of_transfer ha hu hb h hw rfl hx⟩

/-- Lemma 3.4. Both the identity and the absolute convergence hold for this lift. -/
theorem fixed_entropy_curve {a T : ℝ} {b : ℝ → ℝ} {f : Path} {U : Flux}
    (ha : 0 < a) (hu : a ≤ 4) (hb : Angular b) (h : CurveB (power (-a) b) f U T) :
    ∃ (c : ℝ → ℝ) (A : AngleFactor c) (μ : Measure ℝ) (hm : AngularMixture A.base μ)
        (V : Flux) (hv : Measurable (Function.uncurry V)),
      let P := A.system hm a hv
      P.compares f U b T ∧ P.continuity f T ∧ ∀ δ, 0 < δ → δ ≤ 1 →
        P.fixedIdentity f T δ ∧
          ∀ᵐ x ∂(volume.restrict (Ioc 0 T)).prod (spinLaw μ),
            Integrable (rotationPairing (P.R x.2) (binaryDensity (smooth δ (f x.1)))
              (Function.uncurry (smoothFlux δ (P.U x)))) := by
  obtain ⟨c,A,μ,hm,V,hv,hw,_,ht⟩ := lift_curve ha hu hb h
  letI := hm.finite
  exact ⟨c,A,μ,hm,V,hv,hw,ht,fun _ hd hd' =>
    (A.system hm a hv).fixed_with_absolute_convergence ha hu hb h hw ht hd hd'⟩

theorem power_chain {a T : ℝ} {b : ℝ → ℝ}
    (ha : 0 < a) (hu : a ≤ 4) (hb : Angular b) : ChainRuleB (power (-a) b) T := by
  intro f U h hc h0
  obtain ⟨c,A,μ,hm,V,hv,hw,hL,ht⟩ := lift_curve ha hu hb h
  letI := hm.finite
  exact (A.system hm a hv).chain_of_lift ha hu hb h hc h0 hw hL ht

/-- Theorem 3.2. -/
theorem boltzmann_chain_rule : thmChain := by
  intro γ hlo hhi b hb T _
  simpa only [neg_neg] using power_chain (T := T) (neg_pos.mpr hhi) (by linarith) hb

/-- Theorem 3.5. -/
theorem boltzmann_sharp : thmSlope := thmSlope_of_thmChain boltzmann_chain_rule

/-- The Boltzmann assertion of Theorem 1.2. -/
theorem boltzmann_balance {γ T : ℝ} (hlo : -4 ≤ γ) (hhi : γ < 0)
    {b : ℝ → ℝ} (hb : Angular b) {f : Path} (h : HSolB (power γ b) f T) :
    Balance f (productionB (power γ b) ∘ f) T :=
  boltzmann_of_chain hb (boltzmann_chain_rule γ hlo hhi b hb T h.1.1) h

end Kinetic
end
