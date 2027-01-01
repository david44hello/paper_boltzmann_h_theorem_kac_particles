module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.GaussianDual

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic


theorem logarithmic_test {g : Density} (hg : ∀ v, 0 < g v) (z : Pair) :
    Real.log (binaryDensity g z) = pairProfile (fun v => Real.log (g v)) z :=
  Real.log_mul (hg _).ne' (hg _).ne'

theorem positive_test_duality {δ η a B C ψ : ℝ} {w : Vel → ℝ} (hw : PowerWeight a B w)
    (ha : 0 < a) (hu : a ≤ 4) (hd : 0 < δ) (hd' : δ ≤ 1)
    (he : 0 < η) (hψ : 0 ≤ ψ) {f : Density} (hf : Admissible f)
    {R : Vel ≃ₗᵢ[ℝ] Vel} (hR : ∀ k, ‖k - R k‖ ≤ ψ * ‖k‖)
    {U : Pair → ℝ} (hU : Measurable U) (hA : rotA R w (binaryDensity f) U < ⊤)
    (hC : 0 ≤ C) (hb : ∀ v, |Real.log (perturbedDensity f heavyTail δ η v)| ≤ C * velocityLog v)
    (hj : Integrable (testAgainst δ (fun v => Real.log (perturbedDensity f heavyTail δ η v)) R U)) :
    (∫ z, testAgainst δ (fun v => Real.log (perturbedDensity f heavyTail δ η v)) R U z) =
      etaWork δ η R f heavyTail U := by
  have hm := heavyTail_admissible
  have hp := smooth_floor_pos hd
  obtain ⟨hg,hq,hle⟩ := perturbed_pair_props hf hm hd hd' he hp
  rw [binary_smoothing hd] at hle
  have hD : rotD R w (perturbedPair δ η f heavyTail) < ⊤ := by
    have h := binary_motion_bound hw ha hu hd hd' hψ (perturb_admissible hf hm he.le)
      le_rfl hR
    rw [smooth_perturb hf hm _ hd] at h
    exact h.trans_lt ENNReal.ofReal_lt_top
  have ht : ∀ v, 0 < perturbedDensity f heavyTail δ η v :=
    fun v => add_pos_of_nonneg_of_pos ((smooth_admissible hf hd hd').2.1 v) (mul_pos he (hp _))
  have hL : Measurable (fun v => Real.log (perturbedDensity f heavyTail δ η v)) :=
    ((smooth_measurable hf.1 δ).add ((smooth_measurable hm.1 δ).const_mul η)).log
  exact exchange_finite_action hw ha hu hd (binary_integrable hf.2.2.1)
    (binary_measurable hf.1) (binary_nonneg hf.2.1) (binary_even f)
    hg hq hle hD hU hA hC hL hb (logarithmic_test ht)
    (arc_cs hw ha hu hf le_rfl hU hA).1 hj

namespace TurnSystem
variable {X : Type*} [MeasurableSpace X] {ν : Measure X} [SFinite ν]
    {a B T δ : ℝ} (S : TurnSystem X ν a B)
    {f : Path} {U : Flux} {b : ℝ → ℝ}

theorem dual_of_curve (ha : 0 < a) (hu : a ≤ 4) (hb : Angular b)
    (h : CurveB (power (-a) b) f U T) (hw : S.compares f U b T)
    (hd : 0 < δ) (hd' : δ ≤ 1) : S.dual f T δ := by
  intro η he _
  obtain ⟨C,hC,hl⟩ := uniform_log_bound h.1 hd hd' he
  have hi := S.integrable_weight ha hu hb h hw (s := 0) (t := T) le_rfl le_rfl
  have hj := S.integrable_against (gaussian_weighted_test hd hd') hi
    (logProfile_meas h.1.2.1 δ η) (C := C) (fun τ hτ => hl τ ⟨hτ.1.le,hτ.2⟩)
  unfold testMeasure at hj
  have hk := hj.integral_prod_left.prod_right_ae
  have hfin := mixed_root_cases (μ := volume.restrict (Ioc 0 T)) (ν := ν)
    (S.measurable_costs h.1.2.1).1 S.measurable_Q (S.active_of_curve hb h hw le_rfl le_rfl)
    (S.motion_budget hb h hw le_rfl le_rfl)
  filter_upwards [hk,hfin,Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem measurableSet_Ioc)] with x hx hf ht
  have hτ : x.1 ∈ Icc 0 T := ⟨ht.1.le,ht.2⟩
  exact positive_test_duality (S.weight x.2) ha hu hd hd' he (S.nonneg x.2)
    (h.1.2.2.1 _ hτ) (S.move x.2) (family_slice S.measU x) hf.1 hC (hl _ hτ) hx

/-- Lemma 3.4 in rotation coordinates. -/
theorem fixed_of_curve (ha : 0 < a) (hu : a ≤ 4) (hb : Angular b)
    (h : CurveB (power (-a) b) f U T) (hw : S.compares f U b T)
    (ht : S.continuity f T) (hd : 0 < δ) (hd' : δ ≤ 1) : S.fixedIdentity f T δ :=
  S.fixed_of_dual ha hu hb h hw ht hd hd' (gaussian_weighted_test hd hd')
    (S.dual_of_curve ha hu hb h hw hd hd')

theorem fixed_with_absolute_convergence (ha : 0 < a) (hu : a ≤ 4) (hb : Angular b)
    (h : CurveB (power (-a) b) f U T) (hw : S.compares f U b T)
    (ht : S.continuity f T) (hd : 0 < δ) (hd' : δ ≤ 1) :
    S.fixedIdentity f T δ ∧
      ∀ᵐ x ∂(volume.restrict (Ioc 0 T)).prod ν,
        Integrable (rotationPairing (S.R x.2) (binaryDensity (smooth δ (f x.1)))
          (Function.uncurry (smoothFlux δ (S.U x)))) := by
  refine ⟨S.fixed_of_curve ha hu hb h hw ht hd hd', ?_⟩
  have hfin := mixed_root_cases (μ := volume.restrict (Ioc 0 T)) (ν := ν)
    (S.measurable_costs h.1.2.1).1 S.measurable_Q (S.active_of_curve hb h hw le_rfl le_rfl)
    (S.motion_budget hb h hw le_rfl le_rfl)
  filter_upwards [hfin, Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem measurableSet_Ioc)] with x hf hx
  exact (binary_work_motion (S.weight x.2) ha hu hd hd' (S.nonneg x.2)
    (h.1.2.2.1 x.1 ⟨hx.1.le,hx.2⟩) (family_slice S.measU x) (S.move x.2) hf.1).1

theorem chain_of_lift (ha : 0 < a) (hu : a ≤ 4) (hb : Angular b)
    (h : CurveB (power (-a) b) f U T) (hc : CrossFinite (power (-a) b) f U T)
    (h0 : ∃ t ∈ Icc 0 T, EntropyFinite (f t)) (hw : S.compares f U b T)
    (hL : S.workIdentity f U T) (ht : S.continuity f T) : ChainIdentity f U T :=
  S.chain_of_dual ha hu hb h hc h0 hw hL ht (fun _ => S.dual_of_curve ha hu hb h hw)

end TurnSystem

end Kinetic
end
