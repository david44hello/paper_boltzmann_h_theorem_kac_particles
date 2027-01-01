module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.TimeAdjoint

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

def logProfile (f : Path) (δ η : ℝ) : Path :=
  fun τ v => Real.log (perturbedDensity (f τ) heavyTail δ η v)

theorem logProfile_meas {f : Path} (hf : Measurable (Function.uncurry f)) (δ η : ℝ) :
    Measurable (Function.uncurry (logProfile f δ η)) := by
  have hm := (smooth_measurable heavyTail_admissible.1 δ).comp
    (show Measurable (fun z : ℝ × Vel => z.2) from measurable_snd)
  simp only [Function.comp_def] at hm
  exact ((smooth_joint hf δ).add (hm.const_mul η)).log

namespace TurnSystem
variable {X : Type*} [MeasurableSpace X] {ν : Measure X} [SFinite ν]
    {a B s t δ T η : ℝ} (S : TurnSystem X ν a B)
    {f : Path} {U : Flux} {b : ℝ → ℝ}

theorem Z_integrable (hb : weightedTestBound δ) (hw : Integrable S.W (testMeasure ν s t)) :
    Integrable (Function.uncurry (S.Z δ)) ((volume.restrict (Ioc s t)).prod volume) := by
  have h := S.integrable_against hb hw (L := fun _ _ => 1) (C := 1) measurable_const
    (fun _ _ v => by simpa using velocityLog_one v)
  have hi := (S.integral_against h).1
  simp only [one_mul] at hi
  exact hi

theorem weak_entropy_identity (ha : 0 < a) (hu : a ≤ 4) (hb : Angular b)
    (h : CurveB (power (-a) b) f U T) (hw : S.compares f U b T)
    (hc : S.continuity f T) (hd : 0 < δ) (hd' : δ ≤ 1) (hg : weightedTestBound δ)
    (he : 0 < η) (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T) :
    regEntropy (f t) heavyTail δ η - regEntropy (f s) heavyTail δ η =
      (∫ τ in Ioc s t, ∫ r, S.adjoint δ (logProfile f δ η) (τ,r) ∂ν) / 4 := by
  have hi := S.integrable_weight ha hu hb h hw hs ht
  obtain ⟨C,_,hC⟩ := uniform_log_bound h.1 hd hd' he
  have hj := S.integrable_against hg hi (logProfile_meas h.1.2.1 δ η) (C := C)
    (fun τ hτ => hC _ ⟨hs.trans hτ.1.le,hτ.2.trans ht⟩)
  obtain ⟨hl,eq⟩ := S.integral_against hj
  exact (smooth_entropy_derivative h.1 heavyTail_admissible hd hd' he (smooth_floor_pos hd)
    hs hst ht (S.Z_integrable hg hi) hl
    (ae_of_all _ (S.primitive ha hu hb h hw hc hs ht hd))).trans eq

/-- Equality of the two velocity pairings for the positive logarithmic test. -/
def dual (f : Path) (T δ : ℝ) : Prop :=
  ∀ η, 0 < η → η ≤ 1 → ∀ᵐ x ∂(volume.restrict (Ioc 0 T)).prod ν,
    S.adjoint δ (logProfile f δ η) x = S.P f heavyTail δ η x

theorem fixed_of_dual (ha : 0 < a) (hu : a ≤ 4) (hb : Angular b)
    (h : CurveB (power (-a) b) f U T) (hw : S.compares f U b T)
    (hc : S.continuity f T) (hd : 0 < δ) (hd' : δ ≤ 1) (hg : weightedTestBound δ)
    (heq : S.dual f T δ) : S.fixedIdentity f T δ := by
  refine S.fixed_of_positive ha hu hb h hw hd hd' heavyTail_admissible
    (smooth_floor_pos hd) (fun _ _ => S.mass_fixed ha hu hb h hw hc) ?_
  intro η he he' s t hs hst ht
  rw [S.weak_entropy_identity ha hu hb h hw hc hd hd' hg he hs hst ht]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc hs ht)
    (Measure.ae_ae_of_ae_prod (heq η he he'))] with τ hτ
  exact integral_congr_ae hτ

end TurnSystem

end Kinetic
end
