module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Consequences

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Radial

open Metric
open scoped MeasureTheory

variable {T : ℝ} {f : Path} {B : Matter.Kernel}

theorem integral_cont (h : Matter.HomSolution B (Icc 0 T) f) (S : Set Vel) :
    ContinuousOn (fun t => ∫ w in S, f t w) (Icc 0 T) := by
  intro t ht
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ (h.continuous t ht)
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hi := h.integrable s hs
  have hj := h.integrable t ht
  rw [dist_eq_norm, ← integral_sub hi.integrableOn hj.integrableOn]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [Real.norm_eq_abs]
  exact setIntegral_le_integral (hi.sub hj).abs (ae_of_all _ fun _ => abs_nonneg _)

private theorem measurable_average {g : Density} (hg : Integrable g) (r : ℝ) :
    Measurable (fun v => ⨍ w in closedBall v r, g w) := by
  let G := hg.aestronglyMeasurable.mk g
  have hm : Measurable G := hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have h : Measurable (fun p : Vel × Vel => (closedBall p.1 r).indicator G p.2) := by
    exact (hm.comp measurable_snd).indicator
      (show MeasurableSet {p : Vel × Vel | dist p.2 p.1 ≤ r} from
        measurableSet_le (measurable_snd.dist measurable_fst) measurable_const)
  have he (v : Vel) : (⨍ w in closedBall v r, g w) =
      (volume.real (closedBall (0:Vel) r))⁻¹ *
        ∫ w, (closedBall v r).indicator G w := by
    rw [setAverage_eq, Measure.addHaar_real_closedBall_center, smul_eq_mul,
      integral_indicator measurableSet_closedBall]
    exact congrArg (_ * ·) (setIntegral_congr_ae measurableSet_closedBall
      (hg.aestronglyMeasurable.ae_eq_mk.mono fun _ e _ => e))
  simp_rw [he]
  exact measurable_const.mul (h.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

/-- Spatial averages provide a single measurable representative valid on each time slice. -/
theorem representative (ht : 0 < T) (h : Matter.HomSolution B (Icc 0 T) f) :
    ∃ g : Path, Measurable (Function.uncurry g) ∧ (∀ t v, 0 ≤ g t v) ∧
      ∀ t ∈ Icc 0 T, f t =ᵐ[volume] g t := by
  let c := fun t : ℝ => max 0 (min t T)
  have hc (t : ℝ) : c t ∈ Icc 0 T := ⟨le_max_left .., max_le ht.le (min_le_right ..)⟩
  let r := fun n : ℕ => 1/((n:ℝ)+1)
  let a (n : ℕ) (t : ℝ) (v : Vel) := ⨍ w in closedBall v (r n), f (c t) w
  have ha (n : ℕ) : Measurable (Function.uncurry (a n)) := by
    apply measurable_uncurry_of_continuous_of_measurable
    · intro v
      simp only [a, setAverage_eq, smul_eq_mul]
      exact continuous_const.mul ((integral_cont h _).comp_continuous
        (show Continuous c by unfold c; fun_prop) hc)
    · exact fun t => measurable_average (h.integrable _ (hc t)) _
  refine ⟨fun t v => (liminf (fun n => ENNReal.ofReal (a n t v)) atTop).toReal,
    (Measurable.liminf (fun n => (ha n).ennreal_ofReal)).ennreal_toReal,
    fun _ _ => ENNReal.toReal_nonneg, ?_⟩
  intro t ht'
  have hct : c t = t := max_eq_right (by rw [min_eq_left ht'.2]; exact ht'.1) |>.trans
    (min_eq_left ht'.2)
  have hr : Tendsto r atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => show 0 < 1/((n:ℝ)+1) by positivity⟩
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average volume
    (h.integrable t ht').locallyIntegrable 1, h.nonneg t ht'] with v hv hp
  have he : Tendsto (fun n => a n t v) atTop (𝓝 (f t v)) := by
    simp only [a,hct]
    exact hv (fun _ => v) r hr (Eventually.of_forall fun n =>
      mem_closedBall_self (by unfold r; positivity))
  have hlim : Tendsto (fun n => ENNReal.ofReal (a n t v)) atTop (𝓝 (ENNReal.ofReal (f t v))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp he
  rw [hlim.liminf_eq, ENNReal.toReal_ofReal hp]

end Radial

end Kinetic
end
