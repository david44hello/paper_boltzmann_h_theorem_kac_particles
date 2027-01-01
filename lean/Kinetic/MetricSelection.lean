module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.MetricNarrow
public import Kinetic.MetricPrimitive

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Transport

open Metric
open scoped MeasureTheory

variable {γ E T : ℝ} {b : ℝ → ℝ} {f : Path}

theorem ball_cont (hl : -4 ≤ γ) (hu : γ < 0) (hb : Angular b) (ht : 0 < T)
    (hf : ∀ t ∈ Icc 0 T, InBall E (f t)) (ha : MetricAC (power γ b) E T f)
    {c : ℝ → ℝ} (hc : Continuous c) (hs : ∀ t, c t ∈ Icc 0 T) (v : Vel) (r : ℝ) :
    Continuous (fun t => ∫ w in closedBall v r, f (c t) w) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have hd := dist_cont hf ha ht (hs t) hs (hc.tendsto t)
  have hn := law_tendsto hl hu hb (hf _ (hs t)) (fun i => hf _ (hs i)) hd
  have h0 : densityLaw (f (c t)) (frontier (closedBall v r)) = 0 :=
    withDensity_absolutelyContinuous _ _ (measure_mono_null
      frontier_closedBall_subset_sphere (Measure.addHaar_sphere volume v r))
  have hh := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hn
    (E := closedBall v r) h0
  have hfin : densityLaw (f (c t)) (closedBall v r) ≠ ⊤ := by
    rw [law_mass (hf _ (hs t)).1 measurableSet_closedBall]
    exact ENNReal.ofReal_ne_top
  have he (s : ℝ) : ((law (hf _ (hs s)) : Measure Vel) (closedBall v r)).toReal =
      ∫ w in closedBall v r, f (c s) w := by
    change (densityLaw _ _).toReal = _
    rw [law_mass (hf _ (hs s)).1 measurableSet_closedBall,
      ENNReal.toReal_ofReal (integral_nonneg (hf _ (hs s)).1.2.1)]
  have hh' := (ENNReal.tendsto_toReal (show (law (hf _ (hs t)) : Measure Vel)
    (closedBall v r) ≠ ⊤ from hfin)).comp hh
  rw [ContinuousAt]
  simpa only [Function.comp_def,he] using hh'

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


theorem representative (hl : -4 ≤ γ) (hu : γ < 0) (hb : Angular b) (ht : 0 < T)
    (hf : ∀ t ∈ Icc 0 T, InBall E (f t)) (ha : MetricAC (power γ b) E T f) :
    ∃ g : Path, Measurable (Function.uncurry g) ∧ (∀ t v, 0 ≤ g t v) ∧ Agrees T f g := by
  have integrable (t) (h : t ∈ Icc 0 T) := (hf t h).1.2.2.1
  let c := fun t : ℝ => max 0 (min t T)
  have hc (t : ℝ) : c t ∈ Icc 0 T := ⟨le_max_left .., max_le ht.le (min_le_right ..)⟩
  let r := fun n : ℕ => 1/((n:ℝ)+1)
  let a (n : ℕ) (t : ℝ) (v : Vel) := ⨍ w in closedBall v (r n), f (c t) w
  have hmeas (n : ℕ) : Measurable (Function.uncurry (a n)) := by
    apply measurable_uncurry_of_continuous_of_measurable
    · intro v
      simp only [a, setAverage_eq, smul_eq_mul]
      exact continuous_const.mul (ball_cont hl hu hb ht hf ha (by unfold c; fun_prop) hc v (r n))
    · exact fun t => measurable_average (integrable _ (hc t)) _
  refine ⟨fun t v => (liminf (fun n => ENNReal.ofReal (a n t v)) atTop).toReal,
    (Measurable.liminf (fun n => (hmeas n).ennreal_ofReal)).ennreal_toReal,
    fun _ _ => ENNReal.toReal_nonneg, ?_⟩
  intro t ht'
  have hct : c t = t := max_eq_right (by rw [min_eq_left ht'.2]; exact ht'.1) |>.trans
    (min_eq_left ht'.2)
  have hr : Tendsto r atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => show 0 < 1/((n:ℝ)+1) by positivity⟩
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average volume
    (integrable t ht').locallyIntegrable 1, ae_of_all _ (hf t ht').1.2.1] with v hv hp
  have he : Tendsto (fun n => a n t v) atTop (𝓝 (f t v)) := by
    simp only [a,hct]
    exact hv (fun _ => v) r hr (Eventually.of_forall fun n =>
      mem_closedBall_self (by unfold r; positivity))
  have hlim : Tendsto (fun n => ENNReal.ofReal (a n t v)) atTop (𝓝 (ENNReal.ofReal (f t v))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp he
  rw [hlim.liminf_eq, ENNReal.toReal_ofReal hp]


theorem select_path (hl : -4 ≤ γ) (hu : γ < 0) (hb : Angular b) (ht : 0 < T)
    (hf : ∀ t ∈ Icc 0 T, InBall E (f t)) (ha : MetricAC (power γ b) E T f) :
    ∃ g : Path, EnergyBound g T ∧ Agrees T f g ∧ ∀ t ∈ Icc 0 T, InBall E (g t) := by
  obtain ⟨g,hm,hp,he⟩ := representative hl hu hb ht hf ha
  have h : EnergyBound g T := by
    refine ⟨ht,hm,?_,1+E,?_⟩
    · intro t h
      exact ⟨slice_measurable hm t,hp t,(hf t h).1.2.2.1.congr (he t h),
        (hf t h).1.2.2.2.congr (Radial.velocity_congr (he t h) _)⟩
    · intro t h
      have h₁ : mass (f t) = mass (g t) := integral_congr_ae (he t h)
      have h₂ : energy (f t) = energy (g t) :=
        integral_congr_ae (Radial.velocity_congr (he t h) _)
      rw [← h₁,← h₂,(hf t h).2.1]
      exact add_le_add le_rfl (hf t h).2.2
  exact ⟨g,h,he,ball_agrees hf he h⟩

end Transport

end Kinetic
end
