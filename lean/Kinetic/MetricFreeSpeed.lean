module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.MetricSpeed
public import Kinetic.MetricObservable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Transport

/-- Rational times in the interval. -/
def markTime (T : ℝ) (q : ℚ) : ℝ := max 0 (min (q:ℝ) T)

theorem markTime_mem {T : ℝ} (hT : 0 < T) (q : ℚ) : markTime T q ∈ Icc 0 T :=
  ⟨le_max_left _ _,max_le hT.le (min_le_right _ _)⟩

theorem markTime_near {T s δ : ℝ} (hs : s ∈ Icc 0 T) (hδ : 0 < δ) : ∃ q, |markTime T q - s| < δ := by
  obtain ⟨q,h₁,h₂⟩ := exists_rat_btwn (show s < s+δ by linarith)
  refine ⟨q,?_⟩
  have h₃ : 0 ≤ (q:ℝ) := hs.1.trans h₁.le
  have h₄ : markTime T q = min (q:ℝ) T := max_eq_right (le_min h₃ (hs.1.trans hs.2))
  rw [h₄,abs_of_nonneg (by linarith [le_min h₁.le hs.2] : 0 ≤ min (q:ℝ) T - s)]
  linarith [min_le_left (q:ℝ) T]

/-- The facts about the distance on a curve. -/
structure Walk (T : ℝ) (d : ℝ → ℝ → ℝ≥0∞) : Prop where
  pos : 0 < T
  self : ∀ x ∈ Icc 0 T, d x x = 0
  symm : ∀ x y, d x y = d y x
  tri : ∀ x y z, d x z ≤ d x y + d y z
  fin : ∀ x ∈ Icc 0 T, ∀ y ∈ Icc 0 T, d x y < ⊤

variable {T : ℝ} {d : ℝ → ℝ → ℝ≥0∞} {m : ℝ → ℝ}

theorem walk_fin (h0 : ∀ x ∈ Icc 0 T, d x x = 0) (hs : ∀ x y, d x y = d y x) (hm : Controls T d m) :
    ∀ x ∈ Icc 0 T, ∀ y ∈ Icc 0 T, d x y < ⊤ := by
  intro x hx y hy
  rcases lt_trichotomy x y with h|h|h
  · exact (hm.2.2 x y hx.1 h hy.2).trans_lt ENNReal.ofReal_lt_top
  · rw [h,h0 y hy]
    exact ENNReal.zero_lt_top
  · rw [hs]
    exact (hm.2.2 y x hy.1 h hx.2).trans_lt ENNReal.ofReal_lt_top

/-- The distance from a marked point of the curve. -/
def apart (T : ℝ) (d : ℝ → ℝ → ℝ≥0∞) (q : ℚ) (t : ℝ) : ℝ := (d t (markTime T q)).toReal

theorem Walk.real_tri (h : Walk T d) {x y z : ℝ} (hx : x ∈ Icc 0 T) (hy : y ∈ Icc 0 T) (hz : z ∈ Icc 0 T) :
    (d x z).toReal ≤ (d x y).toReal + (d y z).toReal := by
  rw [← ENNReal.toReal_add (h.fin x hx y hy).ne (h.fin y hy z hz).ne]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨(h.fin x hx y hy).ne,(h.fin y hy z hz).ne⟩) (h.tri x y z)

theorem Walk.apart_le (h : Walk T d) (q : ℚ) {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    |apart T d q s - apart T d q t| ≤ (d s t).toReal := by
  have hq := markTime_mem h.pos q
  have h₁ := h.real_tri hs ht hq
  have h₂ := h.real_tri ht hs hq
  rw [h.symm t s] at h₂
  exact abs_le.mpr ⟨by unfold apart; linarith,by unfold apart; linarith⟩

/-- The integral of a control. -/
def grown' (m : ℝ → ℝ) (t : ℝ) : ℝ := ∫ τ in (0:ℝ)..t, m τ

theorem grown_diff (hm : IntegrableOn m (Icc 0 T)) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    grown' m t - grown' m s = ∫ τ in Ioc s t, m τ := by
  have hi (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ T) : IntervalIntegrable m volume 0 x :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mpr (hm.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl hx')))
  unfold grown'
  rw [intervalIntegral.integral_interval_sub_left (hi t (hs.trans hst) ht) (hi s hs (hst.trans ht)),intervalIntegral.integral_of_le hst]

theorem control_nonneg (hm : Controls T d m) {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ T) : 0 ≤ ∫ τ in Ioc s t, m τ := by
  refine integral_nonneg_of_ae ?_
  exact ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Icc_self.trans (Icc_subset_Icc hs ht)) hm.2.1

/-- The distance of two points is at most the increment of the integral. -/
theorem Walk.dist_grown (h : Walk T d) (hm : Controls T d m) {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    (d s t).toReal ≤ |grown' m s - grown' m t| := by
  have key {x y : ℝ} (hx : x ∈ Icc 0 T) (hy : y ∈ Icc 0 T) (hxy : x < y) : (d x y).toReal ≤ |grown' m y - grown' m x| := by
    have h₀ := control_nonneg hm hx.1 hy.2
    rw [grown_diff hm.1 hx.1 hxy.le hy.2,abs_of_nonneg h₀]
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hm.2.2 x y hx.1 hxy hy.2)
    rwa [ENNReal.toReal_ofReal h₀] at this
  rcases lt_trichotomy s t with a|a|a
  · rw [abs_sub_comm]
    exact key hs ht a
  · rw [a,h.self t ht]
    simp
  · rw [h.symm]
    exact key ht hs a

theorem grown_ac (hT : 0 < T) (hm : IntegrableOn m (Icc 0 T)) : AbsolutelyContinuousOnInterval (grown' m) 0 T := by
  have hi : IntervalIntegrable m volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr (hm.mono_set Ioc_subset_Icc_self)
  exact hi.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)

theorem grown_deriv (hT : 0 < T) (hm : IntegrableOn m (Icc 0 T)) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), HasDerivAt (grown' m) (m t) t := by
  have hi : IntervalIntegrable m volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr (hm.mono_set Ioc_subset_Icc_self)
  have h := hi.ae_hasDerivAt_integral
  rw [uIcc_of_le hT.le] at h
  filter_upwards [ae_restrict_of_ae h,ae_restrict_mem measurableSet_Ioc] with t h₁ h₂
  exact h₁ (Ioc_subset_Icc_self h₂) 0 ⟨le_rfl,hT.le⟩

theorem Walk.apart_ac (h : Walk T d) (hm : Controls T d m) (q : ℚ) : AbsolutelyContinuousOnInterval (apart T d q) 0 T :=
  ac_of_dist h.pos (grown_ac h.pos hm.1) fun s hs t ht => by
    rw [Real.dist_eq,Real.dist_eq]
    exact (h.apart_le q hs ht).trans (h.dist_grown hm hs ht)

theorem Walk.apart_deriv (h : Walk T d) (hm : Controls T d m) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ q : ℚ, HasDerivAt (apart T d q) (deriv (apart T d q) t) t := by
  rw [ae_all_iff]
  intro q
  have h₁ := (h.apart_ac hm q).ae_differentiableAt
  rw [uIcc_of_le h.pos.le] at h₁
  filter_upwards [ae_restrict_of_ae h₁,ae_restrict_mem measurableSet_Ioc] with t a₁ a₂
  exact (a₁ (Ioc_subset_Icc_self a₂)).hasDerivAt

/-- Times inside the interval. -/
theorem inner_times (T : ℝ) : ∀ᵐ t ∂volume.restrict (Ioc 0 T), Icc 0 T ∈ 𝓝 t := by
  have h : ∀ᵐ t ∂volume.restrict (Ioc 0 T), t ≠ T := ae_restrict_of_ae (by simp [ae_iff])
  filter_upwards [h,ae_restrict_mem measurableSet_Ioc] with t h₁ h₂
  exact Icc_mem_nhds h₂.1 (lt_of_le_of_ne h₂.2 h₁)

/-- Each control bounds the derivatives of all distances. -/
theorem Walk.deriv_le (h : Walk T d) (hm : Controls T d m) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ q : ℚ, |deriv (apart T d q) t| ≤ m t := by
  filter_upwards [h.apart_deriv hm,grown_deriv h.pos hm.1,inner_times T,
    ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hm.2.1] with t h₁ h₂ h₃ h₄ q
  have a₁ := (hasDerivAt_iff_tendsto_slope.mp (h₁ q)).abs
  have a₂ := (hasDerivAt_iff_tendsto_slope.mp h₂).abs
  rw [abs_of_nonneg h₄] at a₂
  refine le_of_tendsto_of_tendsto a₁ a₂ ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds h₃] with s hs
  have ht := mem_of_mem_nhds h₃
  rw [slope_def_field,slope_def_field,abs_div,abs_div]
  exact div_le_div_of_nonneg_right ((h.apart_le q hs ht).trans (h.dist_grown hm hs ht)) (abs_nonneg _)

/-- The metric derivative. -/
def pace (T : ℝ) (d : ℝ → ℝ → ℝ≥0∞) (t : ℝ) : ℝ := (⨆ q : ℚ, ENNReal.ofReal |deriv (apart T d q) t|).toReal

theorem pace_meas (T : ℝ) (d : ℝ → ℝ → ℝ≥0∞) : Measurable (pace T d) :=
  (Measurable.iSup fun q => (measurable_deriv _).abs.ennreal_ofReal).ennreal_toReal

theorem pace_le {t : ℝ} {x : ℝ} (hx : 0 ≤ x) (h : ∀ q : ℚ, |deriv (apart T d q) t| ≤ x) : pace T d t ≤ x := by
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (iSup_le fun q => ENNReal.ofReal_le_ofReal (h q))
  rwa [ENNReal.toReal_ofReal hx] at this

theorem le_pace {t : ℝ} {x : ℝ} (h : ∀ q : ℚ, |deriv (apart T d q) t| ≤ x) (q : ℚ) : |deriv (apart T d q) t| ≤ pace T d t := by
  have hf : (⨆ q : ℚ, ENNReal.ofReal |deriv (apart T d q) t|) ≠ ⊤ :=
    ((iSup_le fun q => ENNReal.ofReal_le_ofReal (h q)).trans_lt ENNReal.ofReal_lt_top).ne
  have := ENNReal.toReal_mono hf (le_iSup (fun q : ℚ => ENNReal.ofReal |deriv (apart T d q) t|) q)
  rwa [ENNReal.toReal_ofReal (abs_nonneg _)] at this

theorem pace_nonneg (t : ℝ) : 0 ≤ pace T d t := ENNReal.toReal_nonneg

theorem icc_ioc (T : ℝ) : (volume : Measure ℝ).restrict (Icc 0 T) = volume.restrict (Ioc 0 T) :=
  (Measure.restrict_congr_set Ioc_ae_eq_Icc).symm

theorem Walk.pace_int (h : Walk T d) (hm : Controls T d m) : IntegrableOn (pace T d) (Icc 0 T) := by
  have hmi := hm.1
  unfold IntegrableOn at hmi ⊢
  rw [icc_ioc] at hmi ⊢
  refine hmi.mono' (pace_meas T d).aestronglyMeasurable ?_
  filter_upwards [h.deriv_le hm,ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hm.2.1] with t h₁ h₂
  rw [Real.norm_of_nonneg (pace_nonneg t)]
  exact pace_le h₂ h₁

/-- The metric derivative controls the distance. -/
theorem Walk.pace_controls (h : Walk T d) (hm : Controls T d m) : Controls T d (pace T d) := by
  have hi := h.pace_int hm
  refine ⟨hi,ae_of_all _ fun t => pace_nonneg t,fun s t hs hst ht => ?_⟩
  have hs' : s ∈ Icc 0 T := ⟨hs,hst.le.trans ht⟩
  have ht' : t ∈ Icc 0 T := ⟨hs.trans hst.le,ht⟩
  have hsub : Ioc s t ⊆ Ioc 0 T := Ioc_subset_Ioc hs ht
  rw [← ENNReal.ofReal_toReal (h.fin s hs' t ht').ne]
  refine ENNReal.ofReal_le_ofReal (le_of_forall_pos_le_add fun ε hε => ?_)
  -- a marked point near the first point
  have hc : ContinuousWithinAt (grown' m) (Icc 0 T) s := by
    have := (grown_ac h.pos hm.1).continuousOn
    rw [uIcc_of_le h.pos.le] at this
    exact this s hs'
  obtain ⟨δ,hδ,hδ'⟩ := Metric.continuousWithinAt_iff.mp hc (ε/2) (by positivity)
  obtain ⟨q,hq⟩ := markTime_near hs' hδ
  have hqm := markTime_mem h.pos q
  have hsmall : apart T d q s ≤ ε/2 := by
    refine (h.dist_grown hm hs' hqm).trans ?_
    rw [abs_sub_comm]
    exact (hδ' hqm hq).le
  have hstep : apart T d q t - apart T d q s ≤ ∫ τ in Ioc s t, pace T d τ := by
    have h₁ := ((h.apart_ac hm q).mono (c := s) (d := t) (by
      rw [uIcc_of_le hst.le,uIcc_of_le h.pos.le]; exact Icc_subset_Icc hs ht))
    have h₂ := h₁.integral_deriv_eq_sub
    rw [intervalIntegral.integral_of_le hst.le] at h₂
    have h₃ : IntegrableOn (deriv (apart T d q)) (Ioc s t) := (intervalIntegrable_iff_integrableOn_Ioc_of_le hst.le).mp h₁.intervalIntegrable_deriv
    rw [← h₂]
    refine integral_mono_ae h₃ (hi.mono_set (hsub.trans Ioc_subset_Icc_self)) ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (h.deriv_le hm)] with τ hτ
    exact (le_abs_self _).trans (le_pace hτ q)
  have h₄ := h.real_tri hs' hqm ht'
  rw [h.symm (markTime T q) t] at h₄
  change (d s t).toReal ≤ apart T d q s + apart T d q t at h₄
  linarith

/-- Ambrosio, Gigli and Savaré, Theorem 1.1.2, for the distances between the points of a curve. -/
theorem metric_derivative : MetricDerivative := by
  rintro T d hT h0 hs ht ⟨m,hm⟩
  have h : Walk T d := ⟨hT,h0,hs,ht,walk_fin h0 hs hm⟩
  have hp := h.pace_controls hm
  refine ⟨pace T d,pace_meas T d,hp,?_,fun m' hm' => ?_⟩
  · filter_upwards [h.apart_deriv hm,h.deriv_le hm,grown_deriv hT hp.1,inner_times T] with t h₁ h₂ h₃ h₄
    have ht' := mem_of_mem_nhds h₄
    have hr : Tendsto (fun s => (d s t).toReal/|s-t|) (𝓝[≠] t) (𝓝 (pace T d t)) := by
      refine tendsto_order.mpr ⟨fun a ha => ?_,fun a ha => ?_⟩
      · obtain ⟨q,hq⟩ : ∃ q : ℚ, a < |deriv (apart T d q) t| := by
          by_contra hn
          push Not at hn
          rcases le_or_gt 0 a with ha0|ha0
          · exact absurd (pace_le ha0 hn) (not_le.mpr ha)
          · linarith [abs_nonneg (deriv (apart T d 0) t),hn 0]
        have a₁ := (hasDerivAt_iff_tendsto_slope.mp (h₁ q)).abs
        filter_upwards [a₁.eventually (lt_mem_nhds hq),mem_nhdsWithin_of_mem_nhds h₄] with s b₁ b₂
        refine b₁.trans_le ?_
        rw [slope_def_field,abs_div]
        exact div_le_div_of_nonneg_right (h.apart_le q b₂ ht') (abs_nonneg _)
      · have a₂ := (hasDerivAt_iff_tendsto_slope.mp h₃).abs
        rw [abs_of_nonneg (pace_nonneg t)] at a₂
        filter_upwards [a₂.eventually (gt_mem_nhds ha),mem_nhdsWithin_of_mem_nhds h₄] with s b₁ b₂
        refine lt_of_le_of_lt ?_ b₁
        rw [slope_def_field,abs_div]
        exact div_le_div_of_nonneg_right (h.dist_grown hp b₂ ht') (abs_nonneg _)
    refine ((ENNReal.continuous_ofReal.tendsto _).comp hr).congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds h₄,self_mem_nhdsWithin] with s b₁ b₂
    have b₃ : 0 < |s-t| := abs_pos.mpr (sub_ne_zero.mpr b₂)
    simp only [Function.comp_apply]
    rw [ENNReal.ofReal_div_of_pos b₃,ENNReal.ofReal_toReal (h.fin s b₁ t ht').ne]
  · filter_upwards [h.deriv_le hm',ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hm'.2.1] with t h₁ h₂
    exact pace_le h₂ h₁

end Transport

end Kinetic
end
