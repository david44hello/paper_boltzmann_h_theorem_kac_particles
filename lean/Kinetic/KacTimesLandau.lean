module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacTimes
public import Kinetic.LandauComplete

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac
open Weak

/-- A curve with a current of finite action. Nothing is said about the equation. -/
structure RoughL (a : ℝ) (f : Path) (V : CurrentL) (T : ℝ) : Prop where
  bound : EnergyBound f T
  meas : Measurable (Function.uncurry V)
  act : total (fun t => actionL (-a) (f t) (V t) ^ (1/2 : ℝ)) 0 T < ⊤

variable {a T s t δ η γ : ℝ} {f : Path} {V : CurrentL} {G : Set ℝ}

theorem RoughL.active (h : RoughL a f V T) :
    ∀ᵐ τ ∂volume.restrict (Ioc 0 T), actionL (-a) (f τ) (V τ) < ⊤ := by
  have hm : Measurable (fun τ => curveCostL (-a) f V τ ^ (1/2 : ℝ)) :=
    (measurable_curveCostL h.bound.2.1 h.meas _).pow_const _
  filter_upwards [ae_lt_top hm (μ := volume.restrict (Ioc 0 T)) h.act.ne] with τ ht
  apply lt_top_iff_ne_top.mpr
  intro he
  rw [curveCostL,he,ENNReal.top_rpow_of_pos (by norm_num)] at ht
  exact lt_irrefl _ ht

theorem RoughL.arc (ha : 0 < a) (hu : a ≤ 4) (h : RoughL a f V T) (hs : 0 ≤ s) (ht : t ≤ T) :
    Integrable (arcCurrent V) ((volume.restrict (Ioc s t)).prod volume) := by
  obtain ⟨M,hM⟩ := h.bound.2.2.2
  let C := arcFactor a * (10*M^2)
  have hC : 0 ≤ C := mul_nonneg (sq_nonneg _) (by positivity)
  let A := curveCostL (-a) f V
  have hm : Measurable (fun τ => A τ ^ (1/2 : ℝ)) :=
    (measurable_curveCostL h.bound.2.1 h.meas _).pow_const _
  have hi := integrable_toReal_of_lintegral_ne_top hm.aemeasurable
    (show (∫⁻ τ in Ioc (0:ℝ) T, A τ ^ (1/2 : ℝ)) ≠ ⊤ from h.act.ne)
  have hj := hi.mono_measure (Measure.restrict_mono (Ioc_subset_Ioc hs ht) le_rfl)
  have hV : Measurable (arcCurrent V) := h.meas.norm.mul (arcWeight_meas.comp measurable_snd)
  have hp (p) : 0 ≤ arcCurrent V p := mul_nonneg (norm_nonneg _) (arcWeight_nonneg _)
  have hb : ∀ᵐ τ ∂volume.restrict (Ioc s t),
      Integrable (fun z => arcCurrent V (τ,z)) ∧
      ‖∫ z, ‖arcCurrent V (τ,z)‖‖ ≤ Real.sqrt C * (A τ ^ (1/2:ℝ)).toReal := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae_restrict_of_subset
      (Ioc_subset_Ioc hs ht) h.active] with τ hτ hA
    have hτ' : τ ∈ Icc 0 T := ⟨hs.trans hτ.1.le,hτ.2.trans ht⟩
    obtain ⟨hiτ,hbτ⟩ := landau_arc_cs ha hu (h.bound.2.2.1 _ hτ') (hM τ hτ')
      (h.meas.comp measurable_prodMk_left) hA
    refine ⟨hiτ,?_⟩
    have hc := work_sqrt_control (a := A τ) (d := 1) (x := ∫ z, arcCurrent V (τ,z)) hC
      (by rw [sq_abs, ENNReal.toReal_one,mul_one,mul_comm]; exact hbτ)
    simp only [Real.norm_of_nonneg (hp _)]
    simpa only [crossRoot,mul_one] using hc
  rw [integrable_prod_iff hV.aestronglyMeasurable]
  exact ⟨hb.mono (fun _ e => e.1), (hj.const_mul (Real.sqrt C)).mono'
    hV.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable (hb.mono (fun _ e => e.2))⟩

theorem flow_meas (hV : Measurable (Function.uncurry V)) {φ : Density} (hφ : IsTest φ) :
    Measurable (flowL V φ) := hV.inner ((Weak.testL_meas hφ.1).comp measurable_snd)

theorem flow_int (hV : Measurable (Function.uncurry V))
    (hw : Integrable (arcCurrent V) ((volume.restrict (Ioc s t)).prod volume)) {φ : Density} (hφ : IsTest φ) :
    Integrable (flowL V φ) ((volume.restrict (Ioc s t)).prod volume) := by
  obtain ⟨M,hM,h₁,h₂⟩ := compact_test_bound hφ
  exact (hw.const_mul (3*M)).mono' (flow_meas hV hφ).aestronglyMeasurable
    (ae_of_all _ (flowL_bound hφ hM h₁ h₂ V))

/-- The tested Landau equation for one pair of times. -/
def pairTestedL (V : CurrentL) (f : Path) (s t : ℝ) : Prop := ∀ φ, IsTest φ →
  (∫ v, φ v * (f t v - f s v)) = 2 * ∫ p, flowL V φ p ∂(volume.restrict (Ioc s t)).prod volume

theorem pair_closure (hV : Measurable (Function.uncurry V)) (hfs : Admissible (f s)) (hft : Admissible (f t))
    (h : pairTestedL V f s t) (hw : Integrable (arcCurrent V) ((volume.restrict (Ioc s t)).prod volume))
    {g : Density} (hg : SmoothApproxTests g) :
    Integrable (flowL V g) ((volume.restrict (Ioc s t)).prod volume) ∧
    (∫ v, g v * (f t v - f s v)) =
      2 * ∫ p, flowL V g p ∂(volume.restrict (Ioc s t)).prod volume := by
  obtain ⟨hgd,φ,hφ,hgerm,M,hM,hv,h₁,h₂⟩ := hg
  have hF : Integrable (fun v => f t v - f s v) := hft.2.2.1.sub hfs.2.2.1
  have hφm (n) := (hφ n).1.continuous.measurable
  have hleft : Tendsto (fun n => ∫ v, φ n v * (f t v - f s v)) atTop
      (𝓝 (∫ v, g v * (f t v - f s v))) := by
    refine tendsto_integral_of_dominated_convergence (fun v => M * ‖f t v - f s v‖)
      (fun n => ((hφm n).aestronglyMeasurable.mul hF.aestronglyMeasurable))
      (hF.norm.const_mul _) ?_ (ae_of_all _ fun v => (germ_point_limit hgerm v).mul_const _)
    intro n
    filter_upwards with v
    rw [norm_mul, Real.norm_eq_abs (φ n v)]
    exact mul_le_mul_of_nonneg_right (hv n v) (norm_nonneg _)
  have hi (n) := flow_int hV hw (hφ n)
  have hb (n) := flowL_bound (hφ n) hM (h₁ n) (h₂ n) V
  have hp (p : ℝ × Pair) : Tendsto (fun n => flowL V (φ n) p) atTop (𝓝 (flowL V g p)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [angular_test_limit hgd hφ hgerm p.2] with n hn
    rw [flowL,flowL,hn]
  have hw' := hw.const_mul (3*M)
  have hright := tendsto_integral_of_dominated_convergence (F := fun n => flowL V (φ n))
    (fun p => 3*M*arcCurrent V p) (fun n => (hi n).aestronglyMeasurable) hw'
    (fun n => ae_of_all _ (hb n)) (ae_of_all _ hp)
  have hm : AEStronglyMeasurable (flowL V g) ((volume.restrict (Ioc s t)).prod volume) :=
    aestronglyMeasurable_of_tendsto_ae (f := fun n => flowL V (φ n)) atTop
      (fun n => (hi n).aestronglyMeasurable) (ae_of_all _ hp)
  refine ⟨hw'.mono' hm (ae_of_all _ fun p => le_of_tendsto' (hp p).norm (fun n => hb n p)), ?_⟩
  exact tendsto_nhds_unique (hleft.congr fun n => h _ (hφ n)) (hright.const_mul 2)

theorem pair_massL (hV : Measurable (Function.uncurry V)) (hfs : Admissible (f s)) (hft : Admissible (f t))
    (h : pairTestedL V f s t) (hw : Integrable (arcCurrent V) ((volume.restrict (Ioc s t)).prod volume)) :
    mass (f t) = mass (f s) := by
  have hh := (pair_closure hV hfs hft h hw constant_approx).2
  have h0 (p : ℝ × Pair) : flowL V (fun _ => 1) p = 0 := by
    have he : testL (fun _ => 1) p.2 = 0 := by
      ext i
      rw [testL_component constant_approx.1]
      simp
    rw [flowL,he,inner_zero_right]
  simp only [h0,integral_zero,mul_zero,one_mul,integral_sub hft.2.2.1 hfs.2.2.1,sub_eq_zero] at hh
  exact hh

theorem pair_incrementL (hV : Measurable (Function.uncurry V)) (hfs : Admissible (f s)) (hft : Admissible (f t))
    (h : pairTestedL V f s t) (hw : Integrable (arcCurrent V) ((volume.restrict (Ioc s t)).prod volume))
    (hd : 0 < δ) (v : Vel) :
    smooth δ (f t) v - smooth δ (f s) v = ∫ τ in Ioc s t, gaussianL δ V τ v := by
  obtain ⟨hi,he⟩ := pair_closure hV hfs hft h hw (gaussian_approx hd v)
  rw [integral_prod _ hi] at he
  unfold gaussianL smooth
  rw [← integral_sub (smooth_point_integrable hft.2.2.1 hd v) (smooth_point_integrable hfs.2.2.1 hd v),
    integral_const_mul]
  simp only [mul_sub] at he
  exact he

/-- The tested Landau equation for good times. -/
def onGoodL (V : CurrentL) (f : Path) (G : Set ℝ) (T : ℝ) : Prop :=
  ∀ s ∈ G, ∀ t ∈ G, 0 ≤ s → s < t → t ≤ T → pairTestedL V f s t

theorem good_workL (ha : 0 < a) (hu : a ≤ 4) (h : RoughL a f V T) (hc : onGoodL V f G T)
    (hG : ∀ᵐ r ∂volume.restrict (Icc 0 T), r ∈ G)
    (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T) (hsG : s ∈ G) (htG : t ∈ G)
    (hd : 0 < δ) (hd' : δ ≤ 1) (he : 0 < η) :
    regEntropy (f t) heavyTail δ η - regEntropy (f s) heavyTail δ η =
      2 * ∑ i : Fin 3, ∫ τ in Ioc s t, pairAdjoint δ (logProfile f δ η τ) (fun z => V τ z i) i := by
  have hw := h.arc ha hu hs ht
  have hI := (angular_against_integral
    (angular_against_integrable hd hd' h.meas hw (L := fun _ _ => 1) measurable_const
      zero_le_one (fun _ _ v => by simpa using velocityLog_one v))).1
  simp only [one_mul] at hI
  obtain ⟨C,hC,hb⟩ := uniform_log_bound h.bound hd hd' he
  obtain ⟨hl,eq⟩ := angular_against_integral (angular_against_integrable hd hd' h.meas hw
    (logProfile_meas h.bound.2.1 δ η) hC (fun τ hτ => hb _ ⟨hs.trans hτ.1.le,hτ.2.trans ht⟩))
  have hadm (r) (h₀ : 0 ≤ r) (h₁ : r ≤ T) := h.bound.2.2.1 r ⟨h₀,h₁⟩
  refine (good_entropy_derivative (Z := gaussianL δ V) h.bound heavyTail_admissible hd hd' he
    (smooth_floor_pos hd) hs hst ht (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc hs ht) hG)
    hsG htG hI hl fun v r hr hrG => ?_).trans eq
  rcases hr.1.eq_or_lt with e|e
  · subst r
    simp
  exact pair_incrementL h.meas (hadm s hs (hst.le.trans ht)) (hadm r (hs.trans hr.1) (hr.2.trans ht))
    (hc s hsG r hrG hs e (hr.2.trans ht)) (h.arc ha hu hs (hr.2.trans ht)) hd v

theorem dualityL (ha : 0 < a) (hu : a ≤ 4) (h : RoughL a f V T) (hd : 0 < δ)
    (hd' : δ ≤ 1) : LandauDual δ f V T := by
  intro η he _ i
  obtain ⟨C,hC,hb⟩ := uniform_log_bound h.bound hd hd' he
  filter_upwards [h.active,ae_restrict_mem measurableSet_Ioc] with τ hA ht
  have hτ := Ioc_subset_Icc_self ht
  have hf := h.bound.2.2.1 _ hτ
  exact angular_exchange ha hu hd hd' he hf hC (hb _ hτ)
    (component_measurable (vector_slice h.meas τ) i)
    ((component_action_le hf a (V τ) i).trans_lt hA) i

theorem eta_timeL (ha : 0 < a) (hu : a ≤ 4) (hd : 0 < δ) (hd' : δ ≤ 1)
    (h : RoughL a f V T) (hs : 0 ≤ s) (ht : t ≤ T) (i : Fin 3) :
    Tendsto (fun n => ∫ τ in Ioc s t, landauEta δ (reciprocalWidth n) i
      (f τ) heavyTail (axisComponent V i τ)) atTop
      (𝓝 (∫ τ in Ioc s t, landauFixed δ i (f τ) (axisComponent V i τ))) := by
  obtain ⟨M,hM⟩ := h.bound.2.2.2
  let C := actionConstant 1 * motionFactor a 1 δ (M+(mass heavyTail + energy heavyTail))
  have hC : 0 ≤ C := mul_nonneg (actionConstant_nonneg _) (motionFactor_nonneg le_rfl hd)
  have hc : (∫⁻ τ in Ioc s t, crossRoot (curveCostL (-a) f V τ) 1) < ⊤ := by
    simp only [crossRoot,mul_one]
    exact (lintegral_mono_set (Ioc_subset_Ioc hs ht)).trans_lt h.act
  refine scalar_time_limit (measurable_curveCostL h.bound.2.1 h.meas (-a)) measurable_const hc hC
    (fun n => time_eta_measurable h.bound.2.1 h.meas heavyTail_admissible.1 δ (reciprocalWidth n) i) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae_restrict_of_subset
    (Ioc_subset_Ioc hs ht) h.active] with τ hτ hA
  have he : τ ∈ Icc 0 T := ⟨hs.trans hτ.1.le,hτ.2.trans ht⟩
  have hf := h.bound.2.2.1 τ he
  have hU : Measurable (axisComponent V i τ) := component_measurable (vector_slice h.meas τ) i
  have hb := component_action_le hf a (V τ) i
  have hres := landau_eta_result ha hu hd hd' hf heavyTail_admissible (hM τ he)
    (smooth_floor_pos hd) hU (hb.trans_lt hA) i reciprocalWidth_pos reciprocalWidth_le reciprocalWidth_limit
  refine ⟨fun n => ?_,hres.2⟩
  rw [ENNReal.toReal_one,mul_one]
  exact (hres.1 n).trans (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hA.ne hb) hC)

theorem good_fixedL (ha : 0 < a) (hu : a ≤ 4) (hd : 0 < δ) (hd' : δ ≤ 1)
    (h : RoughL a f V T) (hc : onGoodL V f G T) (hG : ∀ᵐ r ∂volume.restrict (Icc 0 T), r ∈ G)
    (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T) (hsG : s ∈ G) (htG : t ∈ G) :
    entropy (smooth δ (f t)) - entropy (smooth δ (f s)) =
    2 * ∑ i : Fin 3, ∫ τ in Ioc s t, landauFixed δ i (f τ) (axisComponent V i τ) := by
  have hft := h.bound.2.2.1 t ⟨hs.trans hst.le,ht⟩
  have hfs := h.bound.2.2.1 s ⟨hs,hst.le.trans ht⟩
  have h₁ := regEntropy_tendsto hd hd' hft heavyTail_admissible
  have h₂ := regEntropy_tendsto hd hd' hfs heavyTail_admissible
  have hl := tendsto_finsetSum Finset.univ (fun (i : Fin 3) _ => eta_timeL ha hu hd hd' h hs ht i)
  rw [pair_massL h.meas hfs hft (hc s hsG t htG hs hst ht) (h.arc ha hu hs ht)] at h₁
  have he := h₁.sub h₂
  rw [sub_sub_sub_cancel_right] at he
  refine tendsto_nhds_unique (he.congr' ?_) (hl.const_mul 2)
  filter_upwards with n
  rw [good_workL ha hu h hc hG hs hst ht hsG htG hd hd' (reciprocalWidth_pos n)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc hs ht)
    (dualityL ha hu h hd hd' _ (reciprocalWidth_pos n) (reciprocalWidth_le n) i))

theorem width_timeL (ha : 0 < a) (hu : a ≤ 4) (h : RoughL a f V T)
    (hc : LandauCross (-a) f V T) (hg : ∀ᵐ τ ∂volume.restrict (Ioc 0 T), AngularGradient (f τ) (selected (f τ)))
    (hs : 0 ≤ s) (ht : t ≤ T) (i : Fin 3) :
    Integrable (timeComponentWork f V (selectedPath f) i)
      ((volume.restrict (Ioc s t)).prod volume) ∧
    Tendsto (fun n => ∫ τ in Ioc s t, landauFixed (reciprocalWidth n) i
      (f τ) (axisComponent V i τ)) atTop
      (𝓝 (∫ p, timeComponentWork f V (selectedPath f) i p
        ∂(volume.restrict (Ioc s t)).prod volume)) := by
  let μ := volume.restrict (Ioc s t)
  let A := curveCostL (-a) f V
  let D := curveCostL a f (selectedPath f)
  let W := timeComponentWork f V (selectedPath f) i
  let J n τ := landauFixed (reciprocalWidth n) i (f τ) (axisComponent V i τ)
  have hm := selected_measurable h.bound.2.1
  have hA : Measurable A := measurable_curveCostL h.bound.2.1 h.meas _
  have hD : Measurable D := measurable_curveCostL h.bound.2.1 hm _
  have hW : Measurable W := measurable_timeComponentWork h.bound.2.1 h.meas hm i
  have hC : Measurable (fun τ => crossRoot (A τ) (D τ)) := (hA.mul hD).pow_const _
  have hC' := selected_cross (G := selectedPath f) hc (hg.mono fun _ h _ => h) hs ht
  have res : ∀ᵐ τ ∂μ, Integrable (fun z => W (τ,z)) ∧
      (∫ z, |W (τ,z)|)^2 ≤ (A τ).toReal * (D τ).toReal ∧
      (∀ n, |J n τ|^2 ≤ widthFactor * (A τ).toReal * (D τ).toReal) ∧
      Tendsto (fun n => J n τ) atTop (𝓝 (∫ z, W (τ,z))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc hs ht) h.active,
      ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc hs ht) hg,
      ae_lt_top (μ := μ) hC hC'.ne] with τ hτ hfin hgrad hcross
    have he : τ ∈ Icc 0 T := ⟨hs.trans hτ.1.le,hτ.2.trans ht⟩
    refine landau_slice_limit ha hu (h.bound.2.2.1 _ he) (vector_slice h.meas τ)
      (vector_slice hm τ) hfin ?_ i reciprocalWidth_pos reciprocalWidth_limit
    intro hn
    refine ⟨hgrad,?_⟩
    change D τ < ⊤
    apply lt_top_iff_ne_top.mpr
    intro heq
    change crossRoot (A τ) (D τ) < ⊤ at hcross
    rw [crossRoot,heq,ENNReal.mul_top (show A τ ≠ 0 from hn),
      ENNReal.top_rpow_of_pos (by norm_num)] at hcross
    exact lt_irrefl _ hcross
  have hi : Integrable W (μ.prod volume) := by
    rw [integrable_prod_iff hW.aestronglyMeasurable]
    refine ⟨res.mono (fun _ e => e.1),
      (integrable_toReal_of_lintegral_ne_top (μ := μ) hC.aemeasurable hC'.ne).mono'
        hW.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_⟩
    filter_upwards [res] with τ e
    simp only [Real.norm_eq_abs, root_toReal]
    exact (Real.sqrt_sq_eq_abs _).symm.le.trans (Real.sqrt_le_sqrt e.2.1)
  refine ⟨hi,?_⟩
  rw [integral_prod _ hi]
  exact scalar_time_limit hA hD hC' widthFactor_nonneg
    (fun n => time_fixed_measurable h.bound.2.1 h.meas (reciprocalWidth n) i)
    (res.mono (fun _ e => e.2.2))

/-- The entropy at the good times is finite and bounded, if it is finite at the time zero. -/
theorem good_entropiesL (ha : 0 < a) (hu : a ≤ 4) (h : RoughL a f V T)
    (hx : LandauCross (-a) f V T) (hg : ∀ᵐ τ ∂volume.restrict (Ioc 0 T), AngularGradient (f τ) (selected (f τ)))
    (hc : onGoodL V f G T) (hG : ∀ᵐ r ∂volume.restrict (Icc 0 T), r ∈ G)
    (h0 : 0 ∈ G) (hE : EntropyFinite (f 0)) :
    ∃ C, ∀ t ∈ G, 0 ≤ t → t ≤ T → EntropyFinite (f t) ∧ entropy (f t) ≤ C := by
  have hT : 0 ≤ T := h.bound.1.le
  have hL (i) := (width_timeL ha hu h hx hg (s := 0) (t := T) le_rfl le_rfl i).1
  let C := ∑ i : Fin 3, ∫ p, |timeComponentWork f V (selectedPath f) i p| ∂(volume.restrict (Ioc 0 T)).prod volume
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => abs_nonneg _
  refine ⟨entropy (f 0) + 2*C,fun t htG ht0 ht => ?_⟩
  rcases ht0.eq_or_lt with hz|hz
  · subst t
    exact ⟨hE,by linarith⟩
  have h₀ := (recover_entropy (h.bound.2.2.1 0 ⟨le_rfl,hT⟩)
    reciprocalWidth_pos reciprocalWidth_le reciprocalWidth_limit).1 hE
  have hl := tendsto_finsetSum Finset.univ (fun (i : Fin 3) _ => (width_timeL ha hu h hx hg le_rfl ht i).2)
  have he : Tendsto (fun n => entropy (smooth (reciprocalWidth n) (f t))) atTop
      (𝓝 (entropy (f 0) + 2 * ∑ i : Fin 3, ∫ p, timeComponentWork f V (selectedPath f) i p
        ∂(volume.restrict (Ioc 0 t)).prod volume)) := by
    refine (h₀.add (hl.const_mul 2)).congr fun n => ?_
    rw [← good_fixedL ha hu (reciprocalWidth_pos n) (reciprocalWidth_le n) h hc hG le_rfl hz ht h0 htG]
    ring
  have hr := recover_entropy (h.bound.2.2.1 t ⟨ht0,ht⟩)
    reciprocalWidth_pos reciprocalWidth_le reciprocalWidth_limit
  have hfin : EntropyFinite (f t) := by
    by_contra hn
    exact not_tendsto_nhds_of_tendsto_atTop (hr.2 hn) _ he
  refine ⟨hfin,?_⟩
  rw [tendsto_nhds_unique (hr.1 hfin) he]
  have hmono : (volume.restrict (Ioc 0 t)).prod (volume : Measure Pair) ≤ (volume.restrict (Ioc 0 T)).prod volume :=
    Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc le_rfl ht) le_rfl) le_rfl
  have hle : (∑ i : Fin 3, ∫ p, timeComponentWork f V (selectedPath f) i p
      ∂(volume.restrict (Ioc 0 t)).prod volume) ≤ C := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hLt := (hL i).mono_measure hmono
    refine (integral_mono hLt hLt.abs fun p => le_abs_self _).trans ?_
    exact integral_mono_measure hmono (ae_of_all _ fun _ => abs_nonneg _) (hL i).abs
  linarith

/-- The natural current of a path with finite Landau production. -/
theorem landau_rough (hf : EnergyBound f T) (hfin : total (productionL (-a) ∘ f) 0 T < ⊤) :
    (∀ᵐ τ ∂volume.restrict (Ioc 0 T), AngularGradient (f τ) (selected (f τ))) →
    RoughL a f (naturalL (-a) (selectedPath f)) T ∧ LandauCross (-a) f (naturalL (-a) (selectedPath f)) T := by
  intro hg
  have same : ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      actionL (-a) (f t) (naturalL (-a) (selectedPath f) t) = productionL (-a) (f t) := by
    filter_upwards [hg] with t hgrad
    rw [production_eq_of_gradient hgrad]
    exact natural_landau_action (-a) (f t) (selectedPath f t)
  obtain ⟨hroot, hprod⟩ := sqrt_budget hfin
  have hpm : Measurable (fun p : ℝ × Pair => -(‖p.2.2‖ ^ (-a))) := by fun_prop
  refine ⟨⟨hf,hpm.smul (selected_measurable hf.2.1),?_⟩,?_⟩
  · refine lt_of_eq_of_lt (lintegral_congr_ae ?_) hroot
    filter_upwards [same] with t e
    exact congrArg (fun x : ℝ≥0∞ => x ^ (1/2 : ℝ)) e
  · refine lt_of_eq_of_lt (lintegral_congr_ae ?_) hprod
    filter_upwards [same] with t e
    simp only [crossRoot,Function.comp_apply, e]

/-- Countably many tests away from the axis approximate each of them boundedly and pointwise. -/
theorem countable_off (γ : ℝ) : ∃ Θ : ℕ → Fin 3 → Pair → ℝ, (∀ k, OffTest (Θ k)) ∧ ∀ Ψ, OffTest Ψ → γ < 0 →
    ∃ (q : ℕ → ℕ) (C : ℝ), (∀ k z, |divX (Θ (q k)) z| ≤ C) ∧
      (∀ k (z : Pair), |‖z.2‖ ^ (-γ) * ∑ i, Θ (q k) i z ^ 2| ≤ C) ∧
      (∀ z, Tendsto (fun k => divX (Θ (q k)) z) atTop (𝓝 (divX Ψ z))) ∧
      ∀ z i, Tendsto (fun k => Θ (q k) i z) atTop (𝓝 (Ψ i z)) := by
  let S (N : ℕ) : Set C(Pair, ℝ × (Fin 3 → ℝ)) := {F | ∃ Ψ : Fin 3 → Pair → ℝ, OffTest Ψ ∧
    (∀ z, F z = (divX Ψ z,fun i => Ψ i z)) ∧ (∀ z, |divX Ψ z| ≤ N) ∧
    ∀ z : Pair, |‖z.2‖ ^ (-γ) * ∑ i, Ψ i z ^ 2| ≤ N}
  have hz : OffTest (fun _ _ => (0:ℝ)) := (testSpace).zero_mem
  have hz' (z : Pair) : divX (fun _ _ => (0:ℝ)) z = 0 := by simp [divX,rotationD]
  have h0 (N) : (S N).Nonempty := ⟨0,fun _ _ => 0,hz,fun z => by rw [hz']; rfl,
    fun z => by rw [hz',abs_zero]; exact Nat.cast_nonneg N,fun z => by simp⟩
  have hd (N) : ∃ u : ℕ → S N, DenseRange u := by
    have := (h0 N).to_subtype
    exact TopologicalSpace.exists_dense_seq (S N)
  choose u hu using hd
  choose Φ hΦ using fun (N : ℕ) (F : S N) => F.2
  refine ⟨fun j => Φ j.unpair.1 (u j.unpair.1 j.unpair.2),fun j => (hΦ _ _).1,fun Ψ hΨ hg => ?_⟩
  obtain ⟨C₁,hC₁⟩ := divX_bound hΨ
  obtain ⟨C₂,hC₂⟩ := weight_bound hg hΨ
  obtain ⟨N,hN⟩ := exists_nat_ge (max C₁ C₂)
  let f : S N := ⟨⟨fun z => (divX Ψ z,fun i => Ψ i z),(divX_cont hΨ).prodMk
    (continuous_pi fun i => (hΨ.smooth i).continuous)⟩,Ψ,hΨ,fun z => rfl,
    fun z => (hC₁ z).trans ((le_max_left _ _).trans hN),fun z => (hC₂ z).trans ((le_max_right _ _).trans hN)⟩
  obtain ⟨w,hw,hl⟩ := mem_closure_iff_seq_limit.mp (hu N f)
  choose r hr using hw
  have hk (k : ℕ) : Φ (Nat.pair N (r k)).unpair.1 (u (Nat.pair N (r k)).unpair.1 (Nat.pair N (r k)).unpair.2) =
      Φ N (w k) := by
    rw [Nat.unpair_pair,← hr k]
  have hc (z : Pair) : Tendsto (fun k => (divX (Φ N (w k)) z,fun i => Φ N (w k) i z)) atTop
      (𝓝 (divX Ψ z,fun i => Ψ i z)) := by
    have h₁ : Tendsto (fun k => ((w k : S N) : C(Pair, ℝ × (Fin 3 → ℝ)))) atTop (𝓝 (f : C(Pair, ℝ × (Fin 3 → ℝ)))) :=
      (continuous_subtype_val.tendsto f).comp hl
    have h₂ := ((continuous_eval_const (F := C(Pair, ℝ × (Fin 3 → ℝ))) z).tendsto _).comp h₁
    refine h₂.congr fun k => ?_
    exact (hΦ N (w k)).2.1 z
  refine ⟨fun k => Nat.pair N (r k),N,fun k z => ?_,fun k z => ?_,fun z => ?_,fun z i => ?_⟩
  · simp only [hk]
    exact (hΦ N (w k)).2.2.1 z
  · simp only [hk]
    exact (hΦ N (w k)).2.2.2 z
  · simp only [hk]
    exact (continuous_fst.tendsto _).comp (hc z)
  · simp only [hk]
    exact (((continuous_apply i).comp continuous_snd).tendsto _).comp (hc z)

/-- A countable family for the duality formula. -/
def offTests (γ : ℝ) : ℕ → Fin 3 → Pair → ℝ := Classical.choose (countable_off γ)

/-- The Landau production as a countable supremum. -/
def dualProduction (γ : ℝ) (u : Density) : ℝ≥0∞ :=
  ⨆ k, ENNReal.ofReal (4 * ell u (offTests γ k) - 2 * quad γ u (offTests γ k))

theorem production_dual {u : Density} (hg : γ < 0) (hu : Admissible u) : productionL γ u = dualProduction γ u := by
  obtain ⟨hΘ,hdense⟩ := Classical.choose_spec (countable_off γ)
  refine le_antisymm ?_ (iSup_le fun k => ?_)
  · by_cases hS : dualProduction γ u = ⊤
    · rw [hS]
      exact le_top
    rw [← ENNReal.ofReal_toReal hS]
    refine landau_dual hg hu ENNReal.toReal_nonneg fun Ψ hΨ => ?_
    obtain ⟨q,C,h₁,h₂,h₃,h₄⟩ := hdense Ψ hΨ hg
    have hb := binary_integrable hu.2.2.1
    have hbm := binary_measurable hu.1
    have hl₁ : Tendsto (fun k => ell u (offTests γ (q k))) atTop (𝓝 (ell u Ψ)) := by
      refine (tendsto_integral_of_dominated_convergence (fun z => C * |binaryDensity u z|)
        (fun k => ((divX_cont (hΘ (q k))).measurable.mul hbm).aestronglyMeasurable) (hb.abs.const_mul C)
        (fun k => ae_of_all _ fun z => ?_) (ae_of_all _ fun z => (h₃ z).mul_const _)).neg
      change ‖divX (offTests γ (q k)) z * binaryDensity u z‖ ≤ C * |binaryDensity u z|
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (h₁ k z) (abs_nonneg _)
    have hl₂ : Tendsto (fun k => quad γ u (offTests γ (q k))) atTop (𝓝 (quad γ u Ψ)) := by
      refine tendsto_integral_of_dominated_convergence (fun z => C * |binaryDensity u z|)
        (fun k => ((weight_cont hg (hΘ (q k))).measurable.mul hbm).aestronglyMeasurable) (hb.abs.const_mul C)
        (fun k => ae_of_all _ fun z => ?_) (ae_of_all _ fun z => ?_)
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (h₂ k z) (abs_nonneg _)
      · exact ((tendsto_finsetSum _ fun i _ => (h₄ z i).pow 2).const_mul _).mul_const _
    refine le_of_tendsto' ((hl₁.const_mul 4).sub (hl₂.const_mul 2)) fun k => ?_
    refine (ENNReal.ofReal_le_iff_le_toReal hS).mp ?_
    exact le_iSup (fun k => ENNReal.ofReal (4 * ell u (offTests γ k) - 2 * quad γ u (offTests γ k))) (q k)
  · by_cases hD : productionL γ u = ⊤
    · rw [hD]
      exact le_top
    · exact ENNReal.ofReal_le_of_le_toReal (landau_tests hg hu (lt_top_iff_ne_top.mpr hD) (hΘ k))

/-- The supremum is measurable along each measurable family of densities. -/
theorem dual_meas {Y : Type*} [MeasurableSpace Y] {w : Y → Density} (hg : γ < 0)
    (hw : Measurable (Function.uncurry w)) : Measurable fun y => dualProduction γ (w y) := by
  obtain ⟨hΘ,_⟩ := Classical.choose_spec (countable_off γ)
  have hb : Measurable fun p : Y × Pair => binaryDensity (w p.1) p.2 := by
    have h₁ : Measurable fun p : Y × Pair => w p.1 (p.2.1 + (1/2:ℝ) • p.2.2) :=
      hw.comp (measurable_fst.prodMk (by fun_prop))
    have h₂ : Measurable fun p : Y × Pair => w p.1 (p.2.1 - (1/2:ℝ) • p.2.2) :=
      hw.comp (measurable_fst.prodMk (by fun_prop))
    exact h₁.mul h₂
  refine Measurable.iSup fun k => Measurable.ennreal_ofReal ?_
  have h₁ : Measurable fun y => ell (w y) (offTests γ k) := by
    have hm : Measurable fun p : Y × Pair => divX (offTests γ k) p.2 * binaryDensity (w p.1) p.2 :=
      ((divX_cont (hΘ k)).measurable.comp measurable_snd).mul hb
    exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable.neg
  have h₂ : Measurable fun y => quad γ (w y) (offTests γ k) := by
    have hm : Measurable fun p : Y × Pair =>
        (‖p.2.2‖ ^ (-γ) * ∑ i, offTests γ k i p.2 ^ 2) * binaryDensity (w p.1) p.2 :=
      ((weight_cont hg (hΘ k)).measurable.comp measurable_snd).mul hb
    exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  exact (h₁.const_mul 4).sub (h₂.const_mul 2)

theorem production_time (hg : γ < 0) (hf : EnergyBound f T) :
    AEMeasurable (productionL γ ∘ f) (volume.restrict (Ioc 0 T)) := by
  refine (dual_meas hg hf.2.1).aemeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact (production_dual hg (hf.2.2.1 t ⟨ht.1.le,ht.2⟩)).symm

/-- The Landau equation has the properties that the lemma on the good times uses. -/
theorem repairs_landau (hl : -4 ≤ γ) (hg : γ < 0) : Repairs (productionL γ) (pairingL γ) := by
  obtain ⟨a,rfl⟩ : ∃ a, γ = -a := ⟨-γ,by ring⟩
  have ha : 0 < a := by linarith
  have ha' : a ≤ 4 := by linarith
  have hgr (f : Path) (T : ℝ) (hf : EnergyBound f T) (hfin : total (productionL (-a) ∘ f) 0 T < ⊤) :
      ∀ᵐ τ ∂volume.restrict (Ioc 0 T), AngularGradient (f τ) (selected (f τ)) :=
    (ae_lt_top' (production_time hg hf) hfin.ne).mono fun _ h => gradient_of_finite h
  have hflow (f : Path) (τ : ℝ) (φ : Density) : pairingL (-a) φ (f τ) =
      2 * ∫ z, flowL (naturalL (-a) (selectedPath f)) φ (τ,z) := rfl
  refine ⟨fun f T hf hfin φ hφ => ?_,fun f T G hf hfin hG h0 hE hw => ?_⟩
  · obtain ⟨hr,_⟩ := landau_rough hf hfin (hgr f T hf hfin)
    exact (flow_int hr.meas (hr.arc ha ha' le_rfl le_rfl) hφ).integral_prod_left.const_mul 2
  · obtain ⟨hr,hx⟩ := landau_rough hf hfin (hgr f T hf hfin)
    refine good_entropiesL ha ha' hr hx (hgr f T hf hfin) (G := G) ?_ hG h0 hE
    intro s hsG t htG hs hst ht φ hφ
    rw [hw s hsG t htG hs hst ht φ hφ,integral_prod _ (flow_int hr.meas (hr.arc ha ha' hs ht) hφ),
      ← integral_const_mul]
    rfl

variable {f₀ : Density} {X : ℝ → Cloud} {E : ℝ}

/-- Lemma 11.2 for the Landau equation. -/
theorem good_times_landau (hl : -4 ≤ γ) (hg : γ < 0) (h0 : ProbState f₀)
    (hX : Measurable X) (h00 : (X 0 : Measure Vel) = densityLaw f₀)
    (hE : ∀ t ≥ 0, warmth (X t) ≤ ENNReal.ofReal E)
    (hac : ∀ᵐ t ∂volume.restrict (Ici 0), (X t : Measure Vel) ≪ volume)
    (hD : ∀ T > 0, (∫⁻ t in Ioc 0 T, productionL γ (dens (X t))) < ⊤)
    (hw : ∀ φ, IsTest φ → ∀ s t, 0 ≤ s → s < t →
      avg φ (X t) - avg φ (X s) = ∫ τ in Ioc s t, pairingL γ φ (dens (X τ))) :
    (∀ t ≥ 0, (X t : Measure Vel) ≪ volume) ∧ globalL γ f₀ (fun t => dens (X t)) := by
  obtain ⟨h₁,h₂,h₃⟩ := good_core (repairs_landau hl hg) h0 hX h00 hE hac hD hw
  refine ⟨h₁,h₂,fun T hT => ?_⟩
  obtain ⟨hbd,he,hfin,hev⟩ := h₃ T hT
  obtain ⟨M,hM⟩ := hbd.2.2.2
  exact landau_of_evolves hl hg hbd (fun t ht => tame_trivial (hbd.2.2.1 t ht) (hM t ht)) he
    (production_time hg hbd) hfin hev

end Kinetic.Kac
end
