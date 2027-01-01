module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.TurnDual
public import Kinetic.BoltzmannChain

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

/-- The scalar chain rule when the primitive is known only at good times. -/
theorem time_theta_on {s t c : ℝ} (hst : s < t) {u Z : ℝ → ℝ} {G : Set ℝ}
    (hG : ∀ᵐ r ∂volume.restrict (Icc s t), r ∈ G) (hs : s ∈ G) (ht : t ∈ G) (hc : 0 < c)
    (hp : ∀ r ∈ Icc s t, r ∈ G → c ≤ u r) (hi : IntegrableOn Z (Ioc s t))
    (h : ∀ r ∈ Icc s t, r ∈ G → u r - u s = ∫ x in Ioc s r, Z x) :
    (u t * Real.log (u t) - u t) - (u s * Real.log (u s) - u s) =
      ∫ r in Ioc s t, Real.log (u r) * Z r := by
  let w (r : ℝ) := u s + ∫ x in Ioc s r, Z x
  have he (r) (hr : r ∈ Icc s t) (hg : r ∈ G) : w r = u r := by
    simp only [w,← h r hr hg,add_sub_cancel]
  have hcw : ContinuousOn w (Icc s t) :=
    continuousOn_const.add (intervalIntegral.continuousOn_primitive ((integrableOn_Icc_iff_integrableOn_Ioc (μ := volume)).mpr hi))
  have hpos : EqOn w (fun r => max c (w r)) (Icc s t) := by
    refine Measure.eqOn_Icc_of_ae_eq volume hst.ne ?_ hcw (continuousOn_const.sup hcw)
    filter_upwards [hG,ae_restrict_mem measurableSet_Icc] with r hr hm
    rw [he r hm hr,max_eq_right (hp r hm hr)]
  have hle (r) (hr : r ∈ Icc s t) : 0 < w r := by
    rw [hpos hr]
    exact hc.trans_le (le_max_left _ _)
  have hws : w s = u s := he s ⟨le_rfl,hst.le⟩ hs
  have hwt : w t = u t := he t ⟨hst.le,le_rfl⟩ ht
  have hh := time_theta (u := w) (Z := Z) hst.le hle hi (fun r _ => by
    rw [hws]
    simp only [w,add_sub_cancel_left])
  rw [hws,hwt] at hh
  rw [hh]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hG,
    ae_restrict_mem measurableSet_Ioc] with r hr hm
  rw [he r (Ioc_subset_Icc_self hm) hr]

theorem good_entropy_derivative {T s t δ η : ℝ} {f : Path} {m : Density} {G : Set ℝ}
    (hf : EnergyBound f T) (hm : Admissible m) (hd : 0 < δ) (hd' : δ ≤ 1)
    (he : 0 < η) (hp : ∀ v, 0 < smooth δ m v)
    (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T) {Z : Path}
    (hG : ∀ᵐ r ∂volume.restrict (Icc s t), r ∈ G) (hsG : s ∈ G) (htG : t ∈ G)
    (hi : Integrable (Function.uncurry Z) ((volume.restrict (Ioc s t)).prod volume))
    (hl : Integrable (fun z : ℝ × Vel =>
      Real.log (perturbedDensity (f z.1) m δ η z.2) * Z z.1 z.2)
        ((volume.restrict (Ioc s t)).prod volume))
    (hZ : ∀ v, ∀ r ∈ Icc s t, r ∈ G →
      smooth δ (f r) v - smooth δ (f s) v = ∫ τ in Ioc s r, Z τ v) :
    regEntropy (f t) m δ η - regEntropy (f s) m δ η =
      ∫ τ in Ioc s t, ∫ v, Real.log (perturbedDensity (f τ) m δ η v) * Z τ v := by
  have ha (r) (hr : r ∈ Icc s t) := hf.2.2.1 r ⟨hs.trans hr.1,hr.2.trans ht⟩
  unfold regEntropy
  rw [← integral_sub (regEntropy_integrable hd hd' he.le (ha t ⟨hst.le,le_rfl⟩) hm)
      (regEntropy_integrable hd hd' he.le (ha s ⟨le_rfl,hst.le⟩) hm)]
  refine Eq.trans ?_ ((integral_prod_symm _ hl).symm.trans (integral_prod _ hl))
  apply integral_congr_ae
  filter_upwards [hi.prod_left_ae] with v hv
  let u := fun r => perturbedDensity (f r) m δ η v
  have hu (r) (hr : r ∈ Icc s t) (_ : r ∈ G) : η * smooth δ m v ≤ u r :=
    le_add_of_nonneg_left ((smooth_admissible (ha r hr) hd hd').2.1 v)
  refine time_theta_on (Z := fun r => Z r v) hst hG hsG htG (mul_pos he (hp v)) hu hv ?_
  intro r hr hg
  simp only [u, perturbedDensity, perturb, add_sub_add_right_eq_sub, hZ v r hr hg]

/-- A curve with its flux and finite action. Nothing is said about the equation. -/
structure Rough (a : ℝ) (b : ℝ → ℝ) (f : Path) (U : Flux) (T : ℝ) : Prop where
  bound : EnergyBound f T
  meas : Measurable (Function.uncurry U)
  act : total (fun t => actionB (power (-a) b) (f t) (U t) ^ (1/2 : ℝ)) 0 T < ⊤

theorem Rough.active {a T : ℝ} {b : ℝ → ℝ} {f : Path} {U : Flux} (hb : Angular b)
    (h : Rough a b f U T) : ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      (∫⁻ z, cost (power (-a) b) f U t z ∂collisionLaw) < ⊤ := by
  have hm : Measurable (actionPath (power (-a) b) f U) :=
    measurable_avg (measurable_cost hb h.bound.2.1 h.meas)
  have hm' : Measurable (fun t => actionPath (power (-a) b) f U t ^ (1/2:ℝ)) := hm.pow_const _
  have he := ae_lt_top hm' (μ := volume.restrict (Ioc 0 T)) h.act.ne
  filter_upwards [he] with t ht
  change ((∫⁻ z, cost (power (-a) b) f U t z ∂collisionLaw) / 4) ^ (1/2:ℝ) < ⊤ at ht
  apply lt_top_iff_ne_top.mpr
  intro hx
  rw [hx, ENNReal.top_div_of_ne_top (by norm_num), ENNReal.top_rpow_of_pos (by norm_num)] at ht
  exact lt_irrefl _ ht

theorem Rough.prepare {a T : ℝ} {b : ℝ → ℝ} {f : Path} {U : Flux}
    (hb : Angular b) (h : Rough a b f U T) :
    ∃ c V, Angular c ∧ ComparableAngular c ∧ Measurable (Function.uncurry V) ∧
      ∀ᵐ τ ∂volume.restrict (Ioc 0 T), preparedAt a b c f U V τ := by
  rcases hb.2.2 with hc | hc
  · exact ⟨b,U,hb,hc,h.meas,ae_of_all _ fun τ => ⟨le_rfl,le_rfl,fun _ _ hi => ⟨hi,rfl⟩⟩⟩
  have hfold : Angular (folded b) :=
    ⟨folded_meas hb.1, fun _ hθ => folded_nonneg hb hθ, Or.inl hc⟩
  refine ⟨folded b,mergeFlux U,hfold,hc,merge_measurable h.meas,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
  have hf := h.bound.2.2.1 τ ⟨hτ.1.le,hτ.2⟩
  have hc' := slice_measurable (measurable_cost (γ := -a) hb h.bound.2.1 h.meas) τ
  have hh := slice_measurable (measurable_heat (γ := -a) hb h.bound.2.1) τ
  refine ⟨?_,?_,?_⟩
  · exact (lintegral_mono_ae (impact_regular.mono fun _ hz =>
      folded_cost hb (-a) U hf hz)).trans_eq (lintegral_merge hc')
  · exact ((lintegral_congr_ae (impact_regular.mono fun _ hz =>
      folded_heat hb (-a) f τ hz)).trans (lintegral_merge hh)).le
  · intro J he hi
    rw [merge_pairing U τ he]
    exact integral_merge hi

namespace TurnSystem
variable {X : Type*} [MeasurableSpace X] {ν : Measure X} [SFinite ν]
    {a B T s t δ η : ℝ} (S : TurnSystem X ν a B)
    {f : Path} {U : Flux} {b : ℝ → ℝ} {G : Set ℝ}

theorem active_rough (hb : Angular b) (h : Rough a b f U T)
    (hw : S.compares f U b T) (hs : 0 ≤ s) (ht : t ≤ T) : S.active f s t := by
  apply ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc hs ht)
  filter_upwards [hw, h.active hb] with τ h₁ h₂
  exact h₁.1.trans_lt h₂

private theorem four_scale' (x y : ℝ≥0∞) :
    crossRoot x y = crossRoot (x/4) (y/4) * 4 := by
  unfold crossRoot
  rw [← root_scale, ENNReal.div_mul_cancel (by norm_num) (by norm_num)]

theorem dissipation_rough (hb : Angular b) (h : Rough a b f U T)
    (hw : S.compares f U b T) (hc : CrossFinite (power (-a) b) f U T)
    (hs : 0 ≤ s) (ht : t ≤ T) : S.budget f (S.D f) s t := by
  let g (τ) := crossRoot (actionPath (power (-a) b) f U τ) (productionB (power (-a) b) (f τ))
  have hg : Measurable g := ((measurable_avg
    (measurable_cost (γ := -a) hb h.bound.2.1 h.meas)).mul (measurable_avg
      (measurable_heat (γ := -a) hb h.bound.2.1))).pow_const _
  have hbound : (∫⁻ τ in Ioc (0:ℝ) T, g τ * 4) < ⊤ := by
    rw [lintegral_mul_const _ hg]
    exact ENNReal.mul_lt_top hc (by norm_num)
  unfold budget
  apply lt_of_le_of_lt _ hbound
  refine le_trans (lintegral_mono' (Measure.restrict_mono (Ioc_subset_Ioc hs ht)
    le_rfl) le_rfl) ?_
  apply lintegral_mono_ae
  filter_upwards [hw] with τ hx
  apply le_trans (ENNReal.rpow_le_rpow (mul_le_mul hx.1 hx.2 bot_le bot_le) (by norm_num : (0:ℝ) ≤ 1/2))
  exact (four_scale' _ _).le

theorem motion_rough (hb : Angular b) (h : Rough a b f U T)
    (hw : S.compares f U b T) (hs : 0 ≤ s) (ht : t ≤ T) : S.budget f S.Q s t := by
  let q := ∫⁻ r, ENNReal.ofReal ((S.ψ r)^2) ∂ν
  let g (τ) := actionPath (power (-a) b) f U τ ^ (1/2:ℝ)
  have hg : Measurable g := (measurable_avg
    (measurable_cost (γ := -a) hb h.bound.2.1 h.meas)).pow_const _
  have hq : (q/4) ^ (1/2:ℝ) < ⊤ :=
    ENNReal.rpow_lt_top_of_nonneg (by norm_num) (by
      rw [div_eq_mul_inv]
      exact (ENNReal.mul_lt_top S.moment (by norm_num)).ne)
  have hbound : (∫⁻ τ in Ioc (0:ℝ) T, g τ * ((q/4) ^ (1/2:ℝ) * 4)) < ⊤ := by
    rw [lintegral_mul_const _ hg]
    exact ENNReal.mul_lt_top h.act (ENNReal.mul_lt_top hq (by norm_num))
  unfold budget
  apply lt_of_le_of_lt _ hbound
  refine le_trans (lintegral_mono' (Measure.restrict_mono (Ioc_subset_Ioc hs ht)
    le_rfl) le_rfl) ?_
  apply lintegral_mono_ae
  filter_upwards [hw] with τ hx
  refine le_trans (ENNReal.rpow_le_rpow (mul_le_mul_of_nonneg_right hx.1 (bot_le : 0 ≤ q))
    (by norm_num : (0:ℝ) ≤ 1/2)) ?_
  change crossRoot _ q ≤ _
  rw [four_scale']
  unfold crossRoot
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1/2), mul_assoc]
  exact le_rfl

theorem weight_rough (ha : 0 < a) (hu : a ≤ 4) (hb : Angular b)
    (h : Rough a b f U T) (hw : S.compares f U b T)
    (hs : 0 ≤ s) (ht : t ≤ T) : Integrable S.W (testMeasure ν s t) :=
  S.flow_integrable ha hu h.bound hs ht (S.active_rough hb h hw hs ht)
    (S.motion_rough hb h hw hs ht)

/-- The tested equation for one pair of times. -/
def pairTested (S : TurnSystem X ν a B) (f : Path) (s t : ℝ) : Prop := ∀ φ, IsTest φ →
  (∫ v, φ v * (f t v - f s v)) = (∫ p, S.testFlow φ p ∂testMeasure ν s t) / 4

theorem pair_test_limit (hfs : Admissible (f s)) (hft : Admissible (f t)) (h : S.pairTested f s t)
    (hw : Integrable S.W (testMeasure ν s t))
    {g : Density} (hg : boundedTestLimit g) (hm : Measurable g) :
    Integrable (S.testFlow g) (testMeasure ν s t) ∧
    (∫ v, g v * (f t v - f s v)) = (∫ p, S.testFlow g p ∂testMeasure ν s t) / 4 := by
  obtain ⟨φ,hφ,hl,M,hM,hv,h₁,h₂⟩ := hg
  have hF : Integrable (fun v => f t v - f s v) := hft.2.2.1.sub hfs.2.2.1
  have hφm (n) := (hφ n).1.continuous.measurable
  have hleft : Tendsto (fun n => ∫ v, φ n v * (f t v - f s v)) atTop
      (𝓝 (∫ v, g v * (f t v - f s v))) := by
    refine tendsto_integral_of_dominated_convergence (fun v => M * ‖f t v - f s v‖)
      (fun n => ((hφm n).aestronglyMeasurable.mul hF.aestronglyMeasurable))
      (hF.norm.const_mul _) ?_ (ae_of_all _ fun v => (hl v).mul_const _)
    intro n
    filter_upwards with v
    rw [norm_mul, Real.norm_eq_abs (φ n v)]
    exact mul_le_mul_of_nonneg_right (hv n v) (norm_nonneg _)
  have hb (n) := S.test_bound (hφ n).1 hM (h₁ n) (h₂ n)
  have hp (p) : Tendsto (fun n => S.testFlow (φ n) p) atTop (𝓝 (S.testFlow g p)) :=
    (testDifference_tendsto hl (S.R p.1.2) p.2).const_mul (S.U p.1 p.2)
  have hright := tendsto_integral_of_dominated_convergence (fun p => M * ‖S.W p‖)
    (fun n => (S.flow_measurable (hφm n)).aestronglyMeasurable)
    (hw.norm.const_mul _) (fun n => ae_of_all _ (hb n)) (ae_of_all _ hp)
  exact ⟨(hw.norm.const_mul M).mono' (S.flow_measurable hm).aestronglyMeasurable
    (ae_of_all _ fun p => le_of_tendsto' (hp p).norm (fun n => hb n p)),
    tendsto_nhds_unique (hleft.congr' (Eventually.of_forall
      (fun n => h _ (hφ n)))) (hright.div_const 4)⟩

theorem pair_mass (hfs : Admissible (f s)) (hft : Admissible (f t)) (h : S.pairTested f s t)
    (hw : Integrable S.W (testMeasure ν s t)) : mass (f t) = mass (f s) := by
  have hh := (S.pair_test_limit hfs hft h hw const_test measurable_const).2
  simp only [testFlow, testDifference, pairTest, sub_self, mul_zero, integral_zero, zero_div,
    one_mul, integral_sub hft.2.2.1 hfs.2.2.1, sub_eq_zero] at hh
  exact hh

theorem pair_increment (hfs : Admissible (f s)) (hft : Admissible (f t)) (h : S.pairTested f s t)
    (hw : Integrable S.W (testMeasure ν s t)) (hd : 0 < δ) (v : Vel) :
    smooth δ (f t) v - smooth δ (f s) v = ∫ τ in Ioc s t, S.Z δ τ v := by
  have hm : Measurable (gaussianTest δ v) := by unfold gaussianTest gVel; fun_prop
  obtain ⟨hi,he⟩ := S.pair_test_limit hfs hft h hw (gaussian_test hd v) hm
  unfold testMeasure at hi he
  rw [integral_prod _ hi, integral_prod _ hi.integral_prod_left] at he
  unfold Z smooth
  rw [← integral_sub (smooth_point_integrable hft.2.2.1 hd v) (smooth_point_integrable hfs.2.2.1 hd v),
    integral_div]
  simp only [gaussianTest,mul_sub] at he
  exact he

/-- The tested equation for good times. -/
def onGood (S : TurnSystem X ν a B) (f : Path) (G : Set ℝ) (T : ℝ) : Prop :=
  ∀ s ∈ G, ∀ t ∈ G, 0 ≤ s → s < t → t ≤ T → S.pairTested f s t

theorem good_entropy_identity (ha : 0 < a) (hu : a ≤ 4) (hb : Angular b)
    (h : Rough a b f U T) (hw : S.compares f U b T)
    (hc : S.onGood f G T) (hG : ∀ᵐ r ∂volume.restrict (Icc 0 T), r ∈ G)
    (hd : 0 < δ) (hd' : δ ≤ 1)
    (he : 0 < η) (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T) (hsG : s ∈ G) (htG : t ∈ G) :
    regEntropy (f t) heavyTail δ η - regEntropy (f s) heavyTail δ η =
      (∫ τ in Ioc s t, ∫ r, S.adjoint δ (logProfile f δ η) (τ,r) ∂ν) / 4 := by
  have hg := gaussian_weighted_test hd hd'
  have hi := S.weight_rough ha hu hb h hw hs ht
  obtain ⟨C,_,hC⟩ := uniform_log_bound h.bound hd hd' he
  have hj := S.integrable_against hg hi (logProfile_meas h.bound.2.1 δ η) (C := C)
    (fun τ hτ => hC _ ⟨hs.trans hτ.1.le,hτ.2.trans ht⟩)
  obtain ⟨hl,eq⟩ := S.integral_against hj
  have hadm (r) (h₀ : 0 ≤ r) (h₁ : r ≤ T) := h.bound.2.2.1 r ⟨h₀,h₁⟩
  refine (good_entropy_derivative h.bound heavyTail_admissible hd hd' he (smooth_floor_pos hd)
    hs hst ht (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc hs ht) hG) hsG htG
    (S.Z_integrable hg hi) hl (fun v r hr hrG => ?_)).trans eq
  rcases hr.1.eq_or_lt with hx|hx
  · subst r
    simp
  exact S.pair_increment (hadm s hs (hst.le.trans ht)) (hadm r (hs.trans hr.1) (hr.2.trans ht))
    (hc s hsG r hrG hs hx (hr.2.trans ht))
    (S.weight_rough ha hu hb h hw hs (hr.2.trans ht)) hd v

theorem dual_rough (ha : 0 < a) (hu : a ≤ 4) (hb : Angular b)
    (h : Rough a b f U T) (hw : S.compares f U b T)
    (hd : 0 < δ) (hd' : δ ≤ 1) : S.dual f T δ := by
  intro η he _
  obtain ⟨C,hC,hl⟩ := uniform_log_bound h.bound hd hd' he
  have hi := S.weight_rough ha hu hb h hw (s := 0) (t := T) le_rfl le_rfl
  have hj := S.integrable_against (gaussian_weighted_test hd hd') hi
    (logProfile_meas h.bound.2.1 δ η) (C := C) (fun τ hτ => hl τ ⟨hτ.1.le,hτ.2⟩)
  unfold testMeasure at hj
  have hk := hj.integral_prod_left.prod_right_ae
  have hfin := mixed_root_cases (μ := volume.restrict (Ioc 0 T)) (ν := ν)
    (S.measurable_costs h.bound.2.1).1 S.measurable_Q (S.active_rough hb h hw le_rfl le_rfl)
    (S.motion_rough hb h hw le_rfl le_rfl)
  filter_upwards [hk,hfin,Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem measurableSet_Ioc)] with x hx hf ht
  have hτ : x.1 ∈ Icc 0 T := ⟨ht.1.le,ht.2⟩
  exact positive_test_duality (S.weight x.2) ha hu hd hd' he (S.nonneg x.2)
    (h.bound.2.2.1 _ hτ) (S.move x.2) (family_slice S.measU x) hf.1 hC (hl _ hτ) hx

/-- Lemma 3.4 between two good times. -/
theorem good_fixed (ha : 0 < a) (hu : a ≤ 4) (hb : Angular b)
    (h : Rough a b f U T) (hw : S.compares f U b T)
    (hc : S.onGood f G T) (hG : ∀ᵐ r ∂volume.restrict (Icc 0 T), r ∈ G)
    (hd : 0 < δ) (hd' : δ ≤ 1)
    (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T) (hsG : s ∈ G) (htG : t ∈ G) :
    entropy (smooth δ (f t)) - entropy (smooth δ (f s)) =
      (∫ τ in Ioc s t, ∫ r, S.J f δ (τ,r) ∂ν) / 4 := by
  have hfs := h.bound.2.2.1 s ⟨hs,hst.le.trans ht⟩
  have hft := h.bound.2.2.1 t ⟨hs.trans hst.le,ht⟩
  have hη (η : ℝ) (he : 0 < η) (he' : η ≤ 1) :
      regEntropy (f t) heavyTail δ η - regEntropy (f s) heavyTail δ η =
      (∫ τ in Ioc s t, ∫ r, S.P f heavyTail δ η (τ,r) ∂ν) / 4 := by
    rw [S.good_entropy_identity ha hu hb h hw hc hG hd hd' he hs hst ht hsG htG]
    congr 1
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc hs ht)
      (Measure.ae_ae_of_ae_prod (S.dual_rough ha hu hb h hw hd hd' η he he'))] with τ hτ
    exact integral_congr_ae hτ
  have hl := S.eta_limit ha hu h.bound hs ht (S.active_rough hb h hw hs ht)
    (S.motion_rough hb h hw hs ht) hd hd' heavyTail_admissible (smooth_floor_pos hd) reciprocalWidth_pos
    reciprocalWidth_le reciprocalWidth_limit
  have h₁ := regEntropy_tendsto hd hd' hft heavyTail_admissible
  have h₂ := regEntropy_tendsto hd hd' hfs heavyTail_admissible
  have e := tendsto_nhds_unique ((h₁.sub h₂).congr' (Eventually.of_forall
    (fun n => hη _ (reciprocalWidth_pos n) (reciprocalWidth_le n)))) (hl.div_const 4)
  rw [S.pair_mass hfs hft (hc s hsG t htG hs hst ht) (S.weight_rough ha hu hb h hw hs ht),
    sub_sub_sub_cancel_right] at e
  exact e

theorem width_integrable (ha : 0 < a) (hu : a ≤ 4) (hf : EnergyBound f T)
    (hs : 0 ≤ s) (ht : t ≤ T) (hA : S.active f s t) (hc : S.budget f (S.D f) s t) :
    Integrable (S.L f) ((volume.restrict (Ioc s t)).prod ν) := by
  have hB : 0 ≤ preservationConstant B := by unfold preservationConstant; positivity
  obtain ⟨h₁,h₂⟩ := S.measurable_costs hf.2.1
  have hm := mixed_work_limit (μ := volume.restrict (Ioc s t)) (ν := ν)
    (J := fun n => S.J f (reciprocalWidth n)) (j := S.L f)
    h₁ h₂ hA hc (mul_nonneg (actionConstant_nonneg B) hB)
    (fun n => S.measurable_J hf.2.1 (reciprocalWidth_pos n))
  suffices h : ∀ᵐ z ∂(volume.restrict (Ioc s t)).prod ν, S.A f z < ⊤ →
      (S.A f z = 0 ∨ S.D f z < ⊤) →
      (∀ n, |S.J f (reciprocalWidth n) z|^2 ≤ actionConstant B * preservationConstant B *
        (S.A f z).toReal * (S.D f z).toReal) ∧
      Tendsto (fun n => S.J f (reciprocalWidth n) z) atTop (𝓝 (S.L f z)) from (hm h).2.1
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem measurableSet_Ioc)] with z hz
  have hf' := hf.2.2.1 z.1 ⟨hs.trans hz.1.le,hz.2.trans ht⟩
  intro HA HD
  exact width_work_result (S.weight z.2) ha hu (binary_integrable hf'.2.2.1)
    (binary_measurable hf'.1) (binary_nonneg hf'.2.1) (binary_even _)
    (family_slice S.measU z) HA HD reciprocalWidth_pos reciprocalWidth_limit

/-- The entropy at the good times is finite and bounded, if it is finite at the time zero. -/
theorem good_entropies (ha : 0 < a) (hu : a ≤ 4) (hb : Angular b)
    (h : Rough a b f U T) (hx : CrossFinite (power (-a) b) f U T) (hw : S.compares f U b T)
    (hc : S.onGood f G T) (hG : ∀ᵐ r ∂volume.restrict (Icc 0 T), r ∈ G)
    (h0 : 0 ∈ G) (hE : EntropyFinite (f 0)) :
    ∃ C, ∀ t ∈ G, 0 ≤ t → t ≤ T → EntropyFinite (f t) ∧ entropy (f t) ≤ C := by
  have hT : 0 ≤ T := h.bound.1.le
  have hL := S.width_integrable ha hu h.bound (s := 0) (t := T) le_rfl le_rfl
    (S.active_rough hb h hw le_rfl le_rfl) (S.dissipation_rough hb h hw hx le_rfl le_rfl)
  let C := ∫ p, |S.L f p| ∂(volume.restrict (Ioc 0 T)).prod ν
  have hC : 0 ≤ C := integral_nonneg fun _ => abs_nonneg _
  refine ⟨entropy (f 0) + C/4,fun t htG ht0 ht => ?_⟩
  rcases ht0.eq_or_lt with hz|hz
  · subst t
    exact ⟨hE,by linarith⟩
  have h₀ := (recover_entropy (h.bound.2.2.1 0 ⟨le_rfl,hT⟩)
    reciprocalWidth_pos reciprocalWidth_le reciprocalWidth_limit).1 hE
  have hl := S.width_limit ha hu h.bound le_rfl ht (S.active_rough hb h hw le_rfl ht)
    (S.dissipation_rough hb h hw hx le_rfl ht) reciprocalWidth_pos reciprocalWidth_limit
  have he : Tendsto (fun n => entropy (smooth (reciprocalWidth n) (f t))) atTop
      (𝓝 (entropy (f 0) + (∫ τ in Ioc 0 t, ∫ r, S.L f (τ,r) ∂ν) / 4)) := by
    refine (h₀.add (hl.div_const 4)).congr fun n => ?_
    rw [← S.good_fixed ha hu hb h hw hc hG (reciprocalWidth_pos n) (reciprocalWidth_le n)
      le_rfl hz ht h0 htG]
    ring
  have hr := recover_entropy (h.bound.2.2.1 t ⟨ht0,ht⟩)
    reciprocalWidth_pos reciprocalWidth_le reciprocalWidth_limit
  have hfin : EntropyFinite (f t) := by
    by_contra hn
    exact not_tendsto_nhds_of_tendsto_atTop (hr.2 hn) _ he
  refine ⟨hfin,?_⟩
  rw [tendsto_nhds_unique (hr.1 hfin) he]
  have hmono : (volume.restrict (Ioc 0 t)).prod ν ≤ (volume.restrict (Ioc 0 T)).prod ν :=
    Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc le_rfl ht) le_rfl) le_rfl
  have hLt := hL.mono_measure hmono
  have hle : (∫ τ in Ioc 0 t, ∫ r, S.L f (τ,r) ∂ν) ≤ C := by
    rw [← integral_prod _ hLt]
    refine (integral_mono hLt hLt.abs fun p => le_abs_self _).trans ?_
    exact integral_mono_measure hmono (ae_of_all _ fun _ => abs_nonneg _) hL.abs
  linarith

end TurnSystem

end Kinetic
end
