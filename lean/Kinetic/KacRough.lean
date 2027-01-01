module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacEnt

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac

section
variable {g : Density} (hg : Admissible g) (h1 : mass g = 1) (hp : ∀ v, 0 < g v) {μ : Cloud} (hr : rough g μ < ⊤)

theorem densityLaw_integral {f : Density} (hf : Measurable f) (h0 : ∀ v, 0 ≤ f v) (F : Density) :
    (∫ v, F v ∂densityLaw f) = ∫ v, F v * f v := by
  rw [densityLaw,integral_withDensity_eq_integral_toReal_smul hf.ennreal_ofReal
    (ae_of_all _ fun V => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  simp only [ENNReal.toReal_ofReal (h0 v),smul_eq_mul]
  ring

include hg hr in
/-- The dual bound for one function of the family. -/
theorem bump_bound (j : ℕ) : gain g (bumps j) μ ≤ (rough g μ).toReal := by
  have h : ENNReal.ofReal (gain g (bumps j) μ) ≤ rough g μ := le_iSup (fun j => ENNReal.ofReal (gain g (bumps j) μ)) j
  rw [← ENNReal.ofReal_toReal hr.ne] at h
  exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp h

include hg h1 hp in
/-- The dual functional is continuous for the convergence in the mean with a common bound. -/
theorem gain_near {φ ψ : Density} (hφ : Measurable φ) (hψ : Measurable ψ) {c : ℝ} (hc : ∀ v, |φ v| ≤ c)
    (hc' : ∀ v, |ψ v| ≤ c) : |gain g φ μ - gain g ψ μ| ≤
      (1 + Real.exp c) * ∫ v, |φ v - ψ v| ∂((μ : Measure Vel) + densityLaw g) := by
  have := densityLaw_prob hg h1
  have i₁ : Integrable (fun v => |φ v - ψ v|) (μ : Measure Vel) :=
    (Integrable.of_bound (hφ.sub hψ).aestronglyMeasurable (c+c) (ae_of_all _ fun v => (norm_sub_le _ _).trans (add_le_add (hc v) (hc' v)))).abs
  have i₂ : Integrable (fun v => |φ v - ψ v|) (densityLaw g) :=
    (Integrable.of_bound (hφ.sub hψ).aestronglyMeasurable (c+c) (ae_of_all _ fun v => (norm_sub_le _ _).trans (add_le_add (hc v) (hc' v)))).abs
  rw [integral_add_measure i₁ i₂]
  have a₁ : |avg φ μ - avg ψ μ| ≤ ∫ v, |φ v - ψ v| ∂(μ : Measure Vel) := by
    unfold avg
    rw [← integral_sub (Integrable.of_bound hφ.aestronglyMeasurable c (ae_of_all _ hc))
      (Integrable.of_bound hψ.aestronglyMeasurable c (ae_of_all _ hc'))]
    exact abs_integral_le_integral_abs
  have hexp (v) : |Real.exp (φ v) - Real.exp (ψ v)| ≤ Real.exp c * |φ v - ψ v| := by
    have key (a b : ℝ) (hb : b ≤ c) : Real.exp b - Real.exp a ≤ Real.exp c * |b - a| := by
      have h₁ := Real.add_one_le_exp (a - b)
      have h₂ : Real.exp a = Real.exp b * Real.exp (a-b) := by rw [← Real.exp_add]; ring_nf
      have h₃ : Real.exp b - Real.exp a ≤ Real.exp b * (b - a) := by
        rw [h₂]; nlinarith [Real.exp_pos b]
      refine h₃.trans ((mul_le_mul_of_nonneg_left (le_abs_self _) (Real.exp_pos _).le).trans ?_)
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hb) (abs_nonneg _)
    refine abs_le.mpr ⟨?_,?_⟩
    · have := key (φ v) (ψ v) (abs_le.mp (hc' v)).2
      rw [abs_sub_comm] at this; linarith
    · exact key (ψ v) (φ v) (abs_le.mp (hc v)).2
  have a₂ : |(∫ v, (Real.exp (φ v) - 1) * g v) - ∫ v, (Real.exp (ψ v) - 1) * g v| ≤
      Real.exp c * ∫ v, |φ v - ψ v| ∂densityLaw g := by
    rw [← integral_sub (exp_int hg.2.2.1 hφ hc) (exp_int hg.2.2.1 hψ hc'),
      densityLaw_integral hg.1 (fun v => (hp v).le) (fun v => |φ v - ψ v|),← integral_const_mul]
    have hi : Integrable (fun v => Real.exp c * (|φ v - ψ v| * g v)) :=
      (hg.2.2.1.bdd_mul (c := c+c) ((hφ.sub hψ).abs.aestronglyMeasurable) (ae_of_all _ fun v => by
        rw [Real.norm_eq_abs,abs_abs]
        have h₁ := abs_le.mp (hc v)
        have h₂ := abs_le.mp (hc' v)
        have h₃ : |φ v - ψ v| ≤ c+c := abs_le.mpr ⟨by linarith,by linarith⟩
        exact h₃)).const_mul _
    refine norm_integral_le_of_norm_le (f := fun v => (Real.exp (φ v) - 1) * g v - (Real.exp (ψ v) - 1) * g v)
      hi (ae_of_all _ fun v => ?_)
    rw [← sub_mul,norm_mul,Real.norm_of_nonneg (hp v).le,← mul_assoc]
    refine mul_le_mul_of_nonneg_right (le_trans (le_of_eq ?_) (hexp v)) (hp v).le
    rw [Real.norm_eq_abs]; congr 1; ring
  have n₁ : 0 ≤ ∫ v, |φ v - ψ v| ∂(μ : Measure Vel) := integral_nonneg fun v => abs_nonneg _
  have n₂ : 0 ≤ ∫ v, |φ v - ψ v| ∂densityLaw g := integral_nonneg fun v => abs_nonneg _
  have hE := Real.exp_pos c
  unfold gain
  have b₁ := abs_le.mp a₁
  have b₂ := abs_le.mp a₂
  have c₁ := mul_nonneg hE.le n₁
  exact abs_le.mpr ⟨by linarith,by linarith⟩

include hg h1 hp hr in
/-- The dual bound holds for all bounded measurable functions. -/
theorem all_bound {φ : Density} (hφ : Measurable φ) {c : ℝ} (hc : ∀ v, |φ v| ≤ c) :
    gain g φ μ ≤ (rough g μ).toReal := by
  have := densityLaw_prob hg h1
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc 0)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let A := 1 + Real.exp (c+1)
  have hA : 0 < A := by simp only [A]; positivity
  let δ := min 1 (ε/(4*A))
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  obtain ⟨w,hwc,hw,hwC,_⟩ := (Integrable.of_bound (μ := (μ : Measure Vel) + densityLaw g) hφ.aestronglyMeasurable c
    (ae_of_all _ hc)).exists_hasCompactSupport_integral_sub_le hδ
  let H (v : Vel) := max (-c) (min c (w v))
  have hHc : Continuous H := continuous_const.max (continuous_const.min hwC)
  have hHs : HasCompactSupport H := hwc.comp_left (g := fun x => max (-c) (min c x)) (by
    rw [min_eq_right hc0,max_eq_right (by linarith)])
  have hHb (v) : |H v| ≤ c := abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
  have hnear (p) : |φ p - H p| ≤ |φ p - w p| := by
    have hg := abs_le.mp (hc p)
    simp only [H]
    rcases le_total (w p) c with h₁ | h₁
    · rw [min_eq_right h₁]
      rcases le_total (-c) (w p) with h₂ | h₂
      · rw [max_eq_right h₂]
      · rw [max_eq_left h₂,abs_of_nonneg (by linarith),abs_of_nonneg (by linarith)]; linarith
    · rw [min_eq_left h₁,max_eq_right (by linarith),abs_of_nonpos (by linarith),abs_of_nonpos (by linarith)]; linarith
  obtain ⟨j,hj⟩ := bumps_near hHc hHs hδ
  have hjb (v) : |bumps j v| ≤ c+1 := by
    have h₁ := abs_le.mp (hj v)
    have h₂ := abs_le.mp (hHb v)
    have : δ ≤ 1 := min_le_left _ _
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have e₁ := gain_near hg h1 hp (μ := μ) hφ (bumps_cont j).measurable (fun v => (hc v).trans (by linarith)) hjb
  have e₂ : (∫ v, |φ v - bumps j v| ∂((μ : Measure Vel) + densityLaw g)) ≤ 3*δ := by
    have iφ : Integrable φ ((μ : Measure Vel) + densityLaw g) := Integrable.of_bound hφ.aestronglyMeasurable c (ae_of_all _ hc)
    have hle := integral_mono_of_nonneg (μ := (μ : Measure Vel) + densityLaw g) (ae_of_all _ fun v => abs_nonneg (φ v - bumps j v))
      (g := fun v => |φ v - w v| + δ) ((iφ.sub (hwC.integrable_of_hasCompactSupport hwc)).abs.add (integrable_const _))
      (ae_of_all _ fun v => by
        have h₁ := abs_sub_le (φ v) (H v) (bumps j v)
        have h₂ := hj v
        rw [abs_sub_comm] at h₂
        change |φ v - bumps j v| ≤ |φ v - w v| + δ
        linarith [hnear v])
    refine hle.trans ?_
    have hsplit : (∫ v, (|φ v - w v| + δ) ∂((μ : Measure Vel) + densityLaw g)) =
        (∫ v, |φ v - w v| ∂((μ : Measure Vel) + densityLaw g)) + ∫ _ : Vel, δ ∂((μ : Measure Vel) + densityLaw g) :=
      integral_add ((iφ.sub (hwC.integrable_of_hasCompactSupport hwc)).abs) (integrable_const _)
    rw [hsplit]
    have : (∫ _ : Vel, δ ∂((μ : Measure Vel) + densityLaw g)) = 2*δ := by
      rw [integral_add_measure (integrable_const _) (integrable_const _)]
      simp; ring
    rw [this]
    have hw' : (∫ v, |φ v - w v| ∂((μ : Measure Vel) + densityLaw g)) ≤ δ := hw
    linarith
  have e₃ := bump_bound hg hr j
  have e₄ : A * (3*δ) ≤ ε := by
    have : δ ≤ ε/(4*A) := min_le_right _ _
    have h' : A * (ε/(4*A)) = ε/4 := by field_simp
    nlinarith
  have e₅ := (abs_le.mp e₁).2
  have e₆ := mul_le_mul_of_nonneg_left e₂ hA.le
  change _ ≤ A * _ at e₅
  linarith

include hg h1 hp hr in
theorem rough_ac : (μ : Measure Vel) ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
  by_contra hne
  let x := (μ : Measure Vel).real A
  have hx : 0 < x := ENNReal.toReal_pos hne (measure_ne_top _ _)
  obtain ⟨l,hl⟩ := exists_nat_gt ((rough g μ).toReal / x)
  rw [div_lt_iff₀ hx] at hl
  have hb := all_bound hg h1 hp hr (φ := A.indicator fun _ => (l:ℝ)) (measurable_const.indicator hA) (c := l) (fun v => by
    by_cases hv : v ∈ A
    · rw [indicator_of_mem hv,abs_of_nonneg (Nat.cast_nonneg l)]
    · rw [indicator_of_notMem hv,abs_zero]; exact Nat.cast_nonneg l)
  have e₁ : avg (A.indicator fun _ => (l:ℝ)) μ = l * x := by
    unfold avg
    rw [integral_indicator hA,integral_const,smul_eq_mul,mul_comm,measureReal_restrict_apply_univ]
  have e₂ : (∫ v, (Real.exp (A.indicator (fun _ => (l:ℝ)) v) - 1) * g v) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp h0] with v hv
    rw [indicator_of_notMem hv]; simp
  rw [gain,e₁,e₂,sub_zero] at hb
  linarith

/-- The logarithm of the quotient, kept between two bounds. -/
def clipLog (m : ℕ) (x y : ℝ) : ℝ := if x = 0 then -(m:ℝ) else max (-(m:ℝ)) (min m (Real.log (x/y)))

theorem clipLog_bdd (m : ℕ) (x y : ℝ) : |clipLog m x y| ≤ m := by
  have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m
  unfold clipLog
  split_ifs
  · rw [abs_neg,abs_of_nonneg hm]
  · exact abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

theorem clipLog_meas (m : ℕ) : Measurable (fun p : ℝ × ℝ => clipLog m p.1 p.2) :=
  Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const) measurable_const
    (measurable_const.max (measurable_const.min (measurable_fst.div measurable_snd).log))

theorem clip_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (m : ℕ) :
    0 ≤ clipLog m x y * x - (Real.exp (clipLog m x y) - 1) * y := by
  have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m
  rcases hx.eq_or_lt with h | h
  · subst h
    have : Real.exp (-(m:ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rw [clipLog,if_pos rfl]
    nlinarith
  · let r := x/y
    have hr : 0 < r := div_pos h hy
    have key (t : ℝ) (ht : (0 ≤ t ∧ t ≤ Real.log r) ∨ (Real.log r ≤ t ∧ t ≤ 0)) : 0 ≤ t * r - (Real.exp t - 1) := by
      have h₁ : Real.exp (-t) ≥ 1 - t := by linarith [Real.add_one_le_exp (-t)]
      have he := Real.exp_pos t
      have h₂ : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
      have h₃ : Real.exp t * t - (Real.exp t - 1) ≥ 0 := by nlinarith
      rcases ht with ⟨a,b⟩ | ⟨a,b⟩
      · have : Real.exp t ≤ r := by rw [← Real.exp_log hr]; exact Real.exp_le_exp.mpr b
        nlinarith
      · have : r ≤ Real.exp t := by rw [← Real.exp_log hr]; exact Real.exp_le_exp.mpr a
        nlinarith
    have hk := key (clipLog m x y) (by
      rw [clipLog,if_neg h.ne']
      change (0 ≤ max (-(m:ℝ)) (min m (Real.log r)) ∧ _) ∨ _
      rcases le_total 0 (Real.log r) with h₁ | h₁
      · left
        have h₂ : 0 ≤ min (m:ℝ) (Real.log r) := le_min hm h₁
        rw [max_eq_right (by linarith)]
        exact ⟨h₂,min_le_right _ _⟩
      · right
        rw [min_eq_right (by linarith)]
        exact ⟨le_max_right _ _,max_le (by linarith) h₁⟩)
    have := mul_nonneg hk hy.le
    have e : (clipLog m x y * r - (Real.exp (clipLog m x y) - 1)) * y = clipLog m x y * x - (Real.exp (clipLog m x y) - 1) * y := by
      simp only [r]; field_simp
    rwa [e] at this

theorem clip_limit {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    Tendsto (fun m : ℕ => ENNReal.ofReal (clipLog m x y * x - (Real.exp (clipLog m x y) - 1) * y)) atTop
      (𝓝 (relativePoint x y)) := by
  rw [relativePoint,if_neg hy.ne']
  refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
  rcases hx.eq_or_lt with h | h
  · subst h
    simp only [clipLog,if_pos,mul_zero,zero_sub,zero_div,InformationTheory.klFun_zero,mul_one]
    have h₁ : Tendsto (fun m : ℕ => Real.exp (-(m:ℝ))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
    have h₂ := ((h₁.sub_const 1).mul_const y).neg
    simpa using h₂
  · refine tendsto_const_nhds.congr' ?_
    obtain ⟨N,hN⟩ := exists_nat_ge |Real.log (x/y)|
    filter_upwards [eventually_ge_atTop N] with m hm
    have hm' : |Real.log (x/y)| ≤ m := hN.trans (by exact_mod_cast hm)
    have e : clipLog m x y = Real.log (x/y) := by
      rw [clipLog,if_neg h.ne',min_eq_right (abs_le.mp hm').2,max_eq_right (abs_le.mp hm').1]
    rw [e,Real.exp_log (div_pos h hy),InformationTheory.klFun]
    field_simp
    ring

include hg h1 hp hr in
/-- A finite dual entropy is the relative entropy of a density. -/
theorem rough_density : (∫⁻ v, relativePoint (dens μ v) (g v)) ≤ rough g μ := by
  have hac := rough_ac hg h1 hp hr
  let φ (m : ℕ) (v : Vel) := clipLog m (dens μ v) (g v)
  have hφ (m) : Measurable (φ m) := (clipLog_meas m).comp ((dens_one μ).prodMk hg.1)
  let T (m : ℕ) (v : Vel) := φ m v * dens μ v - (Real.exp (φ m v) - 1) * g v
  have hT0 (m v) : 0 ≤ T m v := clip_nonneg (dens_nn μ v) (hp v) m
  have hTm (m) : Measurable (T m) := ((hφ m).mul (dens_one μ)).sub (((hφ m).exp.sub_const 1).mul hg.1)
  have hdi : Integrable (dens μ) := by
    refine ⟨(dens_one μ).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (dens_nn μ))]
    have := dens_lintegral hac (F := fun _ => 1) measurable_const
    simp only [one_mul,lintegral_const,measure_univ] at this
    rw [← this]; exact ENNReal.one_lt_top
  have hone (m) : (∫⁻ v, ENNReal.ofReal (T m v)) ≤ rough g μ := by
    have i₁ : Integrable (fun v => φ m v * dens μ v) :=
      hdi.bdd_mul (c := m) (hφ m).aestronglyMeasurable (ae_of_all _ fun v => clipLog_bdd m _ _)
    have i₂ := exp_int hg.2.2.1 (hφ m) (fun v => clipLog_bdd m _ _)
    have i₃ : Integrable (T m) := i₁.sub i₂
    rw [← ofReal_integral_eq_lintegral_ofReal i₃ (ae_of_all _ (hT0 m)),← ENNReal.ofReal_toReal hr.ne]
    refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) (all_bound hg h1 hp hr (hφ m) (fun v => clipLog_bdd m _ _)))
    rw [gain,avg_dens hac]
    exact integral_sub i₁ i₂
  calc (∫⁻ v, relativePoint (dens μ v) (g v)) = ∫⁻ v, liminf (fun m => ENNReal.ofReal (T m v)) atTop :=
        lintegral_congr fun v => (clip_limit (dens_nn μ v) (hp v)).liminf_eq.symm
    _ ≤ liminf (fun m => ∫⁻ v, ENNReal.ofReal (T m v)) atTop := lintegral_liminf_le fun m => (hTm m).ennreal_ofReal
    _ ≤ liminf (fun _ : ℕ => rough g μ) atTop := liminf_le_liminf (Eventually.of_forall hone)
    _ = _ := liminf_const _
end

end Kinetic.Kac
end
