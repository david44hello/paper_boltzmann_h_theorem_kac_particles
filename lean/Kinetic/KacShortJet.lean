module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Comparison
public import Kinetic.GrowMol

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Short
open Kinetic.Unique

/-- Bounds for a function and for its first and second increments. -/
structure Round (K : ℝ) (f : Density) : Prop where
  bdd : ∀ v, |f v| ≤ K
  lip : ∀ v h, |f (v+h) - f v| ≤ K * ‖h‖
  bend : ∀ v h, |f (v+h) + f (v-h) - 2 * f v| ≤ K * ‖h‖^2

variable {K : ℝ} {f : Density}

theorem Round.nn (h : Round K f) : 0 ≤ K := (abs_nonneg _).trans (h.bdd 0)

/-- Mixed second increments. -/
theorem Round.mixed (h : Round K f) (v a b : Vel) :
    |f (v+a+b) - f (v+a) - f (v+b) + f v| ≤ K/2 * (‖a‖^2 + ‖b‖^2) := by
  have h₁ := h.bend (v + (1/2:ℝ) • (a+b)) ((1/2:ℝ) • (a+b))
  have h₂ := h.bend (v + (1/2:ℝ) • (a+b)) ((1/2:ℝ) • (a-b))
  rw [show v + (1/2:ℝ) • (a+b) + (1/2:ℝ) • (a+b) = v+a+b by module,
    show v + (1/2:ℝ) • (a+b) - (1/2:ℝ) • (a+b) = v by module] at h₁
  rw [show v + (1/2:ℝ) • (a+b) + (1/2:ℝ) • (a-b) = v+a by module,
    show v + (1/2:ℝ) • (a+b) - (1/2:ℝ) • (a-b) = v+b by module] at h₂
  have n₁ : ‖(1/2:ℝ) • (a+b)‖^2 + ‖(1/2:ℝ) • (a-b)‖^2 = (‖a‖^2+‖b‖^2)/2 := by
    rw [norm_smul,norm_smul,mul_pow,mul_pow]
    have := parallelogram_law_with_norm ℝ a b
    norm_num
    nlinarith
  have h₃ := abs_le.mp h₁
  have h₄ := abs_le.mp h₂
  have e : K/2 * (‖a‖^2+‖b‖^2) = K * ‖(1/2:ℝ) • (a+b)‖^2 + K * ‖(1/2:ℝ) • (a-b)‖^2 := by
    rw [← mul_add,n₁]; ring
  rw [e]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- The dyadic difference quotient. -/
def quot (f : Density) (h v : Vel) (n : ℕ) : ℝ := 2^n * (f (v + (1/2^n:ℝ) • h) - f v)

theorem Round.quot_step (hf : Round K f) (h v : Vel) (n : ℕ) :
    dist (quot f h v n) (quot f h v (n+1)) ≤ K*‖h‖^2/4 * (1/2)^n := by
  let x := (1/2^(n+1):ℝ) • h
  have h₁ := hf.bend (v+x) x
  have e₁ : v+x+x = v + (1/2^n:ℝ) • h := by
    simp only [x,pow_succ]
    module
  rw [e₁,add_sub_cancel_right] at h₁
  have e₂ : quot f h v n - quot f h v (n+1) = 2^n * (f (v + (1/2^n:ℝ) • h) + f v - 2 * f (v+x)) := by
    simp only [quot,x,pow_succ]
    ring
  have hx : ‖x‖^2 = (1/2^(n+1))^2 * ‖h‖^2 := by
    simp only [x]
    rw [norm_smul,mul_pow,Real.norm_of_nonneg (by positivity)]
  rw [Real.dist_eq,e₂,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^n)]
  rw [hx] at h₁
  refine (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans (le_of_eq ?_)
  have e₃ : (2:ℝ)^n * (1/2)^n = 1 := by rw [← mul_pow]; norm_num
  have e₄ : (1/2^(n+1) : ℝ) = (1/2)^n/2 := by rw [pow_succ,one_div_pow]; ring
  rw [e₄]
  linear_combination (K*‖h‖^2/4*(1/2)^n) * e₃

theorem Round.quot_lim (hf : Round K f) (h v : Vel) : ∃ l, Tendsto (quot f h v) atTop (𝓝 l) ∧
    ∀ n, |quot f h v n - l| ≤ K*‖h‖^2/2 * (1/2)^n := by
  have hc := cauchySeq_of_le_geometric (1/2:ℝ) (K*‖h‖^2/4) (by norm_num) (hf.quot_step h v)
  obtain ⟨l,hl⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨l,hl,fun n => ?_⟩
  have := dist_le_of_le_geometric_of_tendsto (1/2:ℝ) (K*‖h‖^2/4) (by norm_num) (hf.quot_step h v) hl n
  rw [Real.dist_eq] at this
  refine this.trans (le_of_eq ?_)
  ring

/-- A function with these bounds has a derivative, and this is Lipschitz continuous. -/
theorem Round.deriv (hf : Round K f) : ∃ p : Vel → Covector,
    (∀ v h n, |quot f h v n - p v h| ≤ K*‖h‖^2/2 * (1/2)^n) ∧ (∀ v, ‖p v‖ ≤ K) ∧
    ∀ v l, ‖p (v+l) - p v‖ ≤ 2*K*‖l‖ := by
  have hK := hf.nn
  choose l hl hr using fun v h => hf.quot_lim h v
  have hz (h : Vel) (n : ℕ) : ‖(1/2^n:ℝ) • h‖ = 1/2^n*‖h‖ := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
  have hb (v h) : |l v h| ≤ K*‖h‖ := by
    refine le_of_tendsto (hl v h).abs (Eventually.of_forall fun n => ?_)
    rw [quot,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^n)]
    refine (mul_le_mul_of_nonneg_left (hf.lip v _) (by positivity)).trans (le_of_eq ?_)
    rw [hz]
    field_simp
  have hgeo : Tendsto (fun n : ℕ => (1/2^n:ℝ)) atTop (𝓝 0) := by
    simpa [one_div,inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2:ℝ)⁻¹) (by norm_num) (by norm_num)
  have hadd (v a b) : l v (a+b) = l v a + l v b := by
    have h₁ := ((hl v (a+b)).sub (hl v a)).sub (hl v b)
    have h₂ : Tendsto (fun n => quot f (a+b) v n - quot f a v n - quot f b v n) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun n => K/2*(‖a‖^2+‖b‖^2) * (1/2^n)) (fun n => ?_) (by simpa using hgeo.const_mul (K/2*(‖a‖^2+‖b‖^2)))
      have h₃ := hf.mixed v ((1/2^n:ℝ) • a) ((1/2^n:ℝ) • b)
      have e : quot f (a+b) v n - quot f a v n - quot f b v n = 2^n * (f (v+(1/2^n:ℝ) • a+(1/2^n:ℝ) • b) -
          f (v+(1/2^n:ℝ) • a) - f (v+(1/2^n:ℝ) • b) + f v) := by
        simp only [quot,smul_add,← add_assoc]
        ring
      rw [e,Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^n)]
      refine (mul_le_mul_of_nonneg_left h₃ (by positivity)).trans (le_of_eq ?_)
      rw [hz,hz]
      field_simp
    have := tendsto_nhds_unique h₁ h₂
    linarith
  let q (v : Vel) : Vel →+ ℝ := AddMonoidHom.mk' (l v) (hadd v)
  have hq (v) : Continuous (q v) := by
    refine AddMonoidHomClass.continuous_of_bound (q v) K fun h => hb v h
  let p (v : Vel) : Covector := (q v).toRealLinearMap (hq v)
  have hp (v h) : p v h = l v h := rfl
  have hquad (v h) : |f (v+h) - f v - p v h| ≤ K*‖h‖^2/2 := by
    have := hr v h 0
    rw [hp]
    simpa [quot] using this
  refine ⟨p,fun v h n => hr v h n,fun v => ContinuousLinearMap.opNorm_le_bound _ hK fun h => hb v h,fun v a => ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have hn : 0 < ‖h‖ := norm_pos_iff.mpr hh
  have han : 0 < ‖a‖ := norm_pos_iff.mpr ha
  let c := ‖a‖/‖h‖
  have hc : 0 < c := by positivity
  have hcn : ‖c • h‖ = ‖a‖ := by
    rw [norm_smul,Real.norm_of_nonneg hc.le]
    simp only [c]
    field_simp
  have h₁ := abs_le.mp (hquad (v+a) (c • h))
  have h₂ := abs_le.mp (hquad v (c • h))
  have h₃ := abs_le.mp (hf.mixed v a (c • h))
  rw [hcn] at h₁ h₂ h₃
  have h₄ : |(p (v+a) - p v) (c • h)| ≤ 2*K*‖a‖^2 := by
    change |p (v+a) (c • h) - p v (c • h)| ≤ _
    exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩
  rw [map_smul,smul_eq_mul,abs_mul,abs_of_pos hc] at h₄
  rw [Real.norm_eq_abs]
  have e : c * (2*K*‖a‖*‖h‖) = 2*K*‖a‖^2 := by
    simp only [c]
    field_simp
  exact le_of_mul_le_mul_left (h₄.trans_eq e.symm) hc

/-- The gradient of a Lipschitz function in the sense of distributions. -/
theorem lip_weak {g : Density} {C : ℝ≥0} (hg : LipschitzWith C g) {q : Vel → Covector} (hm : Measurable q) {B : ℝ}
    (hB : ∀ v, ‖q v‖ ≤ B) (hq : ∀ᵐ v, ∀ i : Fin 3, q v (unit3 i) = lineDeriv ℝ g v (unit3 i)) : WeakD g q := by
  refine ⟨hg.continuous.locallyIntegrable,?_,fun h φ hφ => ?_⟩
  · exact (memLp_top_of_bound hm.aestronglyMeasurable B (ae_of_all _ hB)).locallyIntegrable le_top
  have hφc : Continuous φ := hφ.1.continuous
  have hd (v) : DifferentiableAt ℝ φ v := (hφ.1.differentiable (by simp)) v
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hφ.2 hφ.1 (by simp)
  have hφi : Integrable φ := hφc.integrable_of_hasCompactSupport hφ.2
  have hone (i : Fin 3) : (∫ v, q v (unit3 i) * φ v) = -∫ v, g v * fderiv ℝ φ v (unit3 i) := by
    have h₁ := LipschitzWith.integral_lineDeriv_mul_eq (μ := (volume : Measure Vel)) hg hL hφ.2 (unit3 i)
    rw [integral_congr_ae (g := fun v => lineDeriv ℝ g v (unit3 i) * φ v) (hq.mono fun v hv => by simp only [hv i]),h₁,
      ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    simp only [(hd v).lineDeriv_eq_fderiv,map_neg]
    ring
  have hi₁ (i : Fin 3) : Integrable (fun v => q v (unit3 i) * φ v) := by
    refine hφi.bdd_mul (c := B * ‖(unit3 i : Vel)‖) ?_ (ae_of_all _ fun v => ?_)
    · exact (hm.apply_continuousLinearMap _).aestronglyMeasurable
    · exact ((q v).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hB v) (norm_nonneg _))
  have hdc : Continuous (fderiv ℝ φ) := hφ.1.continuous_fderiv (by simp)
  have hi₂ (i : Fin 3) : Integrable (fun v => g v * fderiv ℝ φ v (unit3 i)) := by
    refine (hg.continuous.mul (hdc.clm_apply continuous_const)).integrable_of_hasCompactSupport ?_
    exact ((hφ.2.fderiv ℝ).comp_left (g := fun L : Covector => L (unit3 i)) (by simp)).mul_left
  have e₁ (v) : q v h * φ v = ∑ i, h i * (q v (unit3 i) * φ v) := by
    rw [one_sum (q v) h,Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e₂ (v) : g v * fderiv ℝ φ v h = ∑ i, h i * (g v * fderiv ℝ φ v (unit3 i)) := by
    rw [one_sum (fderiv ℝ φ v) h,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [e₁,e₂]
  rw [integral_finsetSum _ fun i _ => (hi₁ i).const_mul _,integral_finsetSum _ fun i _ => (hi₂ i).const_mul _,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul,integral_const_mul,hone i]
  ring

theorem clm_sum {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : Fin 3 → E →L[ℝ] F) (x : E) : (∑ i, L i) x = ∑ i, L i x := by
  rw [Fin.sum_univ_three,Fin.sum_univ_three]
  rfl

theorem comb_meas {H Z : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
    [MeasurableSpace Z] (c : Fin 3 → Fin 3 → H) {a : Z → Fin 3 → Fin 3 → ℝ} (ha : ∀ i j, Measurable fun z => a z i j) :
    Measurable fun z => ∑ i, ∑ j, a z i j • c i j := by
  have h₁ : Continuous (fun y : Fin 3 → Fin 3 → ℝ => ∑ i, ∑ j, y i j • c i j) := by fun_prop
  exact h₁.measurable.comp (measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ha i j)

theorem quad_deriv {p : Covector} {v : Vel} {C : ℝ} (h : ∀ a, |f (v+a) - f v - p a| ≤ C*‖a‖^2) : HasFDerivAt f p v := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have h₁ : (fun a : Vel => f (v+a) - f v - p a) =O[𝓝 0] fun a => ‖a‖^2 :=
    Asymptotics.IsBigO.of_bound C (Eventually.of_forall fun a => by
      rw [Real.norm_eq_abs,Real.norm_of_nonneg (by positivity)]
      exact h a)
  refine h₁.trans_isLittleO ?_
  have := Asymptotics.isLittleO_norm_pow_id (E' := Vel) (n := 2) (by norm_num)
  exact this

/-- A family of functions with the bounds has weak derivatives that are measurable in both variables. -/
theorem jet_family {ρ : Path} (hc : Continuous (Function.uncurry ρ)) (hR : ∀ t, Round K (ρ t)) :
    ∃ (p : ℝ → Vel → Covector) (A : ℝ → Vel → Hessian), Measurable (Function.uncurry p) ∧
      Measurable (Function.uncurry A) ∧ ∀ t, WeakJet (ρ t) (p t) (A t) ∧ ∀ v, ‖p t v‖ ≤ K ∧ ‖A t v‖ ≤ 18*K := by
  have hK := (hR 0).nn
  choose p hq hb hl using fun t => (hR t).deriv
  have hu (i : Fin 3) : ‖(unit3 i : Vel)‖ = 1 := by simp [unit3]
  have hcont (h : Vel) : Continuous (fun z : ℝ × Vel => p z.1 z.2 h) := by
    have hU : TendstoUniformly (fun (n : ℕ) (z : ℝ × Vel) => quot (ρ z.1) h z.2 n) (fun z => p z.1 z.2 h) atTop := by
      rw [Metric.tendstoUniformly_iff]
      intro ε hε
      have hg : Tendsto (fun n : ℕ => K*‖h‖^2/2 * (1/2:ℝ)^n) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).const_mul (K*‖h‖^2/2)
      filter_upwards [hg.eventually (gt_mem_nhds hε)] with n hn z
      rw [dist_comm,Real.dist_eq]
      exact (hq z.1 z.2 h n).trans_lt hn
    refine hU.continuous (Eventually.of_forall fun n => ?_).frequently
    have h₁ : Continuous (fun z : ℝ × Vel => ρ z.1 (z.2 + (1/2^n:ℝ) • h)) :=
      hc.comp (continuous_fst.prodMk (continuous_snd.add continuous_const))
    exact continuous_const.mul (h₁.sub hc)
  let π (i : Fin 3) : Covector := EuclideanSpace.proj i
  have hπ (i : Fin 3) (h : Vel) : π i h = h i := rfl
  have hpm : Measurable (Function.uncurry p) := by
    have e : Function.uncurry p = fun z : ℝ × Vel => ∑ i, (p z.1 z.2 (unit3 i)) • π i := by
      funext z
      ext h
      change p z.1 z.2 h = _
      rw [one_sum (p z.1 z.2) h,clm_sum]
      exact Finset.sum_congr rfl fun i _ => by
        change h i * _ = _ * π i h
        rw [hπ]; ring
    rw [e]
    exact Finset.measurable_sum _ fun i _ => (hcont _).measurable.smul_const _
  let a (t : ℝ) (v : Vel) (i j : Fin 3) : ℝ := lineDeriv ℝ (fun z : ℝ × Vel => p z.1 z.2 (unit3 i)) (t,v) (0,unit3 j)
  have ha (t v i j) : a t v i j = lineDeriv ℝ (fun w => p t w (unit3 i)) v (unit3 j) := by
    simp only [a,lineDeriv,Prod.smul_mk,smul_zero,Prod.mk_add_mk,add_zero]
  have ham (i j) : Measurable (fun z : ℝ × Vel => a z.1 z.2 i j) :=
    measurable_lineDeriv (𝕜 := ℝ) (hcont (unit3 i))
  have hlip (t : ℝ) (h : Vel) : LipschitzWith (Real.toNNReal (2*K*‖h‖)) (fun v => p t v h) := by
    refine LipschitzWith.of_dist_le_mul fun v w => ?_
    rw [Real.coe_toNNReal _ (by positivity),Real.dist_eq,dist_eq_norm]
    have h₁ := hl t w (v-w)
    rw [add_sub_cancel] at h₁
    calc |p t v h - p t w h| = ‖(p t v - p t w) h‖ := rfl
      _ ≤ ‖p t v - p t w‖ * ‖h‖ := (p t v - p t w).le_opNorm h
      _ ≤ 2*K*‖v-w‖ * ‖h‖ := mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)
      _ = _ := by ring
  have hab (t v i j) : |a t v i j| ≤ 2*K := by
    rw [ha]
    have := norm_lineDeriv_le_of_lipschitz ℝ (hlip t (unit3 i)) (x₀ := v) (v := unit3 j)
    rw [Real.coe_toNNReal _ (by positivity),hu,hu,mul_one,mul_one] at this
    exact this
  let A (t : ℝ) (v : Vel) : Hessian := ∑ i, ∑ j, (a t v i j) • (π i).smulRight (π j)
  have hA (t v h l) : A t v h l = ∑ i, ∑ j, a t v i j * (h i * l j) := by
    simp only [A]
    rw [clm_sum,clm_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [clm_sum,clm_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change a t v i j * (π i h * π j l) = _
    rw [hπ,hπ]
  have hAm : Measurable (Function.uncurry A) :=
    comb_meas (fun i j => (π i).smulRight (π j)) (a := fun z : ℝ × Vel => a z.1 z.2) ham
  have hco (h : Vel) (i : Fin 3) : |h i| ≤ ‖h‖ := by
    simpa using EuclideanSpace.norm_eq h ▸ Real.abs_le_sqrt (by
      have := Finset.single_le_sum (f := fun i => ‖h i‖^2) (fun i _ => by positivity) (Finset.mem_univ i)
      simpa using this)
  have hAb (t v) : ‖A t v‖ ≤ 18*K := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun l => ?_
    rw [hA,Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ => (?_ : _ ≤ 2*K*(‖h‖*‖l‖)))).trans (le_of_eq ?_))
    · rw [abs_mul,abs_mul]
      exact mul_le_mul (hab t v i j) (mul_le_mul (hco h i) (hco l j) (abs_nonneg _) (norm_nonneg _)) (by positivity) (by positivity)
    · simp
      ring
  refine ⟨p,A,hpm,hAm,fun t => ⟨⟨?_,fun h => ?_⟩,fun v => ⟨hb t v,hAb t v⟩⟩⟩
  · have hL : LipschitzWith (Real.toNNReal K) (ρ t) := by
      refine LipschitzWith.of_dist_le_mul fun v w => ?_
      rw [Real.coe_toNNReal _ hK,Real.dist_eq,dist_eq_norm]
      have := (hR t).lip w (v-w)
      rwa [add_sub_cancel] at this
    refine lip_weak hL (hpm.comp measurable_prodMk_left) (hb t) (ae_of_all _ fun v i => ?_)
    have hd : HasFDerivAt (ρ t) (p t v) v := quad_deriv (C := K/2) fun a => by
      have := hq t v a 0
      simp only [quot,pow_zero,div_one,one_smul,one_mul,mul_one] at this
      linarith
    exact ((hd.hasLineDerivAt _).lineDeriv).symm
  · have hBA (v) : ‖A t v h‖ ≤ 18*K*‖h‖ :=
      ((A t v).le_opNorm h).trans (mul_le_mul_of_nonneg_right (hAb t v) (norm_nonneg _))
    have hAh : Measurable (fun v => A t v h) := (hAm.comp measurable_prodMk_left).apply_continuousLinearMap h
    refine lip_weak (hlip t h) hAh hBA ?_
    have hae : ∀ᵐ v, ∀ i j : Fin 3, LineDifferentiableAt ℝ (fun w => p t w (unit3 i)) v (unit3 j) :=
      ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => (hlip t (unit3 i)).ae_lineDifferentiableAt _
    filter_upwards [hae] with v hv j
    rw [hA]
    have h₁ : HasLineDerivAt ℝ (fun w => ∑ i, h i * p t w (unit3 i)) (∑ i, h i * a t v i j) v (unit3 j) := by
      unfold HasLineDerivAt
      refine HasDerivAt.fun_sum fun i _ => ?_
      rw [ha]
      exact (hv i j).hasLineDerivAt.const_mul (h i)
    have e : (fun w => p t w h) = fun w => ∑ i, h i * p t w (unit3 i) := funext fun w => one_sum (p t w) h
    rw [e,h₁.lineDeriv]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single j]
    · simp [unit3]; ring
    · intro k _ hk
      simp [unit3,hk]
    · simp

end Kinetic.Short
end
