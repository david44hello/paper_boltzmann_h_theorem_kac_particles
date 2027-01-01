module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacFixedRun

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac.Fixed
open Flow

/-! The semigroup gives the solution of the master equation. -/

variable {n : ℕ} {B : Kernel}

/-- The evolution of an initial state. -/
def orbit (hB : Mild B) (F : Space n) (t : ℝ) : Space n := NormedSpace.exp (t • total hB) F

theorem orbit_zero (hB : Mild B) (F : Space n) : orbit hB F 0 = F := by
  have e : (0:ℝ) • total (n := n) hB = 0 := ContinuousLinearMap.ext fun v => zero_smul ℝ (total hB v)
  unfold orbit
  rw [e,NormedSpace.exp_zero]; rfl

theorem real_power (hB : Mild B) (t : ℝ) (k : ℕ) (F : Space n) : ((t • total hB)^k) F = ((t^k : ℝ) : ℂ) • ((total hB)^k) F := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',pow_succ' (total hB)]
    change t • total hB (((t • total hB)^k) F) = ((t^(k+1) : ℝ) : ℂ) • total hB (((total hB)^k) F)
    have e : t • total hB (((t • total hB)^k) F) = (t:ℂ) • total hB (((t • total hB)^k) F) := (Complex.coe_smul t _).symm
    rw [e,ih,map_smul,smul_smul]
    congr 1
    push_cast; ring

/-- The partial sums of the exponential series. -/
def part (hB : Mild B) (F : Space n) (k : ℕ) (t : ℝ) : Space n := ∑ j ∈ Finset.range k, (((t^j/j.factorial : ℝ)) : ℂ) • ((total hB)^j) F

theorem part_limit (hB : Mild B) (F : Space n) (t : ℝ) : Tendsto (fun k => part hB F k t) atTop (𝓝 (orbit hB F t)) := by
  have h := ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (t • total (n := n) hB)).mapL (ContinuousLinearMap.apply ℂ (Space n) F)).tendsto_sum_nat
  refine h.congr fun k => Finset.sum_congr rfl fun j _ => ?_
  change ((j.factorial : ℂ)⁻¹) • ((t • total hB)^j) F = _
  rw [real_power,smul_smul]
  congr 1
  push_cast
  rw [div_eq_inv_mul]

theorem part_coe (hB : Mild B) (F : Space n) (k : ℕ) (t : ℝ) :
    part hB F k t =ᵐ[volume] fun V => ∑ j ∈ Finset.range k, (((t^j/j.factorial : ℝ)) : ℂ) * (((total hB)^j) F : Space n) V := by
  have h : ∀ᵐ V, ∀ j : ℕ, ((((t^j/j.factorial : ℝ)) : ℂ) • ((total hB)^j) F : Space n) V = (((t^j/j.factorial : ℝ)) : ℂ) * (((total hB)^j) F : Space n) V := by
    rw [ae_all_iff]; intro j
    exact Lp.coeFn_smul _ _
  filter_upwards [h,Lp.coeFn_finsetSum (Finset.range k) fun j => (((t^j/j.factorial : ℝ)) : ℂ) • ((total hB)^j) F] with V a b
  unfold part
  rw [b,Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => a j

/-- A version of the evolution that is measurable in the time and the state. -/
theorem orbit_version (hB : Mild B) (hf : Fair B) {F : Space n} (hg : Good F) :
    ∃ P : ℝ → Law (n+2), Measurable (Function.uncurry P) ∧ (∀ t V, 0 ≤ P t V) ∧ ∀ t, 0 ≤ t → P t =ᵐ[volume] dens (orbit hB F t) := by
  let u (k : ℕ) (t : ℝ) : Law (n+2) := fun V => (∑ j ∈ Finset.range k, (((t^j/j.factorial : ℝ)) : ℂ) * (((total hB)^j) F : Space n) V).re
  have hu (k t) : u k t =ᵐ[volume] fun V => (part hB F k t V).re := by
    filter_upwards [part_coe hB F k t] with V a
    simp only [u]; rw [a]
  have hG (t) (ht : 0 ≤ t) : Good (orbit hB F t) := hg.exp hB hf ht
  refine joint_version (μ := (volume : Measure (State (n+2)))) (u := u) (fun k => ?_) (fun k t _ => ?_) (fun t _ => (L1.integrable_coeFn _).norm)
    (fun t V _ => norm_nonneg _) fun t ht => ?_
  · refine Complex.measurable_re.comp (Finset.measurable_sum _ fun j _ => ?_)
    refine Measurable.mul ?_ ((Lp.stronglyMeasurable (((total hB)^j) F)).measurable.comp measurable_snd)
    exact Complex.measurable_ofReal.comp ((measurable_fst.pow_const j).div_const _)
  · exact (L1.integrable_coeFn (part hB F k t)).re.congr (hu k t).symm
  · have h := tendsto_iff_norm_sub_tendsto_zero.mp (part_limit hB F t)
    refine squeeze_zero (fun k => integral_nonneg fun _ => abs_nonneg _) (fun k => ?_) h
    rw [L1.norm_eq_integral_norm]
    have hi := L1.integrable_coeFn (part hB F k t)
    have hi' := L1.integrable_coeFn (orbit hB F t)
    refine integral_mono_ae ?_ (L1.integrable_coeFn _).norm ?_
    · exact gap_int (hi.re.congr (hu k t).symm) hi'.norm
    · filter_upwards [hu k t,(hG t ht).coe,Lp.coeFn_sub (part hB F k t) (orbit hB F t)] with V a b c
      rw [a,c,Pi.sub_apply]
      have e : dens (orbit hB F t) V = (orbit hB F t V).re := by rw [b]; rfl
      rw [e,← Complex.sub_re]
      exact Complex.abs_re_le_norm _

theorem gen_coe (hB : Mild B) {F : Space n} {P : Law (n+2)} (h : F =ᵐ[volume] fun V => (P V : ℂ)) : total hB F =ᵐ[volume] fun V => (generator B P V : ℂ) := by
  filter_upwards [total_coe hB F,sweep_congr (B := B) h] with V a b
  rw [a,b,sweep_real]

theorem orbit_deriv (hB : Mild B) (F : Space n) {S : Set (State (n+2))} (hS : MeasurableSet S) (t : ℝ) :
    HasDerivAt (fun s => (massOn S hS (orbit hB F s)).re) (massOn S hS (total hB (orbit hB F t))).re t ∧
    Continuous fun s => (massOn S hS (total hB (orbit hB F s))).re := by
  have h (s : ℝ) := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (total (n := n) hB) s
  have hc : Continuous fun s : ℝ => NormedSpace.exp (s • total (n := n) hB) := continuous_iff_continuousAt.mpr fun s => (h s).continuousAt
  let J : (Space n →L[ℂ] Space n) →L[ℝ] ℝ :=
    Complex.reCLM ∘L ((massOn S hS).restrictScalars ℝ) ∘L ((ContinuousLinearMap.apply ℂ (Space n) F).restrictScalars ℝ)
  constructor
  · exact (J.hasFDerivAt.comp_hasDerivAt t (h t))
  · exact Complex.continuous_re.comp ((massOn S hS).continuous.comp ((total hB).continuous.comp ((ContinuousLinearMap.apply ℂ (Space n) F).continuous.comp hc)))

theorem kick_joint (hB : Mild B) {P : ℝ → Law (n+2)} (hm : Measurable (Function.uncurry P)) (i j : Fin (n+2)) :
    Measurable fun y : (ℝ × State (n+2)) × Direction => B (y.1.2 i - y.1.2 j) y.2 * (P y.1.1 (jumpState i j y.1.2 y.2) - P y.1.1 y.1.2) := by
  have hj₀ : Measurable (fun y : (ℝ × State (n+2)) × Direction => ((y.1.2,y.2) : State (n+2) × Direction)) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have hj₁ := (jump_meas i j).comp hj₀
  have hj₂ : Measurable (fun y : (ℝ × State (n+2)) × Direction => y.1.1) := measurable_fst.comp measurable_fst
  have hj := hj₂.prodMk hj₁
  have h₁ : Measurable (fun y : (ℝ × State (n+2)) × Direction => Function.uncurry P (y.1.1,jumpState i j y.1.2 y.2)) := Measurable.comp hm hj
  have h₂ : Measurable (fun y : (ℝ × State (n+2)) × Direction => Function.uncurry P y.1) := hm.comp measurable_fst
  have h₃ : Measurable (fun y : (ℝ × State (n+2)) × Direction => B (y.1.2 i - y.1.2 j) y.2) :=
    hB.meas.comp (by fun_prop : Measurable fun y : (ℝ × State (n+2)) × Direction => (y.1.2 i - y.1.2 j,y.2))
  exact h₃.mul (h₁.sub h₂)

theorem int_swap {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν] {g : X → Y → Direction → ℝ}
    (hg : Measurable fun y : (X × Y) × Direction => g y.1.1 y.1.2 y.2) (h : ∀ᵐ s ∂μ, ∀ᵐ V ∂ν, Integrable (g s V) sphereLaw) :
    ∀ᵐ V ∂ν, ∀ᵐ s ∂μ, Integrable (g s V) sphereLaw := by
  haveI := sphere_one
  have hset : MeasurableSet {x : X × Y | Integrable (g x.1 x.2) sphereLaw} :=
    measurableSet_integrable (f := fun (x : X × Y) σ => g x.1 x.2 σ) hg.stronglyMeasurable
  exact (Measure.ae_ae_comm (p := fun s V => Integrable (g s V) sphereLaw) hset).mp h

theorem hits_time (hB : Mild B) {P : ℝ → Law (n+2)} (hm : Measurable (Function.uncurry P)) (hi : ∀ s, 0 ≤ s → Integrable (P s)) (t : ℝ) :
    ∀ᵐ V : State (n+2), ∀ᵐ s ∂volume.restrict (Ioc 0 t), ∀ i j : Fin (n+2), i < j →
      Integrable (fun σ => B (V i - V j) σ * (P s (jumpState i j V σ) - P s V)) sphereLaw := by
  haveI := sphere_one
  have key (i j : Fin (n+2)) (hij : i < j) : ∀ᵐ V : State (n+2), ∀ᵐ s ∂volume.restrict (Ioc 0 t),
      Integrable (fun σ => B (V i - V j) σ * (P s (jumpState i j V σ) - P s V)) sphereLaw := by
    refine int_swap (g := fun s V σ => B (V i - V j) σ * (P s (jumpState i j V σ) - P s V)) (kick_joint hB hm i j) ?_
    filter_upwards [self_mem_ae_restrict (measurableSet_Ioc)] with s hs
    filter_upwards [kick_fiber hB hij.ne (F := fun V => (P s V : ℂ)) (hi s hs.1.le).ofReal] with V a
    refine a.re.congr (ae_of_all _ fun σ => ?_)
    change (((B (V i - V j) σ : ℝ) : ℂ) * ((P s (jumpState i j V σ) : ℂ) - (P s V : ℂ))).re = B (V i - V j) σ * (P s (jumpState i j V σ) - P s V)
    rw [← Complex.ofReal_sub,← Complex.ofReal_mul,Complex.ofReal_re]
  have : ∀ᵐ V : State (n+2), ∀ i j : Fin (n+2), i < j → ∀ᵐ s ∂volume.restrict (Ioc 0 t),
      Integrable (fun σ => B (V i - V j) σ * (P s (jumpState i j V σ) - P s V)) sphereLaw := by
    rw [ae_all_iff]; intro i
    rw [ae_all_iff]; intro j
    by_cases hij : i < j
    · filter_upwards [key i j hij] with V a _ using a
    · exact ae_of_all _ fun V h => absurd h hij
  filter_upwards [this] with V a
  rw [ae_all_iff]; intro i
  rw [ae_all_iff]; intro j
  by_cases hij : i < j
  · filter_upwards [a i j hij] with s b _ using b
  · exact ae_of_all _ fun s h => absurd h hij

/-- From the integrals over sets to the equation at almost each state. -/
theorem pointwise_time {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ] {D : ℝ → X → ℝ} (hDm : Measurable (Function.uncurry D)) {K t : ℝ}
    (hDi : ∀ s, 0 ≤ s → Integrable (D s) μ) (hDn : ∀ s, 0 ≤ s → (∫ x, ‖D s x‖ ∂μ) ≤ K) {p : X → ℝ} (hp : Integrable p μ)
    (h : ∀ S, MeasurableSet S → (∫ x in S, p x ∂μ) = ∫ s in Ioc 0 t, ∫ x in S, D s x ∂μ) :
    ∀ᵐ x ∂μ, IntegrableOn (fun s => D s x) (Ioc 0 t) ∧ p x = ∫ s in Ioc 0 t, D s x := by
  have hint : Integrable (Function.uncurry D) ((volume.restrict (Ioc 0 t)).prod μ) := by
    rw [integrable_prod_iff hDm.aestronglyMeasurable]
    constructor
    · filter_upwards [self_mem_ae_restrict (measurableSet_Ioc)] with s hs using hDi s hs.1.le
    · refine Integrable.of_bound (hDm.norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable K ?_
      filter_upwards [self_mem_ae_restrict (measurableSet_Ioc)] with s hs
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      exact hDn s hs.1.le
  have heq : p =ᵐ[μ] fun x => ∫ s in Ioc 0 t, D s x := by
    refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ hp hint.integral_prod_right fun S hS _ => ?_
    rw [h S hS]
    exact integral_integral_swap (hint.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self))
  filter_upwards [heq,hint.prod_left_ae] with x a b
  exact ⟨b,a⟩

theorem massOn_real {F : Space n} {P : Law (n+2)} (h : F =ᵐ[volume] fun V => (P V : ℂ)) {S : Set (State (n+2))} (hS : MeasurableSet S) :
    (massOn S hS F).re = ∫ V in S, P V := by
  rw [massOn_apply,integral_congr_ae (ae_restrict_of_ae h)]
  have : (∫ V in S, (P V : ℂ)) = ((∫ V in S, P V : ℝ) : ℂ) := integral_ofReal
  rw [this,Complex.ofReal_re]

theorem real_int {F : Space n} {P : Law (n+2)} (h : F =ᵐ[volume] fun V => (P V : ℂ)) : Integrable P ∧ (∫ V, ‖P V‖) = ‖F‖ := by
  constructor
  · refine (L1.integrable_coeFn F).re.congr ?_
    filter_upwards [h] with V a
    rw [a]; rfl
  · rw [L1.norm_eq_integral_norm]
    refine integral_congr_ae ?_
    filter_upwards [h] with V a
    rw [a,Complex.norm_real]

theorem orbit_balance (hB : Mild B) (F : Space n) {P : ℝ → Law (n+2)} (hy : ∀ t, 0 ≤ t → orbit hB F t =ᵐ[volume] fun V => (P t V : ℂ)) {t : ℝ} (ht : 0 ≤ t)
    {S : Set (State (n+2))} (hS : MeasurableSet S) : (∫ V in S, P t V) - ∫ V in S, P 0 V = ∫ s in Ioc 0 t, ∫ V in S, generator B (P s) V := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t) (fun s _ => (orbit_deriv hB F hS s).1)
    ((orbit_deriv hB F hS 0).2.intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le ht,massOn_real (hy t ht) hS,massOn_real (hy 0 le_rfl) hS] at hftc
  rw [← hftc]
  exact setIntegral_congr_fun measurableSet_Ioc fun s hs => massOn_real (gen_coe hB (hy s hs.1.le)) hS

/-- The evolution solves the master equation. -/
theorem orbit_master (hB : Mild B) (hf : Fair B) {F : Space n} (hg : Good F) {P : ℝ → Law (n+2)} (hm : Measurable (Function.uncurry P))
    (h0 : ∀ t V, 0 ≤ P t V) (hP : ∀ t, 0 ≤ t → P t =ᵐ[volume] dens (orbit hB F t)) : MasterAt B P := by
  have hG (t) (ht : 0 ≤ t) : Good (orbit hB F t) := hg.exp hB hf ht
  have hy (t) (ht : 0 ≤ t) : orbit hB F t =ᵐ[volume] fun V => (P t V : ℂ) := by
    filter_upwards [hP t ht,(hG t ht).coe] with V a b
    rw [a]; exact b
  have hprob (t) (ht : 0 ≤ t) : SymmetricProb (P t) := prob_congr (hG t ht).prob (hm.comp measurable_prodMk_left) (h0 t) (hP t ht)
  refine ⟨hm,fun t ht => ⟨hprob t ht,hits_time hB hm (fun s hs => (hprob s hs).2.2.1) t,?_⟩⟩
  have hDm : Measurable (Function.uncurry fun s V => generator B (P s) V) := drive_meas hB hm
  refine pointwise_time hDm (K := ‖total (n := n) hB‖) (fun s hs => (real_int (gen_coe hB (hy s hs))).1) (fun s hs => ?_)
    ((hprob t ht).2.2.1.sub (hprob 0 le_rfl).2.2.1) fun S hS => ?_
  · rw [(real_int (gen_coe hB (hy s hs))).2]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (hG s hs).norm)
  · rw [← orbit_balance hB F hy ht hS]
    exact integral_sub (hprob t ht).2.2.1.integrableOn (hprob 0 le_rfl).2.2.1.integrableOn

end Kinetic.Kac.Fixed
end
