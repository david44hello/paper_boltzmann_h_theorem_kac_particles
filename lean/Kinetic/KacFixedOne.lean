module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacFixedMaster

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac.Fixed
open Flow

/-! The master equation with a bounded rate has exactly one solution. -/

variable {n : ℕ} {B : Kernel}

/-- An integral inequality without a start leaves only zero. -/
theorem zero_of_growth {d : ℝ → ℝ} {K C : ℝ} (hK : 0 ≤ K) (h0 : ∀ t, 0 ≤ t → 0 ≤ d t) (hC : ∀ t, 0 ≤ t → d t ≤ C)
    (hi : ∀ t, 0 ≤ t → IntervalIntegrable d volume 0 t) (h : ∀ t, 0 ≤ t → d t ≤ K * ∫ s in (0:ℝ)..t, d s) {t : ℝ} (ht : 0 ≤ t) : d t = 0 := by
  have key (k : ℕ) : ∀ t, 0 ≤ t → d t ≤ C * ((K*t)^k/k.factorial) := by
    induction k with
    | zero => intro t ht; simpa using hC t ht
    | succ k ih =>
      intro t ht
      have h₁ : (∫ s in (0:ℝ)..t, d s) ≤ ∫ s in (0:ℝ)..t, C * ((K*s)^k/k.factorial) :=
        intervalIntegral.integral_mono_on ht (hi t ht) (Continuous.intervalIntegrable (by fun_prop) _ _) fun s hs => ih s hs.1
      have h₂ : (∫ s in (0:ℝ)..t, C * ((K*s)^k/k.factorial)) = C*K^k/k.factorial * (t^(k+1)/(k+1)) := by
        have : (fun s : ℝ => C * ((K*s)^k/k.factorial)) = fun s => C*K^k/k.factorial * s^k := by funext s; rw [mul_pow]; ring
        rw [this,intervalIntegral.integral_const_mul,integral_pow]
        simp
      refine (h t ht).trans ((mul_le_mul_of_nonneg_left (h₁.trans h₂.le) hK).trans (le_of_eq ?_))
      rw [Nat.factorial_succ,mul_pow]
      push_cast
      have a₁ : (k.factorial : ℝ) ≠ 0 := by positivity
      have a₂ : (k:ℝ)+1 ≠ 0 := by positivity
      field_simp
      ring
  have hl : Tendsto (fun k : ℕ => C * ((K*t)^k/k.factorial)) atTop (𝓝 0) := by
    have := (FloorSemiring.tendsto_pow_div_factorial_atTop (K*t)).const_mul C
    rwa [mul_zero] at this
  exact le_antisymm (ge_of_tendsto hl (Eventually.of_forall fun k => key k t ht)) (h0 t ht)

theorem gen_gap (hB : Mild B) {P Q : Law (n+2)} (hP : Integrable P) (hQ : Integrable Q) :
    (∫ V, |generator B P V - generator B Q V|) ≤ ‖total (n := n) hB‖ * ∫ V, |P V - Q V| := by
  have h₁ := gen_coe hB (atom_coe P hP)
  have h₂ := gen_coe hB (atom_coe Q hQ)
  have e₁ : ‖atom P hP - atom Q hQ‖ = ∫ V, |P V - Q V| := by
    rw [L1.norm_eq_integral_norm]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (atom P hP) (atom Q hQ),atom_coe P hP,atom_coe Q hQ] with V a b c
    rw [a,Pi.sub_apply,b,c,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  have e₂ : ‖total hB (atom P hP - atom Q hQ)‖ = ∫ V, |generator B P V - generator B Q V| := by
    rw [map_sub,L1.norm_eq_integral_norm]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (total hB (atom P hP)) (total hB (atom Q hQ)),h₁,h₂] with V a b c
    rw [a,Pi.sub_apply,b,c,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  rw [← e₁,← e₂]
  exact ContinuousLinearMap.le_opNorm _ _

theorem time_gap {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ] {τ : Measure ℝ} [SFinite τ] {p : X → ℝ} {A : ℝ → X → ℝ} (hp : Integrable p μ)
    (hA : Integrable (Function.uncurry A) (τ.prod μ)) (h : ∀ᵐ x ∂μ, p x = ∫ s, A s x ∂τ) : (∫ x, |p x| ∂μ) ≤ ∫ s, ∫ x, |A s x| ∂μ ∂τ := by
  have hA' : Integrable (Function.uncurry fun s x => |A s x|) (τ.prod μ) := hA.abs
  rw [integral_integral_swap hA']
  refine integral_mono_ae hp.abs hA'.integral_prod_right ?_
  filter_upwards [h] with x a
  beta_reduce
  rw [a]
  exact abs_integral_le_integral_abs

theorem prob_gap {P Q : Law (n+2)} (a : SymmetricProb P) (b : SymmetricProb Q) : (∫ V, |P V - Q V|) ≤ 2 := by
  have : (∫ V, |P V - Q V|) ≤ ∫ V, (P V + Q V) := integral_mono (gap_int a.2.2.1 b.2.2.1) (a.2.2.1.add b.2.2.1) fun V => by
    have h₁ := a.2.1 V
    have h₂ := b.2.1 V
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  rw [integral_add a.2.2.1 b.2.2.1,a.2.2.2.1,b.2.2.2.1] at this
  linarith

theorem master_gap (hB : Mild B) {P Q : ℝ → Law (n+2)} (hP : MasterAt B P) (hQ : MasterAt B Q) (h0 : P 0 =ᵐ[volume] Q 0) {t : ℝ} (ht : 0 ≤ t) :
    (∫ V, |P t V - Q t V|) ≤ ‖total (n := n) hB‖ * ∫ s in Ioc 0 t, ∫ V, |P s V - Q s V| := by
  have hD := drive_int hB hP (t := t) le_rfl
  have hD' := drive_int hB hQ (t := t) le_rfl
  have hE : Integrable (Function.uncurry fun s V => generator B (P s) V - generator B (Q s) V) ((volume.restrict (Ioc 0 t)).prod volume) := hD.sub hD'
  have hd : Integrable (fun s => ∫ V, |P s V - Q s V|) (volume.restrict (Ioc 0 t)) := by
    refine Integrable.of_bound ((hP.1.sub hQ.1).abs.stronglyMeasurable.integral_prod_right').aestronglyMeasurable 2 ?_
    filter_upwards [self_mem_ae_restrict (measurableSet_Ioc)] with s hs
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
    exact prob_gap (hP.2 s hs.1.le).1 (hQ.2 s hs.1.le).1
  have h₁ := time_gap (gap_int (hP.2 t ht).1.2.2.1 (hQ.2 t ht).1.2.2.1 |> fun _ => (hP.2 t ht).1.2.2.1.sub (hQ.2 t ht).1.2.2.1) hE (by
    filter_upwards [(hP.2 t ht).2.2,(hQ.2 t ht).2.2,h0] with V a b c
    rw [integral_sub a.1 b.1,← a.2,← b.2,Pi.sub_apply,c]; ring)
  refine h₁.trans ?_
  rw [← integral_const_mul]
  refine integral_mono_ae hE.abs.integral_prod_left (hd.const_mul _) ?_
  filter_upwards [self_mem_ae_restrict (measurableSet_Ioc)] with s hs
  exact gen_gap hB (hP.2 s hs.1.le).1.2.2.1 (hQ.2 s hs.1.le).1.2.2.1

/-- Two solutions with the same start are equal. -/
theorem master_unique (hB : Mild B) {P Q : ℝ → Law (n+2)} (hP : MasterAt B P) (hQ : MasterAt B Q) (h0 : P 0 =ᵐ[volume] Q 0) {t : ℝ} (ht : 0 ≤ t) :
    P t =ᵐ[volume] Q t := by
  let d (s : ℝ) : ℝ := ∫ V, |P s V - Q s V|
  have hdm : Measurable d := ((hP.1.sub hQ.1).abs.stronglyMeasurable.integral_prod_right').measurable
  have hC (s) (hs : 0 ≤ s) : d s ≤ 2 := prob_gap (hP.2 s hs).1 (hQ.2 s hs).1
  have h00 (s) : 0 ≤ d s := integral_nonneg fun _ => abs_nonneg _
  have hz : d t = 0 := by
    refine zero_of_growth (K := ‖total (n := n) hB‖) (C := 2) (norm_nonneg _) (fun s _ => h00 s) hC (fun s hs => ?_) (fun s hs => ?_) ht
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs]
      refine Integrable.of_bound hdm.aestronglyMeasurable 2 ?_
      filter_upwards [self_mem_ae_restrict (measurableSet_Ioc)] with r hr
      rw [Real.norm_of_nonneg (h00 r)]
      exact hC r hr.1.le
    · rw [intervalIntegral.integral_of_le hs]
      exact master_gap hB hP hQ h0 hs
  have hi := gap_int (hP.2 t ht).1.2.2.1 (hQ.2 t ht).1.2.2.1
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _) hi).mp hz] with V hV
  exact sub_eq_zero.mp (abs_eq_zero.mp hV)

end Kinetic.Kac.Fixed
end
