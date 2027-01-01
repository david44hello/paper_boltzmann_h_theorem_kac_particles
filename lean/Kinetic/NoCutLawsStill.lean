module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.NoCutLawsMean

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Kinetic.Kac Kinetic.Weak
open scoped ENNReal Topology NNReal
namespace Kinetic.NoCut

variable {E : ℝ} {n : ℕ → ℕ} {f₀ : Density} {R : ProbabilityMeasure Cloud}

/-- One component of the velocity, cut at a level. -/
def lean (e : Vel) (K : ℝ) (v : Vel) : ℝ := clip K (inner ℝ v e)

theorem lean_cont (e : Vel) (K : ℝ) : Continuous (lean e K) :=
  (clip_cont K).comp (continuous_id.inner continuous_const)
theorem lean_bdd (e : Vel) {K : ℝ} (hK : 0 ≤ K) (v : Vel) : |lean e K v| ≤ K := clip_bound hK _

theorem lean_near (e : Vel) {K W : ℝ} (hK : 0 < K) (hW : 0 ≤ W) {μ : Cloud} (h : warmth μ ≤ ENNReal.ofReal W) :
    |Kac.avg (fun v => inner ℝ v e) μ - Kac.avg (lean e K) μ| ≤ ‖e‖^2*W/K := by
  have hm : Measurable (fun v : Vel => inner ℝ v e) := by fun_prop
  have h2 : Integrable (fun v : Vel => ‖v‖^2) (μ : Measure Vel) := by
    refine ⟨by fun_prop,?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun v => sq_nonneg _)]
    exact h.trans_lt ENNReal.ofReal_lt_top
  have hv : (∫ v, ‖v‖^2 ∂(μ : Measure Vel)) ≤ W := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun v => sq_nonneg _) h2.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hW h
  have i₁ : Integrable (fun v : Vel => inner ℝ v e) (μ : Measure Vel) := by
    refine (((integrable_const (1:ℝ)).add h2).const_mul ‖e‖).mono' hm.aestronglyMeasurable (ae_of_all _ fun v => ?_)
    have h₁ : ‖(inner ℝ v e : ℝ)‖ ≤ ‖v‖*‖e‖ := norm_inner_le_norm v e
    refine h₁.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (show ‖v‖ ≤ 1 + ‖v‖^2 by nlinarith [sq_nonneg (‖v‖-1)]) (norm_nonneg _)
  have i₂ := test_int (lean_cont e K) (lean_bdd e hK.le) μ
  unfold Kac.avg
  rw [← integral_sub i₁ i₂,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (h2.const_mul (‖e‖^2/K)) (ae_of_all _ fun v => ?_)).trans ?_
  · rw [Real.norm_eq_abs]
    refine (clip_near hK _).trans ?_
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hK.le
    rw [← mul_pow,← sq_abs,mul_comm ‖e‖]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm v e) 2
  · rw [integral_const_mul,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hv (sq_nonneg _)) hK.le

theorem drift_cloud {n : ℕ} (e : Vel) (V : State (n+2)) :
    Kac.avg (fun v => inner ℝ v e) (cloud V) = inner ℝ (∑ i, V i) e / ((n+2 : ℕ) : ℝ) := by
  rw [avg_cloud,sum_inner]

/-- The mean distance of a component of the momentum from a number, on the restricted set. -/
def sway (e : Vel) (E a : ℝ) {n : ℕ} (Q : Law (n+2)) : ℝ :=
  ∫ V, cage E Q V * |inner ℝ (∑ i, V i) e / ((n+2 : ℕ) : ℝ) - a|

theorem sway_same {n : ℕ} {B : Kernel} {g : Density} {P : ℝ → Law (n+2)} (h : Herd B g P) (e : Vel) (E a : ℝ) {t : ℝ}
    (ht : 0 ≤ t) : sway e E a (P t) = sway e E a (P 0) := by
  have hm : MeasurableSet {x : Vel × ℝ | x.2 ≤ ((n+2 : ℕ) : ℝ) * E} := measurableSet_le measurable_snd measurable_const
  let F (x : Vel × ℝ) : ℝ := {x : Vel × ℝ | x.2 ≤ ((n+2 : ℕ) : ℝ) * E}.indicator (fun _ => 1) x *
    |inner ℝ x.1 e / ((n+2 : ℕ) : ℝ) - a|
  have hF : Measurable F := (measurable_const.indicator hm).mul (by fun_prop)
  have h₁ := herd_mean h hF ht
  have e₁ (Q : Law (n+2)) : sway e E a Q = ∫ V, Q V * F (Flow.inv V) := by
    refine integral_congr_ae (ae_of_all _ fun V => ?_)
    have : F (Flow.inv V) = gate E V * |inner ℝ (∑ i, V i) e / ((n+2 : ℕ) : ℝ) - a| := rfl
    dsimp only
    rw [this,cage]
    ring
  rw [e₁,e₁,h₁]

/-- The mean distance of the cut component and of the component itself. -/
theorem sway_near {n : ℕ} {Q : Law (n+2)} (hQ : SymmetricProb Q) (e : Vel) (hE : 0 ≤ E) (a : ℝ) {K : ℝ} (hK : 0 < K) :
    |(∫ V, Q V * |Kac.avg (lean e K) (cloud V) - a|) - sway e E a Q| ≤ ‖e‖^2*E/K + (K+|a|)*spill E Q := by
  have hc := avg_continuous (lean_cont e K) (lean_bdd e hK.le)
  have hm : Measurable (fun V : State (n+2) => |Kac.avg (lean e K) (cloud V) - a|) :=
    ((hc.measurable.comp cloud_meas).sub_const a).abs
  have hm' : Measurable (fun V : State (n+2) => |inner ℝ (∑ i, V i) e / ((n+2 : ℕ) : ℝ) - a|) := by fun_prop
  have hb (V : State (n+2)) : ‖|Kac.avg (lean e K) (cloud V) - a|‖ ≤ K+|a| := by
    rw [Real.norm_eq_abs,abs_abs]
    exact (abs_sub _ _).trans (add_le_add (avg_abs (lean_bdd e hK.le) _) le_rfl)
  let c := ‖e‖^2*E/K
  have hc0 : 0 ≤ c := by positivity
  have hcal (V : State (n+2)) (hV : V ∈ calmSet n E) :
      |inner ℝ (∑ i, V i) e / ((n+2 : ℕ) : ℝ) - Kac.avg (lean e K) (cloud V)| ≤ c := by
    rw [← drift_cloud]
    refine lean_near e hK hE ?_
    rw [warmth_cloud]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_iff₀ (number_pos n),mul_comm]
    exact hV
  have hdiff (V : State (n+2)) : gate E V * |(|Kac.avg (lean e K) (cloud V) - a|) - (|inner ℝ (∑ i, V i) e / ((n+2 : ℕ) : ℝ) - a|)| ≤ c := by
    unfold gate
    by_cases hV : V ∈ calmSet n E
    · rw [indicator_of_mem hV,one_mul]
      refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
      rw [sub_sub_sub_cancel_right,abs_sub_comm]
      exact hcal V hV
    · rw [indicator_of_notMem hV,zero_mul]
      exact hc0
  have hci : Integrable (cage E Q) := hQ.2.2.1.mono' (cage_meas hQ.1 E).aestronglyMeasurable (ae_of_all _ fun V => by
    rw [Real.norm_of_nonneg (cage_nn hQ.2.1 E V)]
    exact cage_le hQ.2.1 E V)
  have i₁ : Integrable (fun V => cage E Q V * |Kac.avg (lean e K) (cloud V) - a|) :=
    hci.mul_bdd (c := K+|a|) hm.aestronglyMeasurable (ae_of_all _ hb)
  have hpt (V : State (n+2)) : ‖cage E Q V * |Kac.avg (lean e K) (cloud V) - a| - cage E Q V * |inner ℝ (∑ i, V i) e / ((n+2 : ℕ) : ℝ) - a|‖ ≤ c * Q V := by
    have e₁ : cage E Q V * |Kac.avg (lean e K) (cloud V) - a| - cage E Q V * |inner ℝ (∑ i, V i) e / ((n+2 : ℕ) : ℝ) - a| =
        Q V * (gate E V * ((|Kac.avg (lean e K) (cloud V) - a|) - |inner ℝ (∑ i, V i) e / ((n+2 : ℕ) : ℝ) - a|)) := by
      unfold cage; ring
    rw [e₁,Real.norm_eq_abs,abs_mul,abs_of_nonneg (hQ.2.1 V),abs_mul,abs_of_nonneg (gate_nn E V),mul_comm c]
    exact mul_le_mul_of_nonneg_left (hdiff V) (hQ.2.1 V)
  have i₃ : Integrable (fun V => cage E Q V * |Kac.avg (lean e K) (cloud V) - a| - cage E Q V * |inner ℝ (∑ i, V i) e / ((n+2 : ℕ) : ℝ) - a|) :=
    (hQ.2.2.1.const_mul c).mono' (((cage_meas hQ.1 E).mul hm).sub ((cage_meas hQ.1 E).mul hm')).aestronglyMeasurable (ae_of_all _ hpt)
  have i₂ : Integrable (fun V => cage E Q V * |inner ℝ (∑ i, V i) e / ((n+2 : ℕ) : ℝ) - a|) :=
    (i₁.sub i₃).congr (ae_of_all _ fun V => by simp only [Pi.sub_apply]; ring)
  have g₁ := cage_gap hQ E hm (a := K+|a|) fun V => by have := hb V; rwa [Real.norm_eq_abs] at this
  have g₂ : |(∫ V, cage E Q V * |Kac.avg (lean e K) (cloud V) - a|) - sway e E a Q| ≤ c := by
    unfold sway
    rw [← integral_sub i₁ i₂,← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hQ.2.2.1.const_mul c) (ae_of_all _ hpt)).trans ?_
    rw [integral_const_mul,hQ.2.2.2.1,mul_one]
  have g₃ := abs_le.mp g₁
  have g₄ := abs_le.mp g₂
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- The momentum of almost every cloud in the limit is the initial one. -/
theorem still_limit {P : ∀ k, ℝ → Law (n k + 2)} {B : ℕ → Kernel} {g : Density} (h0 : Starts f₀ (fun k => P k 0))
    (hH : ∀ k, Herd (B k) g (P k)) (hE : energy f₀ + 1 ≤ E) {t : ℝ} (ht : 0 ≤ t)
    (hR : Tendsto (fun k => cloudLaw (P k t)) atTop (𝓝 R))
    (hw : ∀ᵐ μ : Cloud ∂(R : Measure Cloud), warmth μ ≤ ENNReal.ofReal (energy f₀)) :
    ∀ᵐ μ : Cloud ∂(R : Measure Cloud), (∫ v, v ∂(μ : Measure Vel)) = momentum f₀ := by
  let μ₀ := seed f₀ h0.state
  have hf := h0.state.1
  have he0 : 0 ≤ energy f₀ := integral_nonneg fun v => mul_nonneg (by positivity) (hf.2.1 v)
  have hE0 : 0 ≤ E := by linarith
  have hw0 : warmth μ₀ = ENNReal.ofReal (energy f₀) := warmth_density hf (densityLaw_prob hf h0.state.2.1)
  have hsp := spill_limit h0 hE
  have hs (k) := (hH k).sym t ht
  have comp (e : Vel) : ∀ᵐ μ : Cloud ∂(R : Measure Cloud), Kac.avg (fun v => inner ℝ v e) μ = Kac.avg (fun v => inner ℝ v e) μ₀ := by
    let a := Kac.avg (fun v => inner ℝ v e) μ₀
    let c := ‖e‖^2*(2*E + 2*energy f₀)
    have hlim (K : ℝ) (hK : 0 < K) : (∫ μ, |Kac.avg (lean e K) μ - a| ∂(R : Measure Cloud)) ≤ ‖e‖^2*(2*E + energy f₀)/K := by
      have hc := avg_continuous (lean_cont e K) (lean_bdd e hK.le)
      have hχ : Continuous (fun μ : Cloud => |Kac.avg (lean e K) μ - a|) := (hc.sub continuous_const).abs
      have hb (μ : Cloud) : |(|Kac.avg (lean e K) μ - a|)| ≤ K+|a| := by
        rw [abs_abs]
        exact (abs_sub _ _).trans (add_le_add (avg_abs (lean_bdd e hK.le) _) le_rfl)
      have l₁ := average_limit hs hR hχ ⟨_,hb⟩
      have l₂ := average_limit h0.sym h0.point hχ ⟨_,hb⟩
      have e₂ : (∫ μ, |Kac.avg (lean e K) μ - a| ∂(pointLaw μ₀ : Measure Cloud)) = |Kac.avg (lean e K) μ₀ - a| := integral_dirac _ _
      change Tendsto _ _ (𝓝 (∫ μ, |Kac.avg (lean e K) μ - a| ∂(pointLaw μ₀ : Measure Cloud))) at l₂
      rw [e₂] at l₂
      have l₃ : Tendsto (fun k => 2*(‖e‖^2*E/K) + 2*((K+|a|)*spill E (P k 0))) atTop (𝓝 (2*(‖e‖^2*E/K) + 2*((K+|a|)*0))) :=
        tendsto_const_nhds.add ((hsp.const_mul _).const_mul _)
      have h₁ : (∫ μ, |Kac.avg (lean e K) μ - a| ∂(R : Measure Cloud)) ≤ |Kac.avg (lean e K) μ₀ - a| + (2*(‖e‖^2*E/K) + 2*((K+|a|)*0)) := by
        refine le_of_tendsto_of_tendsto' l₁ (l₂.add l₃) fun k => ?_
        have a₁ := abs_le.mp (sway_near (hs k) e hE0 a hK)
        have a₂ := abs_le.mp (sway_near (h0.sym k) e hE0 a hK)
        rw [sway_same (hH k) e E a ht,spill_same (hH k) E ht] at a₁
        linarith
      have h₂ : |Kac.avg (lean e K) μ₀ - a| ≤ ‖e‖^2*energy f₀/K := by
        rw [abs_sub_comm]
        exact lean_near e hK he0 hw0.le
      refine h₁.trans ((add_le_add h₂ le_rfl).trans (le_of_eq ?_))
      ring
    have hm : Measurable (fun μ : Cloud => |Kac.avg (fun v => inner ℝ v e) μ - a|) :=
      ((avg_meas (by fun_prop)).sub_const a).abs
    have hz : (∫⁻ μ, ENNReal.ofReal |Kac.avg (fun v => inner ℝ v e) μ - a| ∂(R : Measure Cloud)) = 0 := by
      have h₁ (j : ℕ) : (∫⁻ μ, ENNReal.ofReal |Kac.avg (fun v => inner ℝ v e) μ - a| ∂(R : Measure Cloud)) ≤
          ENNReal.ofReal (c*(1/((j:ℝ)+1))) := by
        have hK : 0 < (j:ℝ)+1 := by positivity
        have hc := avg_continuous (lean_cont e ((j:ℝ)+1)) (lean_bdd e hK.le)
        have hi : Integrable (fun μ : Cloud => |Kac.avg (lean e ((j:ℝ)+1)) μ - a|) (R : Measure Cloud) :=
          Integrable.of_bound ((hc.measurable.sub_const a).abs).aestronglyMeasurable ((j:ℝ)+1+|a|) (ae_of_all _ fun μ => by
            rw [Real.norm_eq_abs,abs_abs]
            exact (abs_sub _ _).trans (add_le_add (avg_abs (lean_bdd e hK.le) _) le_rfl))
        have h₂ : (∫⁻ μ, ENNReal.ofReal |Kac.avg (fun v => inner ℝ v e) μ - a| ∂(R : Measure Cloud)) ≤
            ∫⁻ μ, ENNReal.ofReal (|Kac.avg (lean e ((j:ℝ)+1)) μ - a| + ‖e‖^2*energy f₀/((j:ℝ)+1)) ∂(R : Measure Cloud) := by
          refine lintegral_mono_ae ?_
          filter_upwards [hw] with μ hμ
          refine ENNReal.ofReal_le_ofReal ?_
          have a₁ := abs_le.mp (lean_near e hK he0 hμ)
          have a₂ := abs_le.mp (le_refl |Kac.avg (lean e ((j:ℝ)+1)) μ - a|)
          exact abs_le.mpr ⟨by linarith,by linarith⟩
        refine h₂.trans ?_
        have hx : 0 ≤ ‖e‖^2*energy f₀/((j:ℝ)+1) := div_nonneg (mul_nonneg (sq_nonneg _) he0) hK.le
        have hi' : Integrable (fun μ : Cloud => |Kac.avg (lean e ((j:ℝ)+1)) μ - a| + ‖e‖^2*energy f₀/((j:ℝ)+1)) (R : Measure Cloud) :=
          hi.add (integrable_const _)
        rw [← ofReal_integral_eq_lintegral_ofReal hi' (ae_of_all _ fun μ => add_nonneg (abs_nonneg _) hx),
          integral_add hi (integrable_const _)]
        refine ENNReal.ofReal_le_ofReal ?_
        simp only [integral_const,probReal_univ,one_smul]
        refine (add_le_add (hlim _ hK) le_rfl).trans (le_of_eq ?_)
        simp only [c]
        ring
      have h₂ : Tendsto (fun j : ℕ => ENNReal.ofReal (c*(1/((j:ℝ)+1)))) atTop (𝓝 0) := by
        have := (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul c)
        rwa [mul_zero,ENNReal.ofReal_zero] at this
      exact le_antisymm (ge_of_tendsto' h₂ h₁) bot_le
    filter_upwards [(lintegral_eq_zero_iff hm.ennreal_ofReal).mp hz] with μ hμ
    have h₁ : |Kac.avg (fun v => inner ℝ v e) μ - a| ≤ 0 := ENNReal.ofReal_eq_zero.mp hμ
    exact sub_eq_zero.mp (abs_nonpos_iff.mp h₁)
  have hmom : (∫ v, v ∂(μ₀ : Measure Vel)) = momentum f₀ := by
    change (∫ v, v ∂densityLaw f₀) = _
    rw [densityLaw,integral_withDensity_eq_integral_toReal_smul hf.1.ennreal_ofReal (ae_of_all _ fun v => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    simp only [ENNReal.toReal_ofReal (hf.2.1 v)]
  have hid {μ : Cloud} (h : warmth μ ≤ ENNReal.ofReal (energy f₀)) : Integrable (fun v : Vel => v) (μ : Measure Vel) := by
    have h2 : Integrable (fun v : Vel => ‖v‖^2) (μ : Measure Vel) := by
      refine ⟨by fun_prop,?_⟩
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun v => sq_nonneg _)]
      exact h.trans_lt ENNReal.ofReal_lt_top
    refine ((integrable_const (1:ℝ)).add h2).mono' measurable_id.aestronglyMeasurable (ae_of_all _ fun v => ?_)
    change ‖v‖ ≤ 1 + ‖v‖^2
    nlinarith [sq_nonneg (‖v‖-1)]
  have hav {μ : Cloud} (h : warmth μ ≤ ENNReal.ofReal (energy f₀)) (e : Vel) :
      Kac.avg (fun v => inner ℝ v e) μ = inner ℝ (∫ v, v ∂(μ : Measure Vel)) e := by
    unfold Kac.avg
    simp_rw [real_inner_comm e]
    exact integral_inner (hid h) e
  have hall : ∀ᵐ μ : Cloud ∂(R : Measure Cloud), ∀ i : Fin 3,
      Kac.avg (fun v => inner ℝ v (EuclideanSpace.single i (1:ℝ))) μ = Kac.avg (fun v => inner ℝ v (EuclideanSpace.single i (1:ℝ))) μ₀ :=
    ae_all_iff.mpr fun i => comp _
  filter_upwards [hw,hall] with μ h₁ h₂
  rw [← hmom]
  ext i
  have h₃ := h₂ i
  rw [hav h₁,hav hw0.le] at h₃
  simpa [EuclideanSpace.inner_single_right] using h₃

end Kinetic.NoCut
end
