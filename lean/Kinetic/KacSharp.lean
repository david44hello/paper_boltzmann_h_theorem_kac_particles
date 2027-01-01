module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacFuel

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Kinetic.Weak
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac

/-! ### Tests of laws as functions on the clouds -/

theorem lawTest_cont {Φ : Distribution → ℝ} (h : LawTest Φ) : Continuous (fun μ : Cloud => Φ (μ : Measure Vel)) := by
  refine continuous_iff_seqContinuous.mpr fun u ν hu => ?_
  refine h.2 (fun n => (u n : Measure Vel)) (ν : Measure Vel) (fun n => (u n).2) ν.2 fun φ hφ hb => ?_
  obtain ⟨c,hc⟩ := hb
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hu (BoundedContinuousFunction.ofNormedAddCommGroup φ hφ c hc)

/-- A probability measure as a cloud. -/
def pack (m : Distribution) (h : IsProbabilityMeasure m) : Cloud := ⟨m,h⟩

open Classical in
/-- A bounded continuous function on the clouds as a test of laws. -/
def asTest (χ : Cloud → ℝ) (m : Distribution) : ℝ := if h : IsProbabilityMeasure m then χ (pack m h) else 0

theorem asTest_eq (χ : Cloud → ℝ) (μ : Cloud) : asTest χ (μ : Measure Vel) = χ μ := dif_pos μ.2

theorem asTest_test {χ : Cloud → ℝ} (hχ : Continuous χ) {c : ℝ} (hc : ∀ μ, |χ μ| ≤ c) : LawTest (asTest χ) := by
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc (cloud (n := 0) 0))
  refine ⟨⟨c,fun m => ?_⟩,fun μ ν hμ hν hn => ?_⟩
  · unfold asTest
    split_ifs
    · exact hc _
    · rw [abs_zero]; exact hc0
  · have h : Tendsto (fun n => pack (μ n) (hμ n)) atTop (𝓝 (pack ν hν)) :=
      ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f => hn f f.continuous ⟨‖f‖,fun x => f.norm_coe_le_norm x⟩
    have h₁ := (hχ.tendsto (pack ν hν)).comp h
    have e (m : Distribution) (hm : IsProbabilityMeasure m) : asTest χ m = χ (pack m hm) := dif_pos hm
    simp only [e _ (hμ _),e _ hν]
    exact h₁

variable {f₀ : Density} {n : ℕ → ℕ}

/-- The cloud of the initial state. -/
def seed (f₀ : Density) (h : ProbState f₀) : Cloud := ⟨densityLaw f₀,densityLaw_prob h.1 h.2.1⟩

def pointLaw (μ : Cloud) : ProbabilityMeasure Cloud := ⟨Measure.dirac μ,inferInstance⟩

theorem Starts.point {A : ∀ k, Law (n k + 2)} (h : Starts f₀ A) :
    Tendsto (fun k => cloudLaw (A k)) atTop (𝓝 (pointLaw (seed f₀ h.state))) := by
  refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun χ => ?_
  have hb (μ) : |χ μ| ≤ ‖χ‖ := χ.norm_coe_le_norm μ
  have h₁ := h.law _ (asTest_test χ.continuous hb)
  have e₁ : asTest χ (densityLaw f₀) = χ (seed f₀ h.state) := asTest_eq χ (seed f₀ h.state)
  have e₂ : (∫ μ, χ μ ∂(pointLaw (seed f₀ h.state) : Measure Cloud)) = χ (seed f₀ h.state) := integral_dirac _ _
  rw [e₁] at h₁
  rw [e₂]
  refine h₁.congr fun k => ?_
  rw [cloudLaw_integral (h.sym k) χ.continuous.measurable,microscopic]
  exact integral_congr_ae (ae_of_all _ fun V => congrArg (A k V * ·) (asTest_eq χ (cloud V)))

/-- At the time zero the energy of the empirical measure is close to the one of the limit. -/
theorem Starts.cool {A : ∀ k, Law (n k + 2)} (h : Starts f₀ A) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => lawOf (A k) {V | energy f₀ + ε < (∑ i, ‖V i‖^2) / ((n k + 2 : ℕ) : ℝ)}) atTop (𝓝 0) := by
  have hf := h.state.1
  let μ₀ := seed f₀ h.state
  have hμ₀ (φ : Density) : avg φ μ₀ = ∫ v, φ v * f₀ v := densityLaw_integral hf.1 hf.2.1 φ
  -- the cut energy
  have hT : Tendsto (fun N : ℕ => avg (coolAt N) μ₀) atTop (𝓝 (energy f₀)) := by
    simp_rw [hμ₀]
    refine tendsto_integral_of_dominated_convergence (fun v => ‖v‖^2 * f₀ v)
      (fun N => ((coolAt_cont N).measurable.mul hf.1).aestronglyMeasurable) hf.2.2.2 (fun N => ae_of_all _ fun v => ?_) (ae_of_all _ fun v => ?_)
    · rw [Real.norm_of_nonneg (mul_nonneg (coolAt_nn N v) (hf.2.1 v))]
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) (hf.2.1 v)
    · refine Tendsto.mul_const _ (tendsto_const_nhds.congr' ?_)
      obtain ⟨N₀,hN₀⟩ := exists_nat_ge (‖v‖^2)
      filter_upwards [eventually_ge_atTop N₀] with N hN
      exact (min_eq_left (hN₀.trans (by exact_mod_cast hN))).symm
  have hTle (N : ℕ) : avg (coolAt N) μ₀ ≤ energy f₀ := by
    rw [hμ₀]
    refine integral_mono_of_nonneg (ae_of_all _ fun v => mul_nonneg (coolAt_nn N v) (hf.2.1 v)) hf.2.2.2 (ae_of_all _ fun v => ?_)
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (hf.2.1 v)
  let D (N k : ℕ) := (energyN (A k) - ∫ V, avg (coolAt N) (cloud V) * A k V) + ∫ V, |avg (coolAt N) (cloud V) - avg (coolAt N) μ₀| * A k V
  have hDlim (N : ℕ) : Tendsto (D N) atTop (𝓝 ((energy f₀ - avg (coolAt N) μ₀) + 0)) := by
    have hc := avg_continuous (coolAt_cont N) (coolAt_bdd N)
    have hb (μ : Cloud) : |avg (coolAt N) μ| ≤ N := by
      have := norm_integral_le_of_norm_le_const (μ := (μ : Measure Vel)) (f := coolAt N) (ae_of_all _ (coolAt_bdd N))
      rwa [probReal_univ,mul_one] at this
    have h₁ := law_limit h.sym h.point hc hb
    have h₂ := law_limit h.sym h.point (Ψ := fun μ => |avg (coolAt N) μ - avg (coolAt N) μ₀|) (hc.sub continuous_const).abs (a := N+N) fun μ => by
      rw [abs_abs]
      have a₁ := abs_le.mp (hb μ)
      have a₂ := abs_le.mp (hb μ₀)
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    have e₁ : (∫ μ, avg (coolAt N) μ ∂(pointLaw μ₀ : Measure Cloud)) = avg (coolAt N) μ₀ := integral_dirac _ _
    have e₂ : (∫ μ, |avg (coolAt N) μ - avg (coolAt N) μ₀| ∂(pointLaw μ₀ : Measure Cloud)) = 0 := by
      refine (integral_dirac _ _).trans ?_
      simp
    change Tendsto _ _ (𝓝 (∫ μ, avg (coolAt N) μ ∂(pointLaw μ₀ : Measure Cloud))) at h₁
    change Tendsto _ _ (𝓝 (∫ μ, |avg (coolAt N) μ - avg (coolAt N) μ₀| ∂(pointLaw μ₀ : Measure Cloud))) at h₂
    rw [e₁] at h₁
    rw [e₂] at h₂
    exact (h.heat.sub h₁).add h₂
  have hbound (N k : ℕ) : lawOf (A k) {V | energy f₀ + ε < (∑ i, ‖V i‖^2) / ((n k + 2 : ℕ) : ℝ)} ≤ ENNReal.ofReal (D N k / ε) := by
    have hNk := number_pos (n k)
    have hc := (avg_continuous (coolAt_cont N) (coolAt_bdd N)).measurable.comp (cloud_meas (n := n k))
    have hb (V : State (n k + 2)) : |avg (coolAt N) (cloud V)| ≤ N := by
      have := norm_integral_le_of_norm_le_const (μ := ((cloud V : Cloud) : Measure Vel)) (f := coolAt N) (ae_of_all _ (coolAt_bdd N))
      rwa [probReal_univ,mul_one] at this
    let F (V : State (n k + 2)) : ℝ := ((∑ i, ‖V i‖^2) / ((n k + 2 : ℕ) : ℝ) - avg (coolAt N) (cloud V)) + |avg (coolAt N) (cloud V) - avg (coolAt N) μ₀|
    have hle (V : State (n k + 2)) : avg (coolAt N) (cloud V) ≤ (∑ i, ‖V i‖^2) / ((n k + 2 : ℕ) : ℝ) := by
      rw [avg_cloud]
      exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => min_le_left _ _) hNk.le
    have hF0 (V) : 0 ≤ F V := add_nonneg (by linarith [hle V]) (abs_nonneg _)
    have hFm : Measurable F := ((energy_meas.div_const _).sub hc).add (hc.sub_const _).abs
    have i₁ : Integrable (fun V => (∑ i, ‖V i‖^2) / ((n k + 2 : ℕ) : ℝ) * A k V) :=
      ((h.fin k).1.div_const ((n k + 2 : ℕ) : ℝ)).congr (ae_of_all _ fun V => by ring)
    have i₂ : Integrable (fun V => avg (coolAt N) (cloud V) * A k V) :=
      (h.sym k).2.2.1.bdd_mul (c := N) hc.aestronglyMeasurable (ae_of_all _ hb)
    have i₃ : Integrable (fun V => |avg (coolAt N) (cloud V) - avg (coolAt N) μ₀| * A k V) :=
      (h.sym k).2.2.1.bdd_mul (c := N + |avg (coolAt N) μ₀|) (hc.sub_const _).abs.aestronglyMeasurable (ae_of_all _ fun V => by
        rw [Real.norm_eq_abs,abs_abs]
        exact (abs_sub _ _).trans (add_le_add (hb V) le_rfl))
    have hval : (∫ V, F V * A k V) = D N k := by
      have e : (fun V => F V * A k V) = fun V => ((∑ i, ‖V i‖^2) / ((n k + 2 : ℕ) : ℝ) * A k V - avg (coolAt N) (cloud V) * A k V) +
          |avg (coolAt N) (cloud V) - avg (coolAt N) μ₀| * A k V := by funext V; simp only [F]; ring
      have i₁₂ : Integrable (fun V => (∑ i, ‖V i‖^2) / ((n k + 2 : ℕ) : ℝ) * A k V - avg (coolAt N) (cloud V) * A k V) := i₁.sub i₂
      rw [e,integral_add i₁₂ i₃,integral_sub i₁ i₂]
      congr 2
      rw [energyN,← integral_div]
      exact integral_congr_ae (ae_of_all _ fun V => by ring)
    have hset : {V | energy f₀ + ε < (∑ i, ‖V i‖^2) / ((n k + 2 : ℕ) : ℝ)} ⊆ {V | ENNReal.ofReal ε ≤ ENNReal.ofReal (F V)} := by
      intro V hV
      refine ENNReal.ofReal_le_ofReal ?_
      have h₁ := le_abs_self (avg (coolAt N) (cloud V) - avg (coolAt N) μ₀)
      have h₂ := hTle N
      have h₃ : energy f₀ + ε < (∑ i, ‖V i‖^2) / ((n k + 2 : ℕ) : ℝ) := hV
      simp only [F]
      linarith
    refine (measure_mono hset).trans ((meas_ge_le_lintegral_div hFm.ennreal_ofReal.aemeasurable (ENNReal.ofReal_pos.mpr hε).ne' ENNReal.ofReal_ne_top).trans ?_)
    have e₂ : (∫⁻ V, ENNReal.ofReal (F V) ∂lawOf (A k)) = ENNReal.ofReal (D N k) := by
      have hr := lawOf_real (h.sym k) hFm hF0
      rw [hval] at hr
      have hfin : (∫⁻ V, ENNReal.ofReal (F V) ∂lawOf (A k)) ≠ ⊤ := by
        have hi : Integrable (fun V => F V * A k V) :=
          ((i₁.sub i₂).add i₃).congr (ae_of_all _ fun V => by simp only [Pi.add_apply,Pi.sub_apply,F]; ring)
        have := lintegral_withDensity_eq_lintegral_mul (volume : Measure (State (n k + 2))) (h.sym k).1.ennreal_ofReal hFm.ennreal_ofReal
        rw [lawOf,this]
        have e₃ (V) : (((fun V => ENNReal.ofReal (A k V)) * fun V => ENNReal.ofReal (F V)) V) = ENNReal.ofReal (F V * A k V) := by
          rw [ENNReal.ofReal_mul (hF0 V)]; exact mul_comm (ENNReal.ofReal (A k V)) (ENNReal.ofReal (F V))
        simp_rw [e₃]
        exact ((hasFiniteIntegral_iff_ofReal (ae_of_all _ fun V => mul_nonneg (hF0 V) ((h.sym k).2.1 V))).mp hi.2).ne
      rw [hr,ENNReal.ofReal_toReal hfin]
    rw [e₂,ENNReal.ofReal_div_of_pos hε]
  refine ENNReal.tendsto_nhds_zero.mpr fun η hη => ?_
  by_cases htop : η = ⊤
  · exact Eventually.of_forall fun k => by rw [htop]; exact le_top
  have he : 0 < η.toReal := ENNReal.toReal_pos hη.ne' htop
  obtain ⟨N,hN⟩ := (hT.eventually (lt_mem_nhds (show energy f₀ - ε*η.toReal/2 < energy f₀ by have := mul_pos hε he; linarith))).exists
  have hlt : (energy f₀ - avg (coolAt N) μ₀) + 0 < ε*η.toReal := by have := mul_pos hε he; linarith
  filter_upwards [(hDlim N).eventually (gt_mem_nhds hlt)] with k hk
  refine (hbound N k).trans ?_
  rw [← ENNReal.ofReal_toReal htop]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_le_iff₀ hε,mul_comm]
  exact hk.le

/-- The energy of the limit clouds is at most the initial one. -/
theorem sharp_warmth {B : ℕ → Kernel} {g : Density} {P : ∀ k, ℝ → Law (n k + 2)} (h : Starts f₀ (fun k => P k 0))
    (hH : ∀ k, Herd (B k) g (P k)) {p : ℕ → ℕ} (hp : Tendsto p atTop atTop) {t : ℝ} (ht : 0 ≤ t) {R : ProbabilityMeasure Cloud}
    (hR : Tendsto (fun k => cloudLaw (P (p k) t)) atTop (𝓝 R)) :
    ∀ᵐ μ : Cloud ∂(R : Measure Cloud), warmth μ ≤ ENNReal.ofReal (energy f₀) := by
  have he0 : 0 ≤ energy f₀ := integral_nonneg fun v => mul_nonneg (by positivity) (h.state.1.2.1 v)
  have hone (ε : ℝ) (hε : 0 < ε) : (R : Measure Cloud) {μ | ¬ warmth μ ≤ ENNReal.ofReal (energy f₀ + ε)} = 0 := by
    have ho : IsOpen {μ : Cloud | ¬ warmth μ ≤ ENNReal.ofReal (energy f₀ + ε)} := (warm_closed _).isOpen_compl
    have h₁ := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hR ho
    have h₂ (k) : (cloudLaw (P (p k) t) : Measure Cloud) {μ | ¬ warmth μ ≤ ENNReal.ofReal (energy f₀ + ε)} =
        lawOf (P (p k) 0) {V | energy f₀ + ε < (∑ i, ‖V i‖^2) / ((n (p k) + 2 : ℕ) : ℝ)} := by
      have hN := number_pos (n (p k))
      rw [cloudLaw_eq ((hH (p k)).sym t ht),Measure.map_apply cloud_meas ho.measurableSet]
      let F (x : Vel × ℝ) : ℝ≥0∞ := {x : Vel × ℝ | energy f₀ + ε < x.2 / ((n (p k) + 2 : ℕ) : ℝ)}.indicator (fun _ => 1) x
      have hFs : MeasurableSet {x : Vel × ℝ | energy f₀ + ε < x.2 / ((n (p k) + 2 : ℕ) : ℝ)} :=
        measurableSet_lt measurable_const (measurable_snd.div_const _)
      have hs := (hH (p k)).same F (measurable_const.indicator hFs) t ht
      have hval (Q : Law (n (p k) + 2)) : (∫⁻ V, F (∑ i, V i,∑ i, ‖V i‖^2) ∂lawOf Q) =
          lawOf Q {V | energy f₀ + ε < (∑ i, ‖V i‖^2) / ((n (p k) + 2 : ℕ) : ℝ)} := by
        have hms : MeasurableSet {V : State (n (p k) + 2) | energy f₀ + ε < (∑ i, ‖V i‖^2) / ((n (p k) + 2 : ℕ) : ℝ)} :=
          measurableSet_lt measurable_const (energy_meas.div_const _)
        rw [← lintegral_indicator_one hms]
        rfl
      rw [hval,hval] at hs
      rw [← hs]
      congr 1
      ext V
      simp only [mem_preimage,mem_setOf_eq,warmth_cloud,not_le]
      rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by linarith)]
    simp_rw [h₂] at h₁
    have h₃ : Tendsto (fun k => lawOf (P (p k) 0) {V | energy f₀ + ε < (∑ i, ‖V i‖^2) / ((n (p k) + 2 : ℕ) : ℝ)}) atTop (𝓝 0) :=
      (h.cool hε).comp hp
    rw [h₃.liminf_eq] at h₁
    exact le_antisymm h₁ bot_le
  have hall : ∀ᵐ μ : Cloud ∂(R : Measure Cloud), ∀ j : ℕ, warmth μ ≤ ENNReal.ofReal (energy f₀ + 1/((j:ℝ)+1)) :=
    ae_all_iff.mpr fun j => ae_iff.mpr (hone _ (by positivity))
  filter_upwards [hall] with μ hμ
  have hl : Tendsto (fun j : ℕ => ENNReal.ofReal (energy f₀ + 1/((j:ℝ)+1))) atTop (𝓝 (ENNReal.ofReal (energy f₀ + 0))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat)
  rw [add_zero] at hl
  exact ge_of_tendsto' hl hμ

end Kinetic.Kac
end
