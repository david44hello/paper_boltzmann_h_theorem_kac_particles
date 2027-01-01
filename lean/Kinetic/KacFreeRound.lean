module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacFreeSphere
public import Kinetic.WeakBoltzmann

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac.Free
open Weak

/-- The size of all small caps with one radius. -/
def capSize (s : ℝ) : ℝ≥0∞ :=
  ∫⁻ θ in Ioo (0:ℝ) Real.pi, ENNReal.ofReal ((Iio s).indicator (fun _ => 1) θ * Real.sin θ / 2)

theorem cap_pos {s : ℝ} (hs : 0 < s) : 0 < capSize s := by
  have hm : Measurable fun θ : ℝ => ENNReal.ofReal ((Iio s).indicator (fun _ => (1:ℝ)) θ * Real.sin θ / 2) :=
    (((measurable_const.indicator measurableSet_Iio).mul Real.measurable_sin).div_const 2).ennreal_ofReal
  unfold capSize
  rw [setLIntegral_pos_iff hm]
  have hm0 : 0 < min s Real.pi := lt_min hs Real.pi_pos
  refine lt_of_lt_of_le ?_ (measure_mono (s := Ioo 0 (min s Real.pi)) fun θ hθ => ?_)
  · rw [Real.volume_Ioo,sub_zero]
    exact ENNReal.ofReal_pos.mpr hm0
  · have h₁ : θ < s := hθ.2.trans_le (min_le_left _ _)
    have h₂ : θ < Real.pi := hθ.2.trans_le (min_le_right _ _)
    have h₃ := Real.sin_pos_of_pos_of_lt_pi hθ.1 h₂
    refine ⟨?_,hθ.1,h₂⟩
    rw [Function.mem_support,indicator_of_mem (show θ ∈ Iio s from h₁),one_mul]
    exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'

theorem cap_le (μ : Direction) (s : ℝ) : capSize s ≤ sphereLaw {τ | ‖τ.val - μ.val‖ < s} := by
  have hμ : μ.val ≠ 0 := fun h0 => by
    have := unit_len μ
    rw [h0,norm_zero] at this
    exact zero_ne_one this
  have h₁ := Graze.sphere_angle (g := (Iio s).indicator fun _ => 1) (measurable_const.indicator measurableSet_Iio)
    (fun θ => indicator_nonneg (fun _ _ => zero_le_one) θ) hμ
  have hS : MeasurableSet {τ : Direction | ‖τ.val - μ.val‖ < s} := measurableSet_lt (by fun_prop) measurable_const
  unfold capSize
  rw [← h₁,← lintegral_indicator_one hS]
  refine lintegral_mono fun τ => ?_
  by_cases hτ : angle μ.val τ ∈ Iio s
  · have h₂ : ‖τ.val - μ.val‖ ≤ angle μ.val τ := by
      have := Graze.step_norm μ.val τ
      rw [unit_len,mul_one] at this
      simpa [Graze.step,unit_len] using this
    rw [indicator_of_mem hτ,indicator_of_mem (show τ ∈ {τ : Direction | ‖τ.val - μ.val‖ < s} from h₂.trans_lt hτ)]
    simp
  · rw [indicator_of_notMem hτ]
    simp

/-- The middle of two directions. -/
theorem middle {σ τ : Direction} (h : inner ℝ σ.val τ.val ≠ -1) : ∃ μ : Direction,
    ‖σ.val - μ.val‖^2 ≤ ‖σ.val - τ.val‖^2/2 ∧ ‖μ.val - τ.val‖^2 ≤ ‖σ.val - τ.val‖^2/2 := by
  let c : ℝ := inner ℝ σ.val τ.val
  have hc := abs_le.mp (abs_real_inner_le_norm σ.val τ.val)
  rw [unit_len,unit_len,mul_one] at hc
  have hc1 : -1 < c := lt_of_le_of_ne hc.1 (Ne.symm h)
  let s : Vel := σ.val + τ.val
  have hs2 : ‖s‖^2 = 2*(1+c) := by
    simp only [s,norm_add_sq_real,unit_len]
    ring
  have hs0 : 0 < ‖s‖ := by
    rcases (norm_nonneg s).eq_or_lt with h0|h0
    · rw [← h0] at hs2
      norm_num at hs2
      linarith
    · exact h0
  have hs : s ≠ 0 := norm_pos_iff.mp hs0
  have hd : ‖σ.val - τ.val‖^2 = 2*(1-c) := by
    simp only [norm_sub_sq_real,unit_len]
    ring
  have hle : ‖s‖ ≤ 2 := by
    have := norm_add_le σ.val τ.val
    rw [unit_len,unit_len] at this
    linarith
  have hμ : (unitDir s).val = ‖s‖⁻¹ • s := by
    change unitVel s = _
    rw [unitVel,if_neg hs]
  have hi₁ : inner ℝ σ.val s = 1+c := by
    simp only [s,inner_add_right,real_inner_self_eq_norm_sq,unit_len]
    ring
  have hi₂ : inner ℝ s τ.val = 1+c := by
    simp only [s,inner_add_left,real_inner_self_eq_norm_sq,unit_len]
    ring
  have key : 2 - 2*(‖s‖⁻¹*(1+c)) ≤ 2*(1-c)/2 := by
    have e : ‖s‖⁻¹*(1+c) = ‖s‖/2 := by
      have : (1+c) = ‖s‖^2/2 := by linarith
      rw [this]
      field_simp
    rw [e]
    nlinarith
  refine ⟨unitDir s,?_,?_⟩
  · rw [hd,norm_sub_sq_real,unit_len,unit_len,hμ,inner_smul_right,hi₁]
    linarith
  · rw [hd,norm_sub_sq_real,unit_len,unit_len,hμ,inner_smul_left,hi₂]
    simp only [conj_trivial]
    linarith

/-- The mean oscillation between directions that are close. -/
def sway (r : ℝ) (φ : Direction → ℝ) : ℝ≥0∞ :=
  ∫⁻ σ, ∫⁻ τ, {x : Direction × Direction | ‖x.1.val - x.2.val‖ < r}.indicator
    (fun x => ENNReal.ofReal |φ x.1 - φ x.2|) (σ,τ) ∂sphereLaw ∂sphereLaw

theorem near_meas (r : ℝ) : MeasurableSet {x : Direction × Direction | ‖x.1.val - x.2.val‖ < r} :=
  measurableSet_lt (by fun_prop) measurable_const

theorem sway_meas (r : ℝ) {φ : Direction → ℝ} (hφ : Measurable φ) :
    Measurable ({x : Direction × Direction | ‖x.1.val - x.2.val‖ < r}.indicator
      (fun x => ENNReal.ofReal |φ x.1 - φ x.2|)) :=
  (((hφ.comp measurable_fst).sub (hφ.comp measurable_snd)).abs.ennreal_ofReal).indicator (near_meas r)

/-- One step of the chain: the oscillation at a larger distance. -/
theorem sway_step {r : ℝ} (hr : 0 < r) : ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ φ : Direction → ℝ, Measurable φ →
    sway (6/5*r) φ ≤ C * sway r φ := by
  haveI := sphere_prob
  let m := capSize (3/20*r)
  have hm0 : 0 < m := cap_pos (by positivity)
  have hmt : m ≠ ⊤ := ((cap_le (unitDir 0) (3/20*r)).trans prob_le_one |>.trans_lt ENNReal.one_lt_top).ne
  refine ⟨m⁻¹ * 2,ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr hm0) (by norm_num),fun φ hφ => ?_⟩
  let K := {x : Direction × Direction | ‖x.1.val - x.2.val‖ < r}.indicator (fun x => ENNReal.ofReal |φ x.1 - φ x.2|)
  have hK : Measurable K := sway_meas r hφ
  have hpt (σ : Direction) : ∀ᵐ τ ∂sphereLaw, {x : Direction × Direction | ‖x.1.val - x.2.val‖ < 6/5*r}.indicator
      (fun x => ENNReal.ofReal |φ x.1 - φ x.2|) (σ,τ) ≤ m⁻¹ * ∫⁻ μ, (K (σ,μ) + K (μ,τ)) ∂sphereLaw := by
    have hne : ∀ᵐ τ ∂sphereLaw, inner ℝ σ.val τ.val ≠ -1 := measure_mono_null
      (fun τ hτ => not_not.mp hτ) (point_null σ (-1))
    filter_upwards [hne] with τ hτ
    by_cases hd : ‖σ.val - τ.val‖ < 6/5*r
    · rw [indicator_of_mem (show (σ,τ) ∈ {x : Direction × Direction | ‖x.1.val - x.2.val‖ < 6/5*r} from hd)]
      obtain ⟨μ,h₁,h₂⟩ := middle hτ
      have hq : ‖σ.val - τ.val‖^2 ≤ (6/5*r)^2 := pow_le_pow_left₀ (norm_nonneg _) hd.le 2
      have hb₁ : ‖σ.val - μ.val‖ ≤ 17/20*r := by
        refine le_of_sq_le_sq ?_ (by positivity)
        nlinarith [sq_nonneg r]
      have hb₂ : ‖μ.val - τ.val‖ ≤ 17/20*r := by
        refine le_of_sq_le_sq ?_ (by positivity)
        nlinarith [sq_nonneg r]
      let S : Set Direction := {ν | ‖ν.val - μ.val‖ < 3/20*r}
      have hSm : MeasurableSet S := measurableSet_lt (by fun_prop) measurable_const
      have hle : ∀ ν ∈ S, ENNReal.ofReal |φ σ - φ τ| ≤ K (σ,ν) + K (ν,τ) := by
        intro ν hν
        have hν' : ‖ν.val - μ.val‖ < 3/20*r := hν
        have a₁ : ‖σ.val - ν.val‖ < r := by
          have := norm_sub_le (σ.val - μ.val) (ν.val - μ.val)
          rw [sub_sub_sub_cancel_right] at this
          linarith
        have a₂ : ‖ν.val - τ.val‖ < r := by
          have := norm_add_le (ν.val - μ.val) (μ.val - τ.val)
          rw [sub_add_sub_cancel] at this
          linarith
        simp only [K]
        rw [indicator_of_mem (show (σ,ν) ∈ {x : Direction × Direction | ‖x.1.val - x.2.val‖ < r} from a₁),
          indicator_of_mem (show (ν,τ) ∈ {x : Direction × Direction | ‖x.1.val - x.2.val‖ < r} from a₂),
          ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (abs_sub_le _ _ _)
      have h₃ : ENNReal.ofReal |φ σ - φ τ| * m ≤ ∫⁻ ν, (K (σ,ν) + K (ν,τ)) ∂sphereLaw := by
        calc _ ≤ ENNReal.ofReal |φ σ - φ τ| * sphereLaw S := mul_le_mul_of_nonneg_left (cap_le μ _) (by positivity)
          _ = ∫⁻ _ in S, ENNReal.ofReal |φ σ - φ τ| ∂sphereLaw := (setLIntegral_const _ _).symm
          _ ≤ ∫⁻ ν in S, (K (σ,ν) + K (ν,τ)) ∂sphereLaw := setLIntegral_mono' hSm hle
          _ ≤ _ := setLIntegral_le_lintegral _ _
      rw [mul_comm m⁻¹]
      rw [← div_eq_mul_inv,ENNReal.le_div_iff_mul_le (Or.inl hm0.ne') (Or.inl hmt)]
      exact h₃
    · rw [indicator_of_notMem (show (σ,τ) ∉ {x : Direction × Direction | ‖x.1.val - x.2.val‖ < 6/5*r} from hd)]
      exact bot_le
  have hmi : m⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hm0.ne'
  have hK₁ (σ : Direction) : Measurable fun x : Direction × Direction => K (σ,x.2) :=
    hK.comp (measurable_const.prodMk measurable_snd)
  have hK₂ : Measurable fun x : Direction × Direction => K (x.2,x.1) := hK.comp measurable_swap
  have hin (σ : Direction) : (∫⁻ τ, ∫⁻ μ, (K (σ,μ) + K (μ,τ)) ∂sphereLaw ∂sphereLaw) =
      (∫⁻ μ, K (σ,μ) ∂sphereLaw) + ∫⁻ τ, ∫⁻ μ, K (μ,τ) ∂sphereLaw ∂sphereLaw := by
    have h₁ (τ : Direction) : (∫⁻ μ, (K (σ,μ) + K (μ,τ)) ∂sphereLaw) =
        (∫⁻ μ, K (σ,μ) ∂sphereLaw) + ∫⁻ μ, K (μ,τ) ∂sphereLaw :=
      lintegral_add_left (hK.comp measurable_prodMk_left) _
    simp only [h₁]
    rw [lintegral_add_left measurable_const]
    simp
  have hsym : (∫⁻ τ, ∫⁻ μ, K (μ,τ) ∂sphereLaw ∂sphereLaw) = sway r φ :=
    lintegral_lintegral_swap (f := fun τ μ => K (μ,τ)) hK₂.aemeasurable
  calc sway (6/5*r) φ ≤ ∫⁻ σ, ∫⁻ τ, m⁻¹ * ∫⁻ μ, (K (σ,μ) + K (μ,τ)) ∂sphereLaw ∂sphereLaw ∂sphereLaw :=
        lintegral_mono fun σ => lintegral_mono_ae (hpt σ)
    _ = m⁻¹ * ∫⁻ σ, ((∫⁻ μ, K (σ,μ) ∂sphereLaw) + sway r φ) ∂sphereLaw := by
        rw [← lintegral_const_mul' _ _ hmi]
        refine lintegral_congr fun σ => ?_
        rw [lintegral_const_mul' _ _ hmi,hin σ,hsym]
    _ = m⁻¹ * (sway r φ + sway r φ) := by
        rw [lintegral_add_right _ measurable_const]
        simp only [lintegral_const,measure_univ,mul_one]
        rfl
    _ = m⁻¹ * 2 * sway r φ := by ring

/-- The whole oscillation on the sphere is controlled by the one between close directions. -/
theorem sway_all {r : ℝ} (hr : 0 < r) : ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ φ : Direction → ℝ, Measurable φ →
    (∫⁻ σ, ∫⁻ τ, ENNReal.ofReal |φ σ - φ τ| ∂sphereLaw ∂sphereLaw) ≤ C * sway r φ := by
  have key (j : ℕ) : ∀ r : ℝ, 0 < r → 2 < (6/5:ℝ)^j * r → ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ φ : Direction → ℝ, Measurable φ →
      (∫⁻ σ, ∫⁻ τ, ENNReal.ofReal |φ σ - φ τ| ∂sphereLaw ∂sphereLaw) ≤ C * sway r φ := by
    induction j with
    | zero =>
      intro r _ h
      refine ⟨1,ENNReal.one_lt_top,fun φ _ => ?_⟩
      rw [one_mul]
      refine lintegral_mono fun σ => lintegral_mono fun τ => ?_
      have : ‖σ.val - τ.val‖ < r := by
        have := norm_sub_le σ.val τ.val
        rw [unit_len,unit_len] at this
        simp only [pow_zero,one_mul] at h
        linarith
      rw [indicator_of_mem (show (σ,τ) ∈ {x : Direction × Direction | ‖x.1.val - x.2.val‖ < r} from this)]
    | succ j ih =>
      intro r hr h
      obtain ⟨C,hC,h₁⟩ := ih (6/5*r) (by positivity) (by rw [pow_succ] at h; linarith)
      obtain ⟨D,hD,h₂⟩ := sway_step hr
      refine ⟨C*D,ENNReal.mul_lt_top hC hD,fun φ hφ => ?_⟩
      rw [mul_assoc]
      exact (h₁ φ hφ).trans (mul_le_mul_of_nonneg_left (h₂ φ hφ) (by positivity))
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (2/r) (by norm_num : (1:ℝ) < 6/5)
  exact key j r hr (by rwa [div_lt_iff₀ hr] at hj)

end Kinetic.Kac.Free
end
