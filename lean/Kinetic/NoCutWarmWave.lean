module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.NoCutWarmScalar
public import Kinetic.NoCutUniqueWave
public import Kinetic.KacHardMomentum

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Kinetic.Unique Kinetic.Weak Kinetic.Graze
open scoped ENNReal Topology NNReal
namespace Kinetic.NoCut

/-! The Fourier transform near the frequency zero, Maxwell molecules. -/

variable {b : ℝ → ℝ} {f : Path} {E K m s t : ℝ} {u : Density} {a ξ : Vel}

/-- The real and the imaginary part of the Fourier transform around `a`. -/
def even (a : Vel) (u : Density) (ξ : Vel) : ℝ := ∫ v, Real.cos (inner ℝ ξ (v-a)) * u v
def odd (a : Vel) (u : Density) (ξ : Vel) : ℝ := ∫ v, Real.sin (inner ℝ ξ (v-a)) * u v

/-- The defect of the Fourier transform from its second-order polynomial, with a difference quotient. -/
def level (m : ℝ) (a : Vel) (u : Density) (ξ : Vel) : ℝ := even a u ξ - 1 + m^2 * (1 - even a u (m⁻¹ • ξ))

/-- A probability density with the mean `a` and the variance at most `K`. -/
structure Rest (a : Vel) (K : ℝ) (u : Density) : Prop where
  adm : Admissible u
  one : mass u = 1
  mean : momentum u = a
  int : Integrable (fun v => ‖v-a‖^2 * u v)
  var : (∫ v, ‖v-a‖^2 * u v) ≤ K

theorem Rest.nn (h : Rest a K u) : 0 ≤ K :=
  (integral_nonneg fun v => mul_nonneg (sq_nonneg _) (h.adm.2.1 v)).trans h.var

theorem trig_int {g : ℝ → ℝ} (hg : Continuous g) (hb : ∀ x, |g x| ≤ 1) (h : Rest a K u) (ξ : Vel) :
    Integrable (fun v => g (inner ℝ ξ (v-a)) * u v) :=
  h.adm.2.2.1.bdd_mul (hg.comp (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun v => hb _)

theorem trig_cont {g : ℝ → ℝ} (hg : Continuous g) (hb : ∀ x, |g x| ≤ 1) (h : Rest a K u) :
    Continuous fun ξ : Vel => ∫ v, g (inner ℝ ξ (v-a)) * u v := by
  refine continuous_of_dominated (fun ξ => (trig_int hg hb h ξ).aestronglyMeasurable) (bound := u) (fun ξ => ae_of_all _ fun v => ?_)
    h.adm.2.2.1 (ae_of_all _ fun v => ?_)
  · rw [norm_mul,Real.norm_of_nonneg (h.adm.2.1 v)]
    exact mul_le_of_le_one_left (h.adm.2.1 v) (hb _)
  · exact (hg.comp (by fun_prop)).mul continuous_const

theorem even_tone (a : Vel) (u : Density) (ξ : Vel) : tone u ξ (-inner ℝ ξ a) = even a u ξ := by
  unfold tone even wave
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  simp only
  rw [inner_sub_right,sub_eq_add_neg]

theorem inner_sq (ξ v : Vel) : (inner ℝ ξ v)^2 ≤ ‖ξ‖^2 * ‖v‖^2 := by
  rw [← mul_pow,← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm ξ v) 2

theorem even_bounds (h : Rest a K u) (ξ : Vel) : 0 ≤ 1 - even a u ξ ∧ 1 - even a u ξ ≤ K/2 * ‖ξ‖^2 := by
  have hi := trig_int Real.continuous_cos Real.abs_cos_le_one h ξ
  have e : 1 - even a u ξ = ∫ v, (1 - Real.cos (inner ℝ ξ (v-a))) * u v := by
    simp only [sub_mul,one_mul]
    rw [integral_sub h.adm.2.2.1 hi]
    have : (∫ v, u v) = 1 := h.one
    rw [this]
    rfl
  have hi' : Integrable fun v => (1 - Real.cos (inner ℝ ξ (v-a))) * u v := by
    simp only [sub_mul,one_mul]
    exact h.adm.2.2.1.sub hi
  rw [e]
  refine ⟨integral_nonneg fun v => mul_nonneg (by linarith [Real.cos_le_one (inner ℝ ξ (v-a))]) (h.adm.2.1 v),?_⟩
  calc _ ≤ ∫ v, ‖ξ‖^2/2 * (‖v-a‖^2 * u v) := by
        refine integral_mono hi' (h.int.const_mul _) fun v => ?_
        have h₁ := Real.one_sub_sq_div_two_le_cos (x := inner ℝ ξ (v-a))
        have h₂ := inner_sq ξ (v-a)
        have h₃ : 1 - Real.cos (inner ℝ ξ (v-a)) ≤ ‖ξ‖^2/2 * ‖v-a‖^2 := by linarith
        calc _ ≤ ‖ξ‖^2/2 * ‖v-a‖^2 * u v := mul_le_mul_of_nonneg_right h₃ (h.adm.2.1 v)
          _ = _ := by ring
    _ = ‖ξ‖^2/2 * ∫ v, ‖v-a‖^2 * u v := integral_const_mul _ _
    _ ≤ ‖ξ‖^2/2 * K := mul_le_mul_of_nonneg_left h.var (by positivity)
    _ = _ := by ring

/-- The linear part vanishes, because the mean is `a`. -/
theorem mean_zero (h : Rest a K u) (ξ : Vel) : Integrable (fun v => inner ℝ ξ (v-a) * u v) ∧ (∫ v, inner ℝ ξ (v-a) * u v) = 0 := by
  have h₁ := Kac.Hard.momentum_component h.adm ξ
  have e (v : Vel) : inner ℝ ξ (v-a) * u v = inner ℝ v ξ * u v - inner ℝ ξ a * u v := by
    rw [inner_sub_right,real_inner_comm v ξ]
    ring
  simp only [e]
  refine ⟨h₁.1.sub (h.adm.2.2.1.const_mul _),?_⟩
  rw [integral_sub h₁.1 (h.adm.2.2.1.const_mul _),← h₁.2,integral_const_mul,h.mean]
  have : (∫ v, u v) = 1 := h.one
  rw [this,mul_one,real_inner_comm,sub_self]

theorem odd_bound (h : Rest a K u) (ξ : Vel) : |odd a u ξ| ≤ 2*K * ‖ξ‖^2 := by
  have hi := trig_int Real.continuous_sin Real.abs_sin_le_one h ξ
  obtain ⟨h₁,h₂⟩ := mean_zero h ξ
  have e : odd a u ξ = ∫ v, (Real.sin (inner ℝ ξ (v-a)) - inner ℝ ξ (v-a)) * u v := by
    simp only [sub_mul]
    rw [integral_sub hi h₁,h₂,sub_zero]
    rfl
  rw [e,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (h.int.const_mul (2*‖ξ‖^2)) (ae_of_all _ fun v => ?_)).trans ?_
  · rw [norm_mul,Real.norm_of_nonneg (h.adm.2.1 v),Real.norm_eq_abs]
    have h₃ := (sin_gap (inner ℝ ξ (v-a))).trans (mul_le_mul_of_nonneg_left (inner_sq ξ (v-a)) (by norm_num))
    calc _ ≤ 2 * (‖ξ‖^2 * ‖v-a‖^2) * u v := mul_le_mul_of_nonneg_right h₃ (h.adm.2.1 v)
      _ = _ := by ring
  · rw [integral_const_mul]
    calc _ ≤ 2*‖ξ‖^2 * K := mul_le_mul_of_nonneg_left h.var (by positivity)
      _ = _ := by ring

theorem high_low (ξ : Vel) (σ : Direction) : high ξ σ + low ξ σ = ξ := by
  unfold high low
  module

theorem twin_split (h : Rest a K u) (ξ : Vel) (σ : Direction) : twin u ξ σ (-inner ℝ ξ a) =
    even a u (high ξ σ) * even a u (low ξ σ) - odd a u (high ξ σ) * odd a u (low ξ σ) := by
  have c₁ := trig_int Real.continuous_cos Real.abs_cos_le_one h (high ξ σ)
  have c₂ := trig_int Real.continuous_cos Real.abs_cos_le_one h (low ξ σ)
  have s₁ := trig_int Real.continuous_sin Real.abs_sin_le_one h (high ξ σ)
  have s₂ := trig_int Real.continuous_sin Real.abs_sin_le_one h (low ξ σ)
  unfold even odd
  rw [← integral_prod_mul,← integral_prod_mul,← integral_sub (c₁.mul_prod c₂) (s₁.mul_prod s₂)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have e : inner ℝ (high ξ σ) z.1 + inner ℝ (low ξ σ) z.2 + -inner ℝ ξ a =
      inner ℝ (high ξ σ) (z.1-a) + inner ℝ (low ξ σ) (z.2-a) := by
    conv_lhs => rw [← high_low ξ σ]
    have e₁ := high_low ξ σ
    rw [inner_sub_right,inner_sub_right]
    simp only [e₁]
    have : inner ℝ ξ a = inner ℝ (high ξ σ) a + inner ℝ (low ξ σ) a := by rw [← inner_add_left,e₁]
    linarith
  change Real.cos (inner ℝ (high ξ σ) z.1 + inner ℝ (low ξ σ) z.2 + -inner ℝ ξ a) * (u z.1 * u z.2) = _
  rw [e,Real.cos_add]
  ring

theorem high_scale (hm : 0 < m) (ξ : Vel) (σ : Direction) : high (m⁻¹ • ξ) σ = m⁻¹ • high ξ σ ∧ low (m⁻¹ • ξ) σ = m⁻¹ • low ξ σ := by
  have hn : ‖m⁻¹ • ξ‖ = m⁻¹ * ‖ξ‖ := by rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hm.le)]
  unfold high low
  rw [hn]
  constructor <;> module

theorem warm_angle_scale (hm : 0 < m) (ξ : Vel) (σ : Direction) : angle (m⁻¹ • ξ) σ = angle ξ σ := by
  have hi : 0 < m⁻¹ := inv_pos.mpr hm
  unfold angle
  rw [norm_smul,Real.norm_of_nonneg hi.le,real_inner_smul_left,mul_div_mul_left _ _ hi.ne']

/-- The gain is at most the sum of the levels at the two halves, up to a term of the fourth order. -/
theorem gain_le (hm1 : 1 ≤ m) (h : Rest a K u) (ξ : Vel) (σ : Direction) :
    twin u ξ σ (-inner ℝ ξ a) - 1 + m^2 * (1 - twin u (m⁻¹ • ξ) σ (-inner ℝ (m⁻¹ • ξ) a)) ≤
      level m a u (high ξ σ) + level m a u (low ξ σ) + 9*K^2 * (‖high ξ σ‖^2 * ‖low ξ σ‖^2) := by
  have hK := h.nn
  have hm : 0 < m := by linarith
  rw [twin_split h,twin_split h,(high_scale hm ξ σ).1,(high_scale hm ξ σ).2]
  unfold level
  set x := high ξ σ
  set y := low ξ σ
  have hnx : ‖m⁻¹ • x‖^2 = (m^2)⁻¹ * ‖x‖^2 := by rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hm.le),mul_pow,inv_pow]
  have hny : ‖m⁻¹ • y‖^2 = (m^2)⁻¹ * ‖y‖^2 := by rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hm.le),mul_pow,inv_pow]
  obtain ⟨a₁,a₂⟩ := even_bounds h x
  obtain ⟨b₁,b₂⟩ := even_bounds h y
  obtain ⟨c₁,-⟩ := even_bounds h (m⁻¹ • x)
  obtain ⟨d₁,-⟩ := even_bounds h (m⁻¹ • y)
  have s₁ := odd_bound h x
  have s₂ := odd_bound h y
  have s₃ := odd_bound h (m⁻¹ • x)
  have s₄ := odd_bound h (m⁻¹ • y)
  rw [hnx] at s₃
  rw [hny] at s₄
  have p₁ : (1 - even a u x) * (1 - even a u y) ≤ (K/2 * ‖x‖^2) * (K/2 * ‖y‖^2) := mul_le_mul a₂ b₂ b₁ (by positivity)
  have p₂ : -(odd a u x * odd a u y) ≤ (2*K*‖x‖^2) * (2*K*‖y‖^2) := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    exact mul_le_mul s₁ s₂ (abs_nonneg _) (by positivity)
  have p₃ : odd a u (m⁻¹ • x) * odd a u (m⁻¹ • y) ≤ (2*K*((m^2)⁻¹*‖x‖^2)) * (2*K*((m^2)⁻¹*‖y‖^2)) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul s₃ s₄ (abs_nonneg _) (by positivity)
  have hc : (m^2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hm1)
  have hmm : m^2 * (m^2)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  have p₄ : m^2 * (odd a u (m⁻¹ • x) * odd a u (m⁻¹ • y)) ≤ 4*K^2*(‖x‖^2*‖y‖^2) := by
    refine (mul_le_mul_of_nonneg_left p₃ (sq_nonneg m)).trans ?_
    calc m^2 * ((2*K*((m^2)⁻¹*‖x‖^2)) * (2*K*((m^2)⁻¹*‖y‖^2))) = (m^2 * (m^2)⁻¹) * ((m^2)⁻¹ * (4*K^2*(‖x‖^2*‖y‖^2))) := by ring
      _ ≤ _ := by
        rw [hmm,one_mul]
        exact mul_le_of_le_one_left (by positivity) hc
  have p₅ : 0 ≤ m^2 * ((1 - even a u (m⁻¹ • x)) * (1 - even a u (m⁻¹ • y))) := mul_nonneg (sq_nonneg m) (mul_nonneg c₁ d₁)
  have p₆ : 0 ≤ K^2*(‖x‖^2*‖y‖^2) := by positivity
  nlinarith

theorem even_cont (h : Rest a K u) : Continuous (even a u) := trig_cont Real.continuous_cos Real.abs_cos_le_one h
theorem odd_cont (h : Rest a K u) : Continuous (odd a u) := trig_cont Real.continuous_sin Real.abs_sin_le_one h

theorem even_zero (h : Rest a K u) : even a u 0 = 1 := by
  unfold even
  simp only [inner_zero_left,Real.cos_zero,one_mul]
  exact h.one

theorem level_zero (h : Rest a K u) : level m a u 0 = 0 := by
  unfold level
  rw [smul_zero,even_zero h]
  ring

theorem level_top (hm : 0 < m) (h : Rest a K u) (ξ : Vel) : level m a u ξ ≤ K/2 * ‖ξ‖^2 := by
  obtain ⟨h₁,-⟩ := even_bounds h ξ
  obtain ⟨-,h₂⟩ := even_bounds h (m⁻¹ • ξ)
  have hn : ‖m⁻¹ • ξ‖^2 = (m^2)⁻¹ * ‖ξ‖^2 := by rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hm.le),mul_pow,inv_pow]
  rw [hn] at h₂
  have h₃ := mul_le_mul_of_nonneg_left h₂ (sq_nonneg m)
  have e : m^2 * (K/2 * ((m^2)⁻¹ * ‖ξ‖^2)) = K/2 * ‖ξ‖^2 := by field_simp
  rw [e] at h₃
  unfold level
  linarith

/-- The level as a mean. -/
theorem level_mean (h : Rest a K u) (ξ : Vel) : Integrable (fun v => dipAt m (inner ℝ ξ (v-a)) * u v) ∧
    level m a u ξ = ∫ v, dipAt m (inner ℝ ξ (v-a)) * u v := by
  have i₁ := trig_int Real.continuous_cos Real.abs_cos_le_one h ξ
  have i₂ := trig_int Real.continuous_cos Real.abs_cos_le_one h (m⁻¹ • ξ)
  have i₃ := h.adm.2.2.1
  have e (v : Vel) : dipAt m (inner ℝ ξ (v-a)) * u v = (Real.cos (inner ℝ ξ (v-a)) * u v - u v) +
      m^2 * (u v - Real.cos (inner ℝ (m⁻¹ • ξ) (v-a)) * u v) := by
    unfold dipAt
    rw [real_inner_smul_left,show m⁻¹ * inner ℝ ξ (v-a) = inner ℝ ξ (v-a) / m by rw [div_eq_inv_mul]]
    ring
  simp only [e]
  have j₁ : Integrable fun v => Real.cos (inner ℝ ξ (v-a)) * u v - u v := i₁.sub i₃
  have j₂ : Integrable fun v => m^2 * (u v - Real.cos (inner ℝ (m⁻¹ • ξ) (v-a)) * u v) := (i₃.sub i₂).const_mul _
  refine ⟨j₁.add j₂,?_⟩
  rw [integral_add j₁ j₂,integral_sub i₁ i₃,integral_const_mul,integral_sub i₃ i₂]
  have : (∫ v, u v) = 1 := h.one
  rw [this]
  rfl

theorem warm_twin_int (hb : Measurable b) (n : ℕ) (h : Rest a K u) (ξ η : Vel) :
    Integrable (fun σ => lev b n (angle ξ σ) * twin u η σ (-inner ℝ η a)) sphereLaw := by
  let := sphere_prob
  have hhc : Continuous fun σ : Direction => high η σ := by unfold high; fun_prop
  have hlc : Continuous fun σ : Direction => low η σ := by unfold low; fun_prop
  have hc : Continuous fun σ : Direction => twin u η σ (-inner ℝ η a) := by
    simp only [twin_split h]
    exact (((even_cont h).comp hhc).mul ((even_cont h).comp hlc)).sub (((odd_cont h).comp hhc).mul ((odd_cont h).comp hlc))
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  refine Integrable.of_bound (((lev_meas hb n).comp (Graze.angle_meas ξ)).mul hc.measurable).aestronglyMeasurable (n*C)
    (ae_of_all _ fun σ => ?_)
  rw [norm_mul,Real.norm_of_nonneg (lev_nn _ _ _)]
  exact mul_le_mul (min_le_right _ _) (hC σ (mem_univ _)) (norm_nonneg _) (Nat.cast_nonneg n)

/-- The driving term of the level at one time. -/
theorem drive_le (hb : Measurable b) (n : ℕ) (hm : 1 ≤ m) (h : Rest a K u) (hξ : ξ ≠ 0) {B : ℝ}
    (hB : ∀ σ : Direction, level m a u (high ξ σ) + level m a u (low ξ σ) + 9*K^2 * (‖high ξ σ‖^2 * ‖low ξ σ‖^2) ≤ B) :
    ((∫ σ, lev b n (angle ξ σ) * twin u ξ σ (-inner ℝ ξ a) ∂sphereLaw) - rateMass (lev b n) * even a u ξ) -
      m^2 * ((∫ σ, lev b n (angle (m⁻¹ • ξ) σ) * twin u (m⁻¹ • ξ) σ (-inner ℝ (m⁻¹ • ξ) a) ∂sphereLaw) -
        rateMass (lev b n) * even a u (m⁻¹ • ξ)) ≤ rateMass (lev b n) * (B - level m a u ξ) := by
  let := sphere_prob
  have hm0 : 0 < m := by linarith
  have hN := rate_total (lev_rate hb n) hξ
  have i₀ : Integrable (fun σ => lev b n (angle ξ σ)) sphereLaw := by
    refine Integrable.of_bound ((lev_meas hb n).comp (Graze.angle_meas ξ)).aestronglyMeasurable n (ae_of_all _ fun σ => ?_)
    rw [Real.norm_of_nonneg (lev_nn _ _ _)]
    exact min_le_right _ _
  have i₁ := warm_twin_int hb n h ξ ξ
  have i₂ := warm_twin_int hb n h ξ (m⁻¹ • ξ)
  have h₁ : (∫ σ, lev b n (angle ξ σ) * (twin u ξ σ (-inner ℝ ξ a) - 1 + m^2 * (1 - twin u (m⁻¹ • ξ) σ (-inner ℝ (m⁻¹ • ξ) a))) ∂sphereLaw) ≤
      ∫ σ, lev b n (angle ξ σ) * B ∂sphereLaw := by
    refine integral_mono ?_ (i₀.mul_const B) fun σ => mul_le_mul_of_nonneg_left ((gain_le hm h ξ σ).trans (hB σ)) (lev_nn _ _ _)
    refine ((i₁.sub i₀).add ((i₀.sub i₂).const_mul (m^2))).congr (ae_of_all _ fun σ => ?_)
    simp only [Pi.add_apply,Pi.sub_apply]
    ring
  have h₂ : (∫ σ, lev b n (angle ξ σ) * (twin u ξ σ (-inner ℝ ξ a) - 1 + m^2 * (1 - twin u (m⁻¹ • ξ) σ (-inner ℝ (m⁻¹ • ξ) a))) ∂sphereLaw) =
      ((∫ σ, lev b n (angle ξ σ) * twin u ξ σ (-inner ℝ ξ a) ∂sphereLaw) - rateMass (lev b n)) +
        m^2 * (rateMass (lev b n) - ∫ σ, lev b n (angle ξ σ) * twin u (m⁻¹ • ξ) σ (-inner ℝ (m⁻¹ • ξ) a) ∂sphereLaw) := by
    have j₁ : Integrable (fun σ => lev b n (angle ξ σ) * twin u ξ σ (-inner ℝ ξ a) - lev b n (angle ξ σ)) sphereLaw := i₁.sub i₀
    have j₂ : Integrable (fun σ => m^2 * (lev b n (angle ξ σ) - lev b n (angle ξ σ) * twin u (m⁻¹ • ξ) σ (-inner ℝ (m⁻¹ • ξ) a))) sphereLaw :=
      (i₀.sub i₂).const_mul _
    rw [← hN,← integral_sub i₁ i₀,← integral_sub i₀ i₂,← integral_const_mul,← integral_add j₁ j₂]
    refine integral_congr_ae (ae_of_all _ fun σ => ?_)
    ring
  rw [h₂,integral_mul_const,hN] at h₁
  simp only [warm_angle_scale hm0]
  unfold level
  linarith

/-- One step of the comparison: the constant in front of the square of the frequency decreases by a factor. -/
theorem compare_step (h : Course b E f) (hb : Measurable b) (hb0 : ∀ θ ∈ Ioo 0 Real.pi, 0 ≤ b θ) (hb2 : angularMoment b 2 < ⊤)
    (hr : ∀ t ≥ 0, Rest a K (f t)) (hm : 1 ≤ m) {G : ℝ → ℝ}
    (hG : ∀ x y r, 0 ≤ x → 0 ≤ y → 0 < r → r ≤ 1 → x^2+y^2 = r^2 → G x + G y + 9*K^2*(x^2*y^2) ≤ G r)
    (h0 : ∀ ξ : Vel, ‖ξ‖ ≤ 1 → level m a (f 0) ξ ≤ G ‖ξ‖) (n : ℕ) {κ T D : ℝ} (hκ : κ = 6*rateMass (leakAt b n)*(1+4*E))
    (hD : 0 ≤ D) (hT : ∀ t ∈ Icc 0 T, ∀ ξ : Vel, ‖ξ‖ ≤ 1 → level m a (f t) ξ ≤ G ‖ξ‖ + (κ*t + D)*‖ξ‖^2) :
    ∀ t ∈ Icc 0 T, ∀ ξ : Vel, ‖ξ‖ ≤ 1 →
      level m a (f t) ξ ≤ G ‖ξ‖ + (κ*t + D*(1 - Real.exp (-rateMass (lev b n)*T)))*‖ξ‖^2 := by
  intro t ht ξ hξ1
  have hm0 : 0 < m := by linarith
  by_cases hξ : ξ = 0
  · have h₁ := h0 ξ hξ1
    rw [hξ,level_zero (hr 0 le_rfl)] at h₁
    rw [hξ,level_zero (hr t ht.1)]
    simpa using h₁
  have hη : m⁻¹ • ξ ≠ 0 := smul_ne_zero (inv_ne_zero hm0.ne') hξ
  have hpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hN : 0 ≤ rateMass (lev b n) := ENNReal.toReal_nonneg
  let y (τ : ℝ) := level m a (f τ) ξ - G ‖ξ‖ - κ*τ*‖ξ‖^2
  have hec (ζ : Vel) : ContinuousOn (fun τ => even a (f τ) ζ) (Ici 0) := by
    refine (h.cont (wave ζ (-inner ℝ ζ a)) (wave_cont ζ _) ⟨1,wave_le ζ _⟩).congr fun τ _ => ?_
    exact (even_tone a (f τ) ζ).symm
  have hyc : ContinuousOn y (Icc 0 T) := by
    have h₁ : ContinuousOn (fun τ => level m a (f τ) ξ) (Icc 0 T) :=
      (((hec ξ).sub continuousOn_const).add ((continuousOn_const.sub (hec (m⁻¹ • ξ))).const_smul (m^2))).mono fun τ hτ => hτ.1
    exact (h₁.sub continuousOn_const).sub (by fun_prop)
  have hy0 : y 0 ≤ 0 := by
    have := h0 ξ hξ1
    simp only [y,mul_zero,zero_mul]
    linarith
  have hk := pulled hN (mul_nonneg hD (sq_nonneg ‖ξ‖)) hyc hy0 (fun s r hs hsr hrT => ?_) t ht
  · simp only [y] at hk
    linarith
  obtain ⟨i₁,e₁⟩ := h.wave_eq hb hb0 hb2 hs hsr n hξ (-inner ℝ ξ a)
  obtain ⟨i₂,e₂⟩ := h.wave_eq hb hb0 hb2 hs hsr n hη (-inner ℝ (m⁻¹ • ξ) a)
  simp only [even_tone] at i₁ e₁ i₂ e₂
  have hn : m^2 * ‖m⁻¹ • ξ‖^2 = ‖ξ‖^2 := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hm0.le)]
    field_simp
  have e₃ := mul_le_mul_of_nonneg_left (abs_le.mp e₂).1 (sq_nonneg m)
  have e₄ := (abs_le.mp e₁).2
  have e₅ : m^2 * -(3*‖m⁻¹ • ξ‖^2*rateMass (leakAt b n)*(1+4*E)*(r-s)) = -(3*‖ξ‖^2*rateMass (leakAt b n)*(1+4*E)*(r-s)) := by
    rw [← hn]
    ring
  rw [e₅] at e₃
  have h₁ := integral_sub i₁ (i₂.const_mul (m^2))
  rw [integral_const_mul] at h₁
  have h₂ : y r - y s ≤ ∫ τ in Ioc s r, (((∫ σ, lev b n (angle ξ σ) * twin (f τ) ξ σ (-inner ℝ ξ a) ∂sphereLaw) - rateMass (lev b n) * even a (f τ) ξ) -
      m^2 * ((∫ σ, lev b n (angle (m⁻¹ • ξ) σ) * twin (f τ) (m⁻¹ • ξ) σ (-inner ℝ (m⁻¹ • ξ) a) ∂sphereLaw) -
        rateMass (lev b n) * even a (f τ) (m⁻¹ • ξ))) := by
    rw [h₁]
    simp only [y,level]
    rw [hκ]
    linarith
  refine h₂.trans ?_
  have hsub : Icc s r ⊆ Icc 0 T := Icc_subset_Icc hs hrT
  refine setIntegral_mono_on (i₁.sub (i₂.const_mul (m^2)))
    ((((continuousOn_const.sub (hyc.mono hsub)).const_smul (rateMass (lev b n))).integrableOn_Icc (μ := volume)).mono_set Ioc_subset_Icc_self)
    measurableSet_Ioc fun τ hτ => ?_
  have hτ0 : 0 ≤ τ := hs.trans hτ.1.le
  refine (drive_le hb n hm (hr τ hτ0) hξ (B := G ‖ξ‖ + (κ*τ + D)*‖ξ‖^2) fun σ => ?_).trans (le_of_eq ?_)
  · have hh := halves ξ σ
    have b₁ : ‖high ξ σ‖ ≤ 1 := by
      have : ‖high ξ σ‖^2 ≤ 1^2 := by nlinarith [sq_nonneg ‖low ξ σ‖,norm_nonneg ξ]
      exact le_of_sq_le_sq this zero_le_one
    have b₂ : ‖low ξ σ‖ ≤ 1 := by
      have : ‖low ξ σ‖^2 ≤ 1^2 := by nlinarith [sq_nonneg ‖high ξ σ‖,norm_nonneg ξ]
      exact le_of_sq_le_sq this zero_le_one
    have c₁ := hT τ ⟨hτ0,hτ.2.trans hrT⟩ _ b₁
    have c₂ := hT τ ⟨hτ0,hτ.2.trans hrT⟩ _ b₂
    have c₃ := hG _ _ _ (norm_nonneg _) (norm_nonneg _) hpos hξ1 hh
    have c₄ : (κ*τ + D)*‖high ξ σ‖^2 + (κ*τ + D)*‖low ξ σ‖^2 = (κ*τ + D)*‖ξ‖^2 := by rw [← mul_add,hh]
    linarith
  · simp only [y]
    ring

/-- The level stays below each function that gains at least the fourth-order term when a frequency is split. -/
theorem compare (h : Course b E f) (hb : Measurable b) (hb0 : ∀ θ ∈ Ioo 0 Real.pi, 0 ≤ b θ) (hb2 : angularMoment b 2 < ⊤)
    (hr : ∀ t ≥ 0, Rest a K (f t)) (hm : 1 ≤ m) {G : ℝ → ℝ} (hGn : ∀ r, 0 ≤ r → 0 ≤ G r)
    (hG : ∀ x y r, 0 ≤ x → 0 ≤ y → 0 < r → r ≤ 1 → x^2+y^2 = r^2 → G x + G y + 9*K^2*(x^2*y^2) ≤ G r)
    (h0 : ∀ ξ : Vel, ‖ξ‖ ≤ 1 → level m a (f 0) ξ ≤ G ‖ξ‖) : ∀ t ≥ 0, ∀ ξ : Vel, ‖ξ‖ ≤ 1 → level m a (f t) ξ ≤ G ‖ξ‖ := by
  intro t ht ξ hξ
  have hm0 : 0 < m := by linarith
  have hK : 0 ≤ K := (hr 0 le_rfl).nn
  have hE : 0 ≤ E := by rw [← h.hot 0 le_rfl]; exact energy_nn (h.adm 0 le_rfl)
  have hone (n : ℕ) : level m a (f t) ξ ≤ G ‖ξ‖ + 6*rateMass (leakAt b n)*(1+4*E)*t*‖ξ‖^2 := by
    have hl : 0 ≤ rateMass (leakAt b n) := ENNReal.toReal_nonneg
    let κ := 6*rateMass (leakAt b n)*(1+4*E)
    have hκ : 0 ≤ κ := by positivity
    let q := 1 - Real.exp (-rateMass (lev b n)*t)
    have hN : 0 ≤ rateMass (lev b n) := ENNReal.toReal_nonneg
    have hq0 : 0 ≤ q := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
    have hq1 : q < 1 := by have := Real.exp_pos (-rateMass (lev b n)*t); simp only [q]; linarith
    have hall (j : ℕ) : ∀ r ∈ Icc 0 t, ∀ ζ : Vel, ‖ζ‖ ≤ 1 → level m a (f r) ζ ≤ G ‖ζ‖ + (κ*r + K/2*q^j)*‖ζ‖^2 := by
      induction j with
      | zero =>
        intro r hr' ζ _
        have h₁ := level_top hm0 (hr r hr'.1) ζ
        have h₂ := hGn ‖ζ‖ (norm_nonneg _)
        have h₃ : 0 ≤ κ*r*‖ζ‖^2 := mul_nonneg (mul_nonneg hκ hr'.1) (sq_nonneg _)
        rw [pow_zero,mul_one]
        linarith
      | succ j ih =>
        have := compare_step h hb hb0 hb2 hr hm hG h0 n (κ := κ) rfl (D := K/2*q^j) (by positivity) ih
        intro r hr' ζ hζ
        have h₁ := this r hr' ζ hζ
        rw [pow_succ,← mul_assoc]
        exact h₁
    have hl' : Tendsto (fun j : ℕ => G ‖ξ‖ + (κ*t + K/2*q^j)*‖ξ‖^2) atTop (𝓝 (G ‖ξ‖ + (κ*t + K/2*0)*‖ξ‖^2)) :=
      ((((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul (K/2)).const_add (κ*t)).mul_const _).const_add _
    have := ge_of_tendsto' hl' fun j => hall j t ⟨ht,le_rfl⟩ ξ hξ
    rwa [mul_zero,add_zero] at this
  have hlim : Tendsto (fun n : ℕ => G ‖ξ‖ + 6*rateMass (leakAt b n)*(1+4*E)*t*‖ξ‖^2) atTop (𝓝 (G ‖ξ‖ + 6*0*(1+4*E)*t*‖ξ‖^2)) :=
    (((((leak_limit hb hb0 hb2).const_mul 6).mul_const _).mul_const _).mul_const _).const_add _
  have := ge_of_tendsto' hlim hone
  simpa using this

end Kinetic.NoCut
end
