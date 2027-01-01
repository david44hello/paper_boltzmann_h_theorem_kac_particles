module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.NoCutUniqueBase
public import Kinetic.GrowCut
public import Kinetic.MetricAlign

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Kinetic.Unique Kinetic.Weak Kinetic.Graze Kinetic.Outside Kinetic.Transport
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic.NoCut

variable {b β : ℝ → ℝ} {f : Path} {s t E M C K α : ℝ} {φ u : Density} {ξ : Vel}

/-! ### Waves as test functions -/

/-- The real waves. -/
def wave (ξ : Vel) (α : ℝ) : Density := fun v => Real.cos (inner ℝ ξ v + α)

/-- The mean of a wave, a real part of the Fourier transform. -/
def tone (u : Density) (ξ : Vel) (α : ℝ) : ℝ := ∫ v, wave ξ α v * u v

theorem wave_le (ξ : Vel) (α : ℝ) (v : Vel) : |wave ξ α v| ≤ 1 := Real.abs_cos_le_one _
theorem wave_smooth (ξ : Vel) (α : ℝ) : ContDiff ℝ ∞ (wave ξ α) :=
  Real.contDiff_cos.comp (((innerSL ℝ ξ).contDiff).add contDiff_const)
theorem wave_cont (ξ : Vel) (α : ℝ) : Continuous (wave ξ α) := (wave_smooth ξ α).continuous

theorem wave_fderiv (ξ : Vel) (α : ℝ) (v : Vel) : fderiv ℝ (wave ξ α) v = (-Real.sin (inner ℝ ξ v + α)) • innerSL ℝ ξ := by
  have h₁ : HasFDerivAt (fun v : Vel => inner ℝ ξ v + α) (innerSL ℝ ξ) v := ((innerSL ℝ ξ).hasFDerivAt).add_const α
  exact h₁.cos.fderiv

theorem lip_of_deriv {g : Density} (hg : ContDiff ℝ ∞ g) {L : ℝ} (hL : ∀ v, ‖fderiv ℝ g v‖ ≤ L) (v w : Vel) :
    |g v - g w| ≤ L * ‖v-w‖ := by
  rw [← Real.norm_eq_abs]
  exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (s := univ)
    (fun x _ => (hg.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt) (fun x _ => hL x)
    convex_univ (mem_univ _) (mem_univ _)

theorem wave_der (ξ : Vel) (α : ℝ) (v : Vel) : ‖fderiv ℝ (wave ξ α) v‖ ≤ ‖ξ‖ := by
  rw [wave_fderiv,norm_smul,innerSL_apply_norm,Real.norm_eq_abs,abs_neg]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)

theorem wave_der_lip (ξ : Vel) (α : ℝ) (v w : Vel) : ‖fderiv ℝ (wave ξ α) v - fderiv ℝ (wave ξ α) w‖ ≤ ‖ξ‖^2 * ‖v-w‖ := by
  rw [wave_fderiv,wave_fderiv,← sub_smul,norm_smul,innerSL_apply_norm,Real.norm_eq_abs]
  have h := lip_of_deriv (wave_smooth ξ (α-Real.pi/2)) (wave_der ξ (α-Real.pi/2)) v w
  have e (v : Vel) : wave ξ (α-Real.pi/2) v = Real.sin (inner ℝ ξ v + α) := by
    unfold wave
    rw [← add_sub_assoc,Real.cos_sub_pi_div_two]
  rw [e,e] at h
  have e₂ : |-Real.sin (inner ℝ ξ v + α) - -Real.sin (inner ℝ ξ w + α)| = |Real.sin (inner ℝ ξ v + α) - Real.sin (inner ℝ ξ w + α)| := by
    rw [← abs_neg]
    congr 1
    ring
  rw [e₂]
  calc _ ≤ (‖ξ‖ * ‖v-w‖) * ‖ξ‖ := mul_le_mul_of_nonneg_right h (norm_nonneg _)
    _ = _ := by ring

/-- Test functions that agree with a wave in large balls, with nearly the same second derivatives. -/
theorem wave_tests (ξ : Vel) (α : ℝ) : ∃ (ψ : ℕ → Density) (M : ℕ → ℝ), (∀ n, IsTest (ψ n)) ∧ (∀ n, 0 ≤ M n) ∧
    (∀ n, GradientBound (ψ n) (M n)) ∧ (∀ n v, |ψ n v| ≤ 1) ∧ (∀ v, ∀ᶠ n in atTop, ψ n v = wave ξ α v) ∧
    Tendsto M atTop (𝓝 (‖ξ‖^2)) := by
  let χ := Grow.plateau
  obtain ⟨D,hD⟩ := Mild.of_test (φ := χ) ⟨χ.contDiff,χ.hasCompactSupport⟩
  have hD0 := hD.nn
  let r (n : ℕ) : ℝ := ((n:ℝ)+1)⁻¹
  have hr (n) : 0 < r n := by unfold r; positivity
  let η (n : ℕ) (v : Vel) := χ (r n • v)
  have hηs (n) : ContDiff ℝ ∞ (η n) := χ.contDiff.comp (contDiff_const_smul (r n))
  have hηd (n) (v : Vel) : fderiv ℝ (η n) v = r n • fderiv ℝ χ (r n • v) := by
    have h₁ : HasFDerivAt (fun v : Vel => r n • v) (r n • ContinuousLinearMap.id ℝ Vel) v :=
      (hasFDerivAt_id v).const_smul (r n)
    have h₂ := ((hD.smooth.differentiable (by simp) (r n • v)).hasFDerivAt.comp v h₁).fderiv
    change fderiv ℝ (η n) v = _ at h₂
    rw [h₂]
    ext x
    simp
  have hη0 (n v) : |η n v| ≤ 1 := by
    rw [abs_of_nonneg χ.nonneg]
    exact χ.le_one
  have hη1 (n v) : ‖fderiv ℝ (η n) v‖ ≤ r n * D := by
    rw [hηd,norm_smul,Real.norm_of_nonneg (hr n).le]
    exact mul_le_mul_of_nonneg_left (hD.der _) (hr n).le
  have hη2 (n) (v w : Vel) : ‖fderiv ℝ (η n) v - fderiv ℝ (η n) w‖ ≤ r n^2 * D * ‖v-w‖ := by
    rw [hηd,hηd,← smul_sub,norm_smul,Real.norm_of_nonneg (hr n).le]
    have h₁ := hD.lip (r n • v) (r n • w)
    rw [← smul_sub,norm_smul,Real.norm_of_nonneg (hr n).le] at h₁
    calc _ ≤ r n * (D * (r n * ‖v-w‖)) := mul_le_mul_of_nonneg_left h₁ (hr n).le
      _ = _ := by ring
  have hrl : Tendsto r atTop (𝓝 0) := by
    have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    exact this.congr fun n => one_div _
  refine ⟨fun n v => η n v * wave ξ α v,fun n => ‖ξ‖^2 + 2*(r n * D)*‖ξ‖ + r n^2 * D,fun n => ⟨(hηs n).mul (wave_smooth ξ α),?_⟩,
    fun n => ?_,fun n v w => ?_,fun n v => ?_,fun v => ?_,?_⟩
  · have hs : HasCompactSupport (η n) := HasCompactSupport.comp_smul χ.hasCompactSupport (hr n).ne'
    exact hs.mul_right
  · have := hr n; positivity
  · have hd (v : Vel) : fderiv ℝ (fun v => η n v * wave ξ α v) v = η n v • fderiv ℝ (wave ξ α) v + wave ξ α v • fderiv ℝ (η n) v :=
      (((hηs n).differentiable (by simp) v).hasFDerivAt.mul ((wave_smooth ξ α).differentiable (by simp) v).hasFDerivAt).fderiv
    rw [hd,hd]
    have e : η n v • fderiv ℝ (wave ξ α) v + wave ξ α v • fderiv ℝ (η n) v -
        (η n w • fderiv ℝ (wave ξ α) w + wave ξ α w • fderiv ℝ (η n) w) =
        (η n v • (fderiv ℝ (wave ξ α) v - fderiv ℝ (wave ξ α) w) + (η n v - η n w) • fderiv ℝ (wave ξ α) w) +
        (wave ξ α v • (fderiv ℝ (η n) v - fderiv ℝ (η n) w) + (wave ξ α v - wave ξ α w) • fderiv ℝ (η n) w) := by module
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans ?_)
    simp only [norm_smul,Real.norm_eq_abs]
    have a₁ := mul_le_mul (hη0 n v) (wave_der_lip ξ α v w) (norm_nonneg _) zero_le_one
    have a₂ := mul_le_mul (lip_of_deriv (hηs n) (hη1 n) v w) (wave_der ξ α w) (norm_nonneg _)
      (mul_nonneg (mul_nonneg (hr n).le hD0) (norm_nonneg _))
    have a₃ := mul_le_mul (wave_le ξ α v) (hη2 n v w) (norm_nonneg _) zero_le_one
    have a₄ := mul_le_mul (lip_of_deriv (wave_smooth ξ α) (wave_der ξ α) v w) (hη1 n w) (norm_nonneg _)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    calc _ ≤ 1 * (‖ξ‖^2 * ‖v-w‖) + r n * D * ‖v-w‖ * ‖ξ‖ + (1 * (r n^2 * D * ‖v-w‖) + ‖ξ‖ * ‖v-w‖ * (r n * D)) :=
          add_le_add (add_le_add a₁ a₂) (add_le_add a₃ a₄)
      _ = _ := by ring
  · rw [abs_mul]
    exact mul_le_one₀ (hη0 n v) (abs_nonneg _) (wave_le ξ α v)
  · have h₁ : Tendsto (fun n => r n * ‖v‖) atTop (𝓝 (0*‖v‖)) := hrl.mul_const _
    rw [zero_mul] at h₁
    filter_upwards [h₁.eventually (gt_mem_nhds zero_lt_one)] with n hn
    have h₂ : η n v = 1 := χ.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (hr n).le]
      exact hn.le)
    rw [h₂,one_mul]
  · have h₁ := ((hrl.mul_const D).const_mul 2).mul_const ‖ξ‖
    have h₂ := (hrl.pow 2).mul_const D
    have h₃ := (tendsto_const_nhds (x := ‖ξ‖^2)).add h₁ |>.add h₂
    simpa using h₃

theorem wave_int (ha : Admissible u) (ξ : Vel) (α : ℝ) : Integrable (fun v => wave ξ α v * u v) :=
  ha.2.2.1.bdd_mul (wave_cont ξ α).aestronglyMeasurable (ae_of_all _ fun v => wave_le ξ α v)

theorem gust_measurable (h : Course b E f) (hb : Measurable b) (n : ℕ) (hφ : Measurable φ) : Measurable (gust b f n φ) :=
  (((lev_meas hb n).comp (impact_meas.comp measurable_snd)).mul ((jump_measurable hφ).comp measurable_snd)).mul
    (h.pair.comp (f := fun p : ℝ × Collision => (p.1,p.2.1)) (by fun_prop))

/-- The equation with the cut-off for a wave. -/
theorem Course.cut_wave (h : Course b E f) (hb : Measurable b) (hb0 : ∀ θ ∈ Ioo 0 Real.pi, 0 ≤ b θ) (hb2 : angularMoment b 2 < ⊤)
    (h0 : 0 ≤ s) (hst : s < t) (n : ℕ) (ξ : Vel) (α : ℝ) :
    |tone (f t) ξ α - tone (f s) ξ α - (∫ p, gust b f n (wave ξ α) p ∂span s t)/2| ≤
      3*‖ξ‖^2*rateMass (leakAt b n)*(1+4*E)*(t-s) := by
  obtain ⟨ψ,M,h₁,h₂,h₃,h₄,h₅,h₆⟩ := wave_tests ξ α
  have hk (i) := h.cut_test hb hb0 hb2 h0 hst (h₁ i) (h₂ i) (h₃ i) n
  have hψm (i) : Measurable (ψ i) := (h₁ i).1.continuous.measurable
  have l₁ (r : ℝ) (hr : 0 ≤ r) : Tendsto (fun i => ∫ v, ψ i v * f r v) atTop (𝓝 (tone (f r) ξ α)) := by
    have ha := h.adm r hr
    refine tendsto_integral_of_dominated_convergence (f r) (fun i => ((hψm i).mul ha.1).aestronglyMeasurable) ha.2.2.1
      (fun i => ae_of_all _ fun v => ?_) (ae_of_all _ fun v => ?_)
    · rw [norm_mul,Real.norm_of_nonneg (ha.2.1 v)]
      exact mul_le_of_le_one_left (ha.2.1 v) (h₄ i v)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [h₅ v] with i hi
      rw [hi]
  have l₂ : Tendsto (fun i => ∫ p, gust b f n (ψ i) p ∂span s t) atTop (𝓝 (∫ p, gust b f n (wave ξ α) p ∂span s t)) := by
    obtain ⟨h₇,-⟩ := timed_int (lev_rate hb n) hst.le (J := fun _ => 4*1) measurable_const (fun _ => (abs_of_nonneg (by norm_num)).le)
      h.pair (fun τ hτ => binary_integrable (h.adm τ (h0.trans hτ.1.le)).2.2.1) (fun τ hτ => (h.unit (h0.trans hτ.1.le)).le)
    refine tendsto_integral_of_dominated_convergence (fun p => |lev b n (impact p.2) * (4*1) * binaryDensity (f p.1) p.2.1|)
      (fun i => (gust_measurable h hb n (hψm i)).aestronglyMeasurable) h₇.abs (fun i => ae_of_all _ fun p => ?_) (ae_of_all _ fun p => ?_)
    · rw [Real.norm_eq_abs]
      simp only [gust,abs_mul]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) (by positivity)
      have := Kac.jump_bound (h₄ i) p.2
      norm_num at this ⊢
      exact this
    · refine tendsto_const_nhds.congr' ?_
      let z := p.2
      filter_upwards [h₅ (z.1.1 + (1/2:ℝ) • (‖z.1.2‖ • z.2.val)),h₅ (z.1.1 - (1/2:ℝ) • (‖z.1.2‖ • z.2.val)),
        h₅ (z.1.1 + (1/2:ℝ) • z.1.2),h₅ (z.1.1 - (1/2:ℝ) • z.1.2)] with i a₁ a₂ a₃ a₄
      have : jump (ψ i) p.2 = jump (wave ξ α) p.2 := by
        simp only [jump,pairTest]
        rw [a₁,a₂,a₃,a₄]
      simp only [gust,this]
  have hl := (((l₁ t (h0.trans hst.le)).sub (l₁ s h0)).sub (l₂.div_const 2)).abs
  have hr := (((h₆.const_mul 3).mul_const (rateMass (leakAt b n))).mul_const (1+4*E)).mul_const (t-s)
  exact le_of_tendsto_of_tendsto' hl hr hk

/-! ### The change of the axis -/

theorem unit_scale (k : Vel) : ‖k‖ • unitVel k = k := by
  by_cases hk : k = 0
  · simp [hk]
  · rw [unitVel,ite_eq_right hk,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hk),one_smul]

theorem align_inner (k ξ : Vel) (σ : Direction) : ‖ξ‖ * inner ℝ k (dirMap (align k ξ) σ).val = ‖k‖ * inner ℝ ξ σ.val := by
  have h₁ : align k ξ (align k ξ σ.val) = σ.val := Submodule.reflection_reflection _ _
  have h₂ : align k ξ k = ‖k‖ • unitVel ξ := by
    conv_lhs => arg 2; rw [← unit_scale k]
    rw [map_smul,align_axis]
  have h₃ : inner ℝ k (align k ξ σ.val) = inner ℝ (align k ξ k) σ.val := by
    conv_rhs => rw [← h₁]
    exact ((align k ξ).inner_map_map _ _).symm
  change ‖ξ‖ * inner ℝ k (align k ξ σ.val) = _
  rw [h₃,h₂,real_inner_smul_left]
  conv_rhs => rw [← unit_scale ξ,real_inner_smul_left]
  ring

/-- The two halves of a frequency. -/
def high (ξ : Vel) (σ : Direction) : Vel := (1/2:ℝ) • (ξ + ‖ξ‖ • σ.val)
def low (ξ : Vel) (σ : Direction) : Vel := (1/2:ℝ) • (ξ - ‖ξ‖ • σ.val)

theorem halves (ξ : Vel) (σ : Direction) : ‖high ξ σ‖^2 + ‖low ξ σ‖^2 = ‖ξ‖^2 := by
  have h := parallelogram_law_with_norm ℝ ξ (‖ξ‖ • σ.val)
  have hσ : ‖σ.val‖ = 1 := norm_eq_of_mem_sphere σ
  rw [norm_smul,norm_norm,hσ,mul_one] at h
  unfold high low
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  nlinarith

/-- The real part of the product of the Fourier transforms at the two halves. -/
def twin (u : Density) (ξ : Vel) (σ : Direction) (α : ℝ) : ℝ :=
  ∫ z : Vel × Vel, Real.cos (inner ℝ (high ξ σ) z.1 + inner ℝ (low ξ σ) z.2 + α) * (u z.1 * u z.2)

/-- One sphere: the axis of the collision and the frequency change places. -/
theorem sphere_swap (hb : Measurable b) (n : ℕ) (hξ : ξ ≠ 0) {k : Vel} (hk : k ≠ 0) (c : Vel) (α : ℝ) :
    (∫ σ, lev b n (angle k σ) * wave ξ α (c + (1/2:ℝ) • (‖k‖ • σ.val)) ∂sphereLaw) =
      ∫ σ, lev b n (angle ξ σ) * Real.cos (inner ℝ ξ c + (1/2) * (‖ξ‖ * inner ℝ k σ.val) + α) ∂sphereLaw := by
  let G (σ : Direction) := lev b n (angle ξ σ) * Real.cos (inner ℝ ξ c + (1/2) * (‖ξ‖ * inner ℝ k σ.val) + α)
  have hG : Measurable G := by
    refine ((lev_meas hb n).comp (Graze.angle_meas ξ)).mul (Continuous.measurable ?_)
    fun_prop
  have h := integral_map (μ := sphereLaw) (direction_preserving (align k ξ)).measurable.aemeasurable (f := G) hG.aestronglyMeasurable
  rw [(direction_preserving (align k ξ)).map_eq] at h
  change _ = ∫ σ, G σ ∂sphereLaw
  rw [h]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  simp only [G]
  rw [align_angle hk hξ,align_inner]
  unfold wave
  congr 2
  rw [inner_add_right,inner_smul_right,inner_smul_right]

theorem Course.bobylev (h : Course b E f) (hb : Measurable b) {τ : ℝ} (hτ : 0 ≤ τ) (n : ℕ) (hξ : ξ ≠ 0) (α : ℝ) :
    (∫ z, gust b f n (wave ξ α) (τ,z) ∂collisionLaw)/2 =
      (∫ σ, lev b n (angle ξ σ) * twin (f τ) ξ σ α ∂sphereLaw) - rateMass (lev b n) * tone (f τ) ξ α := by
  let := sphere_prob
  let u := f τ
  have ha : Admissible u := h.adm τ hτ
  have hwm : Measurable (wave ξ α) := (wave_cont ξ α).measurable
  have hbi := binary_integrable ha.2.2.1
  have hbm := binary_measurable ha.1
  have hsb (z) : |Outside.step (wave ξ α) z| ≤ 2 := by
    refine (abs_sub _ _).trans ?_
    have h₁ := wave_le ξ α (z.1.1 + (1/2:ℝ) • (‖z.1.2‖ • z.2.val))
    have h₂ := wave_le ξ α (z.1.1 + (1/2:ℝ) • z.1.2)
    linarith
  obtain ⟨i₁,e₁⟩ := rate_int (lev_rate hb n) (step_meas hwm) hsb hbm hbi
  let A (z : Collision) := lev b n (impact z) * Outside.step (wave ξ α) z * binaryDensity u z.1
  have i₂ := flip_preserving.integrable_comp_of_integrable i₁
  have e₂ : (∫ z, A (flip z) ∂collisionLaw) = ∫ z, A z ∂collisionLaw := by
    have := integral_map flip_preserving.measurable.aemeasurable (f := A) (by rw [flip_preserving.map_eq]; exact i₁.aestronglyMeasurable)
    rw [flip_preserving.map_eq] at this
    exact this.symm
  have h₁ : (∫ z, gust b f n (wave ξ α) (τ,z) ∂collisionLaw)/2 = ∫ z, A z ∂collisionLaw := by
    have i₂' : Integrable (fun z => A (flip z)) collisionLaw := i₂
    have i₁' : Integrable A collisionLaw := i₁
    have e₃ : (∫ z, gust b f n (wave ξ α) (τ,z) ∂collisionLaw) = ∫ z, (A z + A (flip z)) ∂collisionLaw := by
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      have a₁ : binaryDensity u (flip z).1 = binaryDensity u z.1 := flip_incoming u z
      simp only [A,gust,flip_impact,a₁]
      rw [← step_flip (wave ξ α) z]
      change lev b n (impact z) * _ * binaryDensity u z.1 = _
      ring
    rw [e₃,integral_add i₁' i₂',e₂]
    ring
  rw [h₁]
  change (∫ z, lev b n (impact z) * Outside.step (wave ξ α) z * binaryDensity u z.1 ∂collisionLaw) = _
  rw [e₁]
  -- gain and loss
  let W (p : Pair) (σ : Direction) : ℝ := Real.cos (inner ℝ ξ p.1 + (1/2) * (‖ξ‖ * inner ℝ p.2 σ.val) + α)
  let Λ := rateMass (lev b n)
  have hWm : Measurable (fun q : Pair × Direction => lev b n (angle ξ q.2) * W q.1 q.2 * binaryDensity u q.1) := by
    refine (((lev_meas hb n).comp ((Graze.angle_meas ξ).comp measurable_snd)).mul (Continuous.measurable ?_)).mul (hbm.comp measurable_fst)
    simp only [W]
    fun_prop
  have hln (θ) : |lev b n θ| ≤ n := by rw [abs_of_nonneg (lev_nn _ _ _)]; exact min_le_right _ _
  have i₃ : Integrable (fun q : Pair × Direction => lev b n (angle ξ q.2) * W q.1 q.2 * binaryDensity u q.1) (volume.prod sphereLaw) := by
    have h₂ : Integrable (fun q : Pair × Direction => binaryDensity u q.1) ((volume : Measure Pair).prod sphereLaw) := hbi.comp_fst sphereLaw
    refine (h₂.norm.const_mul (n:ℝ)).mono' hWm.aestronglyMeasurable (ae_of_all _ fun q => ?_)
    rw [norm_mul,norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have := mul_le_mul (hln (angle ξ q.2)) (Real.abs_cos_le_one (inner ℝ ξ q.1.1 + (1/2) * (‖ξ‖ * inner ℝ q.1.2 q.2.val) + α))
      (abs_nonneg _) (Nat.cast_nonneg n)
    rwa [mul_one] at this
  have e₄ : (∫ p : Pair, (∫ σ, lev b n (angle p.2 σ) * Outside.step (wave ξ α) (p,σ) ∂sphereLaw) * binaryDensity u p) =
      ∫ p : Pair, ((∫ σ, lev b n (angle ξ σ) * W p σ * binaryDensity u p ∂sphereLaw) -
        Λ * (wave ξ α (p.1 + (1/2:ℝ) • p.2) * binaryDensity u p)) := by
    refine integral_congr_ae ?_
    filter_upwards [pair_norm_pos] with p hp
    have hk : p.2 ≠ 0 := norm_pos_iff.mp hp
    have hlm : Measurable (fun σ => lev b n (angle p.2 σ)) := (lev_meas hb n).comp (Graze.angle_meas _)
    have j₁ : Integrable (fun σ : Direction => lev b n (angle p.2 σ) * wave ξ α (p.1 + (1/2:ℝ) • (‖p.2‖ • σ.val))) sphereLaw := by
      refine Integrable.of_bound (hlm.mul (Continuous.measurable ?_)).aestronglyMeasurable (n*1) (ae_of_all _ fun σ => ?_)
      · exact (wave_cont ξ α).comp (by fun_prop)
      · rw [norm_mul]
        exact mul_le_mul (hln _) (wave_le ξ α _) (abs_nonneg _) (Nat.cast_nonneg n)
    have j₂ : Integrable (fun σ : Direction => lev b n (angle p.2 σ) * wave ξ α (p.1 + (1/2:ℝ) • p.2)) sphereLaw := by
      refine Integrable.of_bound (hlm.mul_const _).aestronglyMeasurable (n*1) (ae_of_all _ fun σ => ?_)
      rw [norm_mul]
      exact mul_le_mul (hln _) (wave_le ξ α _) (abs_nonneg _) (Nat.cast_nonneg n)
    have e₅ : (∫ σ, lev b n (angle p.2 σ) * Outside.step (wave ξ α) (p,σ) ∂sphereLaw) =
        (∫ σ, lev b n (angle ξ σ) * W p σ ∂sphereLaw) - Λ * wave ξ α (p.1 + (1/2:ℝ) • p.2) := by
      have : (∫ σ, lev b n (angle p.2 σ) * Outside.step (wave ξ α) (p,σ) ∂sphereLaw) =
          ∫ σ : Direction, (lev b n (angle p.2 σ) * wave ξ α (p.1 + (1/2:ℝ) • (‖p.2‖ • σ.val)) -
            lev b n (angle p.2 σ) * wave ξ α (p.1 + (1/2:ℝ) • p.2)) ∂sphereLaw :=
        integral_congr_ae (ae_of_all _ fun σ => by simp only [Outside.step]; ring)
      rw [this,integral_sub j₁ j₂,integral_mul_const,rate_total (lev_rate hb n) hk,sphere_swap hb n hξ hk]
    rw [e₅,integral_mul_const]
    ring
  rw [e₄]
  have i₄ : Integrable (fun p : Pair => wave ξ α (p.1 + (1/2:ℝ) • p.2) * binaryDensity u p) :=
    hbi.bdd_mul ((wave_cont ξ α).comp (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun p => wave_le ξ α _)
  rw [integral_sub i₃.integral_prod_left (i₄.const_mul Λ),integral_const_mul]
  congr 1
  · rw [integral_integral_swap i₃]
    refine integral_congr_ae (ae_of_all _ fun σ => ?_)
    simp only [mul_assoc]
    rw [integral_const_mul]
    congr 1
    have e₆ := binary_velocity (fun p => W p σ) u
    rw [e₆]
    unfold twin
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have e₇ : (velocityEquiv.symm x : Pair) = ((1/2:ℝ) • (x.1+x.2),x.1-x.2) := rfl
    simp only [W,e₇]
    congr 2
    unfold high low
    simp only [inner_smul_left,inner_smul_right,inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,RCLike.conj_to_real]
    rw [real_inner_comm σ.val x.1,real_inner_comm σ.val x.2]
    ring
  · congr 1
    have e₆ := binary_velocity (fun p => wave ξ α (p.1 + (1/2:ℝ) • p.2)) u
    rw [e₆]
    have e₇ (x : Pair) : (velocityEquiv.symm x).1 + (1/2:ℝ) • (velocityEquiv.symm x).2 = x.1 := by
      change (1/2:ℝ) • (x.1+x.2) + (1/2:ℝ) • (x.1-x.2) = x.1
      module
    simp only [e₇]
    have e₈ : (∫ z : Pair, wave ξ α z.1 * (u z.1 * u z.2)) = ∫ z : Vel × Vel, (wave ξ α z.1 * u z.1) * u z.2 :=
      integral_congr_ae (ae_of_all _ fun z => by ring)
    rw [e₈]
    refine (integral_prod_mul (μ := (volume : Measure Vel)) (ν := (volume : Measure Vel)) (fun v => wave ξ α v * u v) u).trans ?_
    have : (∫ v, u v) = 1 := h.one τ hτ
    rw [this,mul_one]
    rfl

/-- Bobylev's equation for the kernel with a cut-off, in an integrated form with a small error. -/
theorem Course.wave_eq (h : Course b E f) (hb : Measurable b) (hb0 : ∀ θ ∈ Ioo 0 Real.pi, 0 ≤ b θ) (hb2 : angularMoment b 2 < ⊤)
    (h0 : 0 ≤ s) (hst : s < t) (n : ℕ) (hξ : ξ ≠ 0) (α : ℝ) :
    IntegrableOn (fun τ => (∫ σ, lev b n (angle ξ σ) * twin (f τ) ξ σ α ∂sphereLaw) - rateMass (lev b n) * tone (f τ) ξ α) (Ioc s t) ∧
    |tone (f t) ξ α - tone (f s) ξ α - ∫ τ in Ioc s t,
        ((∫ σ, lev b n (angle ξ σ) * twin (f τ) ξ σ α ∂sphereLaw) - rateMass (lev b n) * tone (f τ) ξ α)| ≤
      3*‖ξ‖^2*rateMass (leakAt b n)*(1+4*E)*(t-s) := by
  have hi := h.gust_int hb h0 hst.le (wave_cont ξ α).measurable (wave_le ξ α) n
  have hi' : Integrable (fun τ => ∫ z, gust b f n (wave ξ α) (τ,z) ∂collisionLaw) (volume.restrict (Ioc s t)) := by
    let := collision_sigma_finite
    exact Integrable.integral_prod_left hi
  have hc := h.cut_wave hb hb0 hb2 h0 hst n ξ α
  have e : (fun τ => (∫ z, gust b f n (wave ξ α) (τ,z) ∂collisionLaw)/2) =ᵐ[volume.restrict (Ioc s t)]
      fun τ => (∫ σ, lev b n (angle ξ σ) * twin (f τ) ξ σ α ∂sphereLaw) - rateMass (lev b n) * tone (f τ) ξ α := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    exact h.bobylev hb (h0.trans hτ.1.le) n hξ α
  refine ⟨(hi'.div_const 2).congr e,?_⟩
  rw [← integral_congr_ae e,integral_div]
  have e₂ : (∫ p, gust b f n (wave ξ α) p ∂span s t) = ∫ τ in Ioc s t, ∫ z, gust b f n (wave ξ α) (τ,z) ∂collisionLaw := by
    let := collision_sigma_finite
    exact integral_prod _ hi
  rw [← e₂]
  exact hc

end Kinetic.NoCut
end
