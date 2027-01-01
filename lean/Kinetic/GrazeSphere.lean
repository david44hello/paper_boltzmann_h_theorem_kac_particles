module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.ImpactCost
public import Kinetic.ImpactGeometry
public import Kinetic.AngularSecond
public import Kinetic.PlanarSpin
public import Kinetic.Particles

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Graze

/-- An angular weight with a finite total rate. -/
structure Rate (β : ℝ → ℝ) : Prop where
  meas : Measurable β
  nn : ∀ θ, 0 ≤ β θ
  fin : (∫⁻ θ in Ioo (0:ℝ) Real.pi, ENNReal.ofReal (β θ * Real.sin θ / 2)) < ⊤

/-- Grazing angular weights with a finite total rate. -/
structure Grazing (β : ℕ → ℝ → ℝ) : Prop where
  meas : ∀ n, Measurable (β n)
  nn : ∀ n θ, 0 ≤ β n θ
  fin : ∀ n, (∫⁻ θ in Ioo (0:ℝ) Real.pi, ENNReal.ofReal (β n θ * Real.sin θ / 2)) < ⊤
  second : ∀ n, angularMoment (β n) 2 ≤ 17
  limit : Tendsto (fun n => angularMoment (β n) 2) atTop (𝓝 16)
  tail : ∀ θ₀ > (0:ℝ), Tendsto (fun n => ∫⁻ θ in Ioo θ₀ Real.pi,
    ENNReal.ofReal (β n θ * Real.sin θ / 2)) atTop (𝓝 0)

theorem Grazing.rate {β : ℕ → ℝ → ℝ} (h : Grazing β) (n : ℕ) : Rate (β n) := ⟨h.meas n,h.nn n,h.fin n⟩

theorem sphere_angle {g : ℝ → ℝ} (hg : Measurable g) (h0 : ∀ θ, 0 ≤ g θ) {k : Vel} (hk : k ≠ 0) :
    (∫⁻ σ, ENNReal.ofReal (g (angle k σ)) ∂sphereLaw) =
      ∫⁻ θ in Ioo (0:ℝ) Real.pi, ENNReal.ofReal (g θ * Real.sin θ / 2) := by
  have h := impactCost_integral (b := fun θ => g θ / θ^2) (hg.div (measurable_id.pow_const 2))
    (fun θ _ => div_nonneg (h0 θ) (sq_nonneg θ)) (z := ((0:Vel),k)) (norm_pos_iff.mpr hk)
  rw [angularMoment] at h
  refine (lintegral_congr_ae ?_).trans (h.trans (setLIntegral_congr_fun measurableSet_Ioo
    fun θ hθ => ?_))
  · filter_upwards [angle_regular hk] with σ hσ
    have h₁ : angle k σ ≠ 0 := hσ.1.1.ne'
    simp only [impactCost,impact]
    rw [max_eq_right (div_nonneg (h0 _) (sq_nonneg _)),div_mul_cancel₀ _ (pow_ne_zero 2 h₁)]
  · have h₁ : θ ≠ 0 := hθ.1.ne'
    simp only [Real.rpow_two]
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 h₁)]

theorem angle_meas (k : Vel) : Measurable (angle k) := by
  have h : Measurable (fun σ : Direction => inner ℝ k σ.val / ‖k‖) := by fun_prop
  exact Real.continuous_arccos.measurable.comp h

theorem angle_nn (k : Vel) (σ : Direction) : 0 ≤ angle k σ := Real.arccos_nonneg _

variable {β : ℕ → ℝ → ℝ} {k : Vel}

theorem Rate.wint {β : ℝ → ℝ} (h : Rate β) (hk : k ≠ 0) :
    Integrable (fun σ => β (angle k σ)) sphereLaw := by
  refine ⟨(h.meas.comp (angle_meas k)).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun σ => h.nn _),sphere_angle h.meas h.nn hk]
  exact h.fin

theorem Rate.fint {β : ℝ → ℝ} (h : Rate β) (hk : k ≠ 0) {F : Direction → ℝ} (hm : Measurable F)
    {C : ℝ} (hC : ∀ σ, |F σ| ≤ C) : Integrable (fun σ => β (angle k σ) * F σ) sphereLaw :=
  (h.wint hk).mul_bdd (c := C) hm.aestronglyMeasurable (ae_of_all _ hC)

theorem Grazing.wm (h : Grazing β) (n : ℕ) (k : Vel) : Measurable (fun σ => β n (angle k σ)) :=
  (h.meas n).comp (angle_meas k)

theorem Grazing.wint (h : Grazing β) (hk : k ≠ 0) (n : ℕ) :
    Integrable (fun σ => β n (angle k σ)) sphereLaw := (h.rate n).wint hk

theorem Grazing.fint (h : Grazing β) (hk : k ≠ 0) (n : ℕ) {F : Direction → ℝ} (hm : Measurable F)
    {C : ℝ} (hC : ∀ σ, |F σ| ≤ C) : Integrable (fun σ => β n (angle k σ) * F σ) sphereLaw :=
  (h.rate n).fint hk hm hC

theorem Grazing.square_lint (h : Grazing β) (hk : k ≠ 0) (n : ℕ) :
    (∫⁻ σ, ENNReal.ofReal (β n (angle k σ) * angle k σ ^ 2) ∂sphereLaw) = angularMoment (β n) 2 := by
  have h₁ := sphere_angle (g := fun θ => β n θ * θ^2) ((h.meas n).mul (measurable_id.pow_const 2))
    (fun θ => mul_nonneg (h.nn n θ) (sq_nonneg θ)) hk
  refine h₁.trans ?_
  simp only [angularMoment,Real.rpow_two]

theorem Grazing.square_int (h : Grazing β) (hk : k ≠ 0) (n : ℕ) :
    Integrable (fun σ => β n (angle k σ) * angle k σ ^ 2) sphereLaw ∧
    (∫ σ, β n (angle k σ) * angle k σ ^ 2 ∂sphereLaw) = (angularMoment (β n) 2).toReal := by
  have h0 (σ : Direction) : 0 ≤ β n (angle k σ) * angle k σ ^ 2 := mul_nonneg (h.nn n _) (sq_nonneg _)
  have hm : Measurable (fun σ => β n (angle k σ) * angle k σ ^ 2) :=
    (h.wm n k).mul ((angle_meas k).pow_const 2)
  refine ⟨⟨hm.aestronglyMeasurable,?_⟩,?_⟩
  · rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ h0),h.square_lint hk n]
    exact (h.second n).trans_lt (by norm_num)
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h0) hm.aestronglyMeasurable,h.square_lint hk n]

theorem Grazing.square_le (h : Grazing β) (hk : k ≠ 0) (n : ℕ) :
    (∫ σ, β n (angle k σ) * angle k σ ^ 2 ∂sphereLaw) ≤ 17 := by
  rw [(h.square_int hk n).2]
  have := ENNReal.toReal_mono (by norm_num) (h.second n)
  simpa using this

theorem Grazing.square_limit (h : Grazing β) (hk : k ≠ 0) :
    Tendsto (fun n => ∫ σ, β n (angle k σ) * angle k σ ^ 2 ∂sphereLaw) atTop (𝓝 16) := by
  simp_rw [(h.square_int hk _).2]
  have := (ENNReal.tendsto_toReal (by norm_num : (16:ℝ≥0∞) ≠ ⊤)).comp h.limit
  have e : (16:ℝ≥0∞).toReal = 16 := by norm_num
  rw [e] at this
  exact this

theorem Grazing.tail_limit (h : Grazing β) (hk : k ≠ 0) {θ₀ : ℝ} (hθ : 0 < θ₀) :
    Tendsto (fun n => ∫ σ, β n (angle k σ) * (Ioi θ₀).indicator (fun _ => 1) (angle k σ) ∂sphereLaw)
      atTop (𝓝 0) := by
  have him : Measurable ((Ioi θ₀).indicator fun _ => (1:ℝ)) := measurable_const.indicator measurableSet_Ioi
  have hi0 (θ : ℝ) : 0 ≤ (Ioi θ₀).indicator (fun _ => (1:ℝ)) θ :=
    indicator_nonneg (fun _ _ => zero_le_one) θ
  have he (n) : (∫ σ, β n (angle k σ) * (Ioi θ₀).indicator (fun _ => 1) (angle k σ) ∂sphereLaw) =
      (∫⁻ θ in Ioo θ₀ Real.pi, ENNReal.ofReal (β n θ * Real.sin θ / 2)).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun σ => mul_nonneg (h.nn n _) (hi0 _))
      ((h.wm n k).mul (him.comp (angle_meas k))).aestronglyMeasurable,
      sphere_angle (g := fun θ => β n θ * (Ioi θ₀).indicator (fun _ => 1) θ) ((h.meas n).mul him)
        (fun θ => mul_nonneg (h.nn n _) (hi0 _)) hk]
    congr 1
    have e₁ : (fun θ => ENNReal.ofReal (β n θ * (Ioi θ₀).indicator (fun _ => 1) θ * Real.sin θ / 2)) =
        (Ioi θ₀).indicator (fun θ => ENNReal.ofReal (β n θ * Real.sin θ / 2)) := by
      ext θ
      by_cases hh : θ ∈ Ioi θ₀
      · simp [hh]
      · simp [hh]
    rw [e₁,setLIntegral_indicator measurableSet_Ioi]
    congr 2
    ext θ
    simp only [mem_inter_iff,mem_Ioi,mem_Ioo]
    constructor
    · rintro ⟨a,b,c⟩
      exact ⟨a,c⟩
    · rintro ⟨a,c⟩
      exact ⟨a,hθ.trans a,c⟩
  simp_rw [he]
  have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (h.tail θ₀ hθ)
  rw [ENNReal.toReal_zero] at this
  exact this

/-- Bounded functions that are small to second order do not contribute in the limit. -/
theorem Grazing.vanish (h : Grazing β) (hk : k ≠ 0) {F : Direction → ℝ} (hm : Measurable F) {C : ℝ}
    (hC : ∀ σ, |F σ| ≤ C) (ho : ∀ ε > 0, ∃ θ₀ > 0, ∀ σ, angle k σ ≤ θ₀ → |F σ| ≤ ε * angle k σ ^ 2) :
    Tendsto (fun n => ∫ σ, β n (angle k σ) * F σ ∂sphereLaw) atTop (𝓝 0) := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC (unitDir k))
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨θ₀,hθ,hF⟩ := ho (ε/40) (by positivity)
  have ht := (h.tail_limit hk hθ).const_mul C
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (half_pos hε))] with n hn
  have him : Measurable (fun σ => (Ioi θ₀).indicator (fun _ => (1:ℝ)) (angle k σ)) :=
    (measurable_const.indicator measurableSet_Ioi).comp (angle_meas k)
  have hib (σ : Direction) : |(Ioi θ₀).indicator (fun _ => (1:ℝ)) (angle k σ)| ≤ 1 := by
    by_cases hh : angle k σ ∈ Ioi θ₀
    · simp [hh]
    · simp [hh]
  have i₁ := (h.square_int hk n).1.const_mul (ε/40)
  have i₂ := (h.fint hk n him hib).const_mul C
  have hle : ∀ σ, ‖β n (angle k σ) * F σ‖ ≤ ε/40 * (β n (angle k σ) * angle k σ ^ 2) +
      C * (β n (angle k σ) * (Ioi θ₀).indicator (fun _ => 1) (angle k σ)) := by
    intro σ
    have hb := h.nn n (angle k σ)
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hb]
    by_cases hh : angle k σ ≤ θ₀
    · rw [indicator_of_notMem (by simpa using hh)]
      have := mul_le_mul_of_nonneg_left (hF σ hh) hb
      linarith
    · rw [indicator_of_mem (by simpa using hh)]
      have h₁ := mul_le_mul_of_nonneg_left (hC σ) hb
      have h₂ : 0 ≤ ε/40 * (β n (angle k σ) * angle k σ ^ 2) := by positivity
      linarith
  have := norm_integral_le_of_norm_le (i₁.add i₂) (ae_of_all _ hle)
  simp only [Pi.add_apply] at this
  rw [integral_add i₁ i₂,integral_const_mul,integral_const_mul] at this
  rw [dist_zero_right]
  have h₃ := mul_le_mul_of_nonneg_left (h.square_le hk n) (show 0 ≤ ε/40 by positivity)
  linarith

/-- A bound for functions of second order. -/
theorem Grazing.quad_bound (h : Grazing β) (hk : k ≠ 0) (n : ℕ) {F : Direction → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hF : ∀ σ, |F σ| ≤ C * angle k σ ^ 2) : |∫ σ, β n (angle k σ) * F σ ∂sphereLaw| ≤ 17 * C := by
  have := norm_integral_le_of_norm_le ((h.square_int hk n).1.const_mul C)
    (f := fun σ => β n (angle k σ) * F σ) (ae_of_all _ fun σ => by
      have hb := h.nn n (angle k σ)
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hb]
      refine (mul_le_mul_of_nonneg_left (hF σ) hb).trans (le_of_eq ?_)
      ring)
  rw [integral_const_mul,Real.norm_eq_abs] at this
  refine this.trans ((mul_le_mul_of_nonneg_left (h.square_le hk n) hC).trans (le_of_eq ?_))
  ring

/-- The angular weight does not change under an isometry that fixes the axis. -/
theorem turn_rate {β : ℝ → ℝ} (hβ : Measurable β) (R : Vel ≃ₗᵢ[ℝ] Vel) (hR : R k = k) {F : Direction → ℝ}
    (hm : Measurable F) :
    (∫ σ, β (angle k σ) * F (dirMap R σ) ∂sphereLaw) = ∫ σ, β (angle k σ) * F σ ∂sphereLaw := by
  have ha (σ : Direction) : angle k (dirMap R σ) = angle k σ := by
    have he := R.inner_map_map k σ.val
    rw [hR] at he
    change Real.arccos (inner ℝ k (R σ.val) / ‖k‖) = _
    rw [he]
    rfl
  have hp := direction_preserving R
  have := integral_map (μ := sphereLaw) hp.measurable.aemeasurable
    (f := fun σ => β (angle k σ) * F σ) ((hβ.comp (angle_meas k)).mul hm).aestronglyMeasurable
  rw [hp.map_eq] at this
  rw [this]
  simp only [ha]

theorem turn_integral (h : Grazing β) (n : ℕ) (R : Vel ≃ₗᵢ[ℝ] Vel) (hR : R k = k) {F : Direction → ℝ}
    (hm : Measurable F) :
    (∫ σ, β n (angle k σ) * F (dirMap R σ) ∂sphereLaw) = ∫ σ, β n (angle k σ) * F σ ∂sphereLaw :=
  turn_rate (h.meas n) R hR hm

/-- The step on the sphere. -/
def step (k : Vel) (σ : Direction) : Vel := ‖k‖ • σ.val - k

theorem step_meas (k : Vel) : Measurable (step k) := by
  unfold step
  fun_prop

theorem step_norm (k : Vel) (σ : Direction) : ‖step k σ‖ ≤ angle k σ * ‖k‖ := impact_chord k σ

theorem step_bound (k : Vel) (σ : Direction) : ‖step k σ‖ ≤ 2 * ‖k‖ := by
  refine (norm_sub_le _ _).trans (le_of_eq ?_)
  rw [norm_direction_scaled]
  ring

theorem cos_eq (hk : k ≠ 0) (σ : Direction) :
    inner ℝ k (‖k‖ • σ.val) = ‖k‖^2 * Real.cos (angle k σ) := by
  have hk' := norm_pos_iff.mpr hk
  rw [angle_cosine hk',real_inner_smul_right]
  field_simp

theorem step_axis (hk : k ≠ 0) (σ : Direction) :
    inner ℝ k (step k σ) = -(‖k‖^2 * (1 - Real.cos (angle k σ))) := by
  rw [step,inner_sub_right,cos_eq hk,real_inner_self_eq_norm_sq]
  ring

theorem step_square (hk : k ≠ 0) (σ : Direction) :
    ‖step k σ‖^2 = 2 * ‖k‖^2 * (1 - Real.cos (angle k σ)) := by
  rw [step,norm_sub_sq_real,norm_direction_scaled,real_inner_comm,cos_eq hk]
  ring

theorem step_flip (hk : k ≠ 0) (σ : Direction) :
    step k σ + step k (dirMap (axialTurn k) σ) = (-2 * (1 - Real.cos (angle k σ))) • k := by
  have hk' := norm_pos_iff.mpr hk
  change (‖k‖ • σ.val - k) + (‖k‖ • (axialTurn k σ.val) - k) = _
  rw [axialTurn,Submodule.reflection_singleton_apply,two_smul ℕ,angle_cosine hk']
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [smul_sub,smul_add,smul_smul]
  have h : ‖k‖ * (inner ℝ k σ.val / ‖k‖^2) = inner ℝ k σ.val / ‖k‖ := by field_simp
  rw [h]
  module

theorem drop_nn (θ : ℝ) : 0 ≤ 1 - Real.cos θ := by linarith [Real.cos_le_one θ]
theorem drop_two (θ : ℝ) : 1 - Real.cos θ ≤ 2 := by linarith [Real.neg_one_le_cos θ]
theorem drop_sq (θ : ℝ) : 1 - Real.cos θ ≤ θ^2/2 := by linarith [Real.one_sub_sq_div_two_le_cos (x := θ)]

theorem drop_meas (k : Vel) : Measurable (fun σ => 1 - Real.cos (angle k σ)) :=
  measurable_const.sub (Real.measurable_cos.comp (angle_meas k))

theorem Grazing.drop_limit (h : Grazing β) (hk : k ≠ 0) :
    Tendsto (fun n => ∫ σ, β n (angle k σ) * (1 - Real.cos (angle k σ)) ∂sphereLaw) atTop (𝓝 8) := by
  have hpi (σ : Direction) : angle k σ ≤ Real.pi := Real.arccos_le_pi _
  have hm : Measurable (fun σ => (1 - Real.cos (angle k σ)) - angle k σ ^ 2 / 2) :=
    (drop_meas k).sub (((angle_meas k).pow_const 2).div_const 2)
  have hC (σ : Direction) : |(1 - Real.cos (angle k σ)) - angle k σ ^ 2 / 2| ≤ 2 + Real.pi^2/2 := by
    have h₁ := pow_le_pow_left₀ (angle_nn k σ) (hpi σ) 2
    rw [abs_le]
    constructor <;> linarith [drop_nn (angle k σ),drop_two (angle k σ),sq_nonneg (angle k σ),sq_nonneg Real.pi]
  have hv := h.vanish hk hm hC fun ε hε => by
    refine ⟨min 1 ε,lt_min zero_lt_one hε,fun σ hσ => ?_⟩
    have h0 := angle_nn k σ
    have h₁ : |angle k σ| ≤ 1 := by rw [abs_of_nonneg h0]; exact hσ.trans (min_le_left _ _)
    have h₂ := Real.cos_bound h₁
    rw [abs_of_nonneg h0] at h₂
    have e : (1 - Real.cos (angle k σ)) - angle k σ ^ 2 / 2 =
        -(Real.cos (angle k σ) - (1 - angle k σ ^ 2 / 2)) := by ring
    rw [e,abs_neg]
    refine h₂.trans ?_
    rw [abs_of_nonneg h0] at h₁
    have h₃ : angle k σ ^ 2 ≤ ε := by
      have := hσ.trans (min_le_right _ _)
      nlinarith
    calc angle k σ ^ 4 * (5/96) ≤ angle k σ ^ 2 * angle k σ ^ 2 := by nlinarith [sq_nonneg (angle k σ ^ 2)]
      _ ≤ ε * angle k σ ^ 2 := mul_le_mul_of_nonneg_right h₃ (sq_nonneg _)
  have hs := hv.add ((h.square_limit hk).div_const 2)
  norm_num at hs
  refine hs.congr fun n => ?_
  rw [← integral_div,← integral_add (h.fint hk n hm hC) ((h.square_int hk n).1.div_const 2)]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  simp only
  ring

/-- The mean of the first order is exact. -/
theorem Grazing.first_exact (h : Grazing β) (hk : k ≠ 0) (A : Vel →L[ℝ] ℝ) (n : ℕ) :
    (∫ σ, β n (angle k σ) * A (step k σ) ∂sphereLaw) =
      -A k * ∫ σ, β n (angle k σ) * (1 - Real.cos (angle k σ)) ∂sphereLaw := by
  have hm : Measurable (fun σ => A (step k σ)) := A.continuous.measurable.comp (step_meas k)
  have hb (σ : Direction) : |A (step k σ)| ≤ ‖A‖ * (2 * ‖k‖) :=
    (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (step_bound k σ) (norm_nonneg _))
  have hR : axialTurn k k = k :=
    Submodule.reflection_mem_subspace_eq_self (Submodule.subset_span (mem_singleton k))
  · have h₁ := turn_integral h n (axialTurn k) hR hm
    have h₂ : (∫ σ, β n (angle k σ) * A (step k σ) ∂sphereLaw) +
        (∫ σ, β n (angle k σ) * A (step k (dirMap (axialTurn k) σ)) ∂sphereLaw) =
        ∫ σ, (-2 * A k) * (β n (angle k σ) * (1 - Real.cos (angle k σ))) ∂sphereLaw := by
      have i₂ : Integrable (fun σ => β n (angle k σ) * A (step k (dirMap (axialTurn k) σ))) sphereLaw :=
        h.fint hk n (hm.comp (dirMap_continuous _).measurable) fun σ => hb _
      rw [← integral_add (h.fint hk n hm hb) i₂]
      refine integral_congr_ae (ae_of_all _ fun σ => ?_)
      simp only
      rw [← mul_add,← map_add,step_flip hk,map_smul,smul_eq_mul]
      ring
    rw [h₁,integral_const_mul] at h₂
    linarith

/-- The mean of the first order. -/
theorem Grazing.first (h : Grazing β) (hk : k ≠ 0) (A : Vel →L[ℝ] ℝ) :
    Tendsto (fun n => ∫ σ, β n (angle k σ) * A (step k σ) ∂sphereLaw) atTop (𝓝 (-8 * A k)) := by
  simp_rw [h.first_exact hk A]
  have := (h.drop_limit hk).const_mul (-A k)
  rwa [show -A k * 8 = -8 * A k by ring] at this

end Graze

end Kinetic
end
