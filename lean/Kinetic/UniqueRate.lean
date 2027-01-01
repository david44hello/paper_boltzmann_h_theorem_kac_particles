module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.UniqueGap
public import Kinetic.UniqueWide

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic

namespace Unique

open Weak Graze Tail

variable {γ C : ℝ} {b : ℝ → ℝ} {β : ℝ → ℝ} {Φ : Collision → ℝ} {H : Pair → ℝ}

/-- The total rate as a real number. -/
def rateMass (β : ℝ → ℝ) : ℝ := (∫⁻ θ in Ioo (0:ℝ) Real.pi, ENNReal.ofReal (β θ * Real.sin θ / 2)).toReal

theorem rate_total (h : Rate β) {k : Vel} (hk : k ≠ 0) : (∫ σ, β (angle k σ) ∂sphereLaw) = rateMass β := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun σ => h.nn _)
    (h.meas.comp (Graze.angle_meas k)).aestronglyMeasurable,sphere_angle h.meas h.nn hk]
  rfl

/-- Rates with bounded factors and an integrable function of the pair before the collision. -/
theorem rate_int (h : Rate β) (hm : Measurable Φ) (hb : ∀ z, |Φ z| ≤ C) (hHm : Measurable H)
    (hH : Integrable H) :
    Integrable (fun z => β (impact z) * Φ z * H z.1) collisionLaw ∧
    (∫ z, β (impact z) * Φ z * H z.1 ∂collisionLaw) =
      ∫ p : Pair, (∫ σ, β (angle p.2 σ) * Φ (p,σ) ∂sphereLaw) * H p := by
  let := sphere_prob
  have hr : Measurable (fun z : Collision => β (impact z)) := h.meas.comp impact_meas
  have hx : Measurable (fun z : Collision => H z.1) := hHm.comp measurable_fst
  have hC : 0 ≤ C := (abs_nonneg _).trans (hb ((0,0),unitDir 0))
  have hi : Integrable (fun z => β (impact z) * Φ z * H z.1) collisionLaw := by
    refine ⟨((hr.mul hm).mul hx).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have hle (z : Collision) : ENNReal.ofReal ‖β (impact z) * Φ z * H z.1‖ ≤
        ENNReal.ofReal (β (impact z)) * ENNReal.ofReal (C * |H z.1|) := by
      rw [← ENNReal.ofReal_mul (h.nn _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (h.nn _),mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hb z) (abs_nonneg _)) (h.nn _)
    refine (lintegral_mono hle).trans_lt ?_
    have hm₂ : Measurable (fun z : Collision => ENNReal.ofReal (β (impact z)) *
        ENNReal.ofReal (C * |H z.1|)) := hr.ennreal_ofReal.mul (hx.abs.const_mul C).ennreal_ofReal
    rw [collisionLaw,lintegral_prod _ hm₂.aemeasurable]
    have he : (∫⁻ p : Pair, ∫⁻ σ, ENNReal.ofReal (β (impact (p,σ))) *
        ENNReal.ofReal (C * |H p|) ∂sphereLaw) =
        ∫⁻ p : Pair, (∫⁻ θ in Ioo (0:ℝ) Real.pi, ENNReal.ofReal (β θ * Real.sin θ / 2)) *
          ENNReal.ofReal (C * |H p|) := by
      refine lintegral_congr_ae ?_
      filter_upwards [pair_norm_pos] with p hp
      change (∫⁻ σ, ENNReal.ofReal (β (angle p.2 σ)) * ENNReal.ofReal (C * |H p|) ∂sphereLaw) = _
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
        sphere_angle h.meas h.nn (norm_pos_iff.mp hp)]
    change (∫⁻ p : Pair, ∫⁻ σ, ENNReal.ofReal (β (impact (p,σ))) *
        ENNReal.ofReal (C * |H p|) ∂sphereLaw) < ⊤
    rw [he,lintegral_const_mul' _ _ h.fin.ne]
    refine ENNReal.mul_lt_top h.fin ?_
    have := (hH.abs.const_mul C).2
    rwa [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun p => mul_nonneg hC (abs_nonneg _))] at this
  refine ⟨hi,?_⟩
  rw [collisionLaw,integral_prod _ hi]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  exact integral_mul_const (H p) (fun σ => β (angle p.2 σ) * Φ (p,σ))

/-- The exchange of the pairs before and after the collision. -/
theorem rate_swap (h : Rate β) (hm : Measurable Φ) (hb : ∀ z, |Φ z| ≤ C) (hHm : Measurable H)
    (hH : Integrable H) :
    Integrable (fun z => β (impact z) * Φ (reverseCollision z) * H (reverseCollision z).1) collisionLaw ∧
    (∫ z, β (impact z) * Φ (reverseCollision z) * H (reverseCollision z).1 ∂collisionLaw) =
      ∫ z, β (impact z) * Φ z * H z.1 ∂collisionLaw := by
  obtain ⟨hi,_⟩ := rate_int h hm hb hHm hH
  let W (z : Collision) := β (impact z) * Φ z * H z.1
  have hWm : Measurable W := ((h.meas.comp impact_meas).mul hm).mul (hHm.comp measurable_fst)
  have he : (fun z => β (impact z) * Φ (reverseCollision z) * H (reverseCollision z).1) =
      fun z => W (reverseCollision z) := by
    ext z
    simp only [W,reverse_angle]
  rw [he]
  refine ⟨reverse_preserving.integrable_comp_of_integrable (g := W) hi,?_⟩
  have := integral_map (μ := collisionLaw) reverseCollision_measurable.aemeasurable
    (f := W) hWm.aestronglyMeasurable
  rw [reverse_preserving.map_eq] at this
  exact this.symm

/-- The rate with the square of the angle. -/
theorem bow_rate (hb : Measurable b) (h0 : ∀ θ, 0 ≤ b θ) (h : bowMoment b < ⊤) :
    Rate (fun θ => b θ * bow θ ^ 2) :=
  ⟨hb.mul (bow_meas.pow_const 2),fun θ => mul_nonneg (h0 θ) (sq_nonneg _),h⟩

theorem const_rate (h : Rate β) (hHm : Measurable H) (hH : Integrable H) :
    Integrable (fun z => β (impact z) * (H z.1 + H (reverseCollision z).1)) collisionLaw ∧
    (∫ z, β (impact z) * (H z.1 + H (reverseCollision z).1) ∂collisionLaw) = 2 * (rateMass β * ∫ p, H p) := by
  have hc : ∀ z : Collision, |(fun _ : Collision => (1:ℝ)) z| ≤ 1 := fun z => by simp
  obtain ⟨i₁,e₁⟩ := rate_int h measurable_const hc hHm hH
  obtain ⟨i₂,e₂⟩ := rate_swap h measurable_const hc hHm hH
  have e₃ : (∫ p : Pair, (∫ σ, β (angle p.2 σ) * 1 ∂sphereLaw) * H p) = rateMass β * ∫ p, H p := by
    rw [← integral_const_mul]
    refine integral_congr_ae (pair_norm_pos.mono fun p hp => ?_)
    simp only [mul_one]
    rw [rate_total h (norm_pos_iff.mp hp)]
  have e₄ : (fun z => β (impact z) * (H z.1 + H (reverseCollision z).1)) =
      fun z => β (impact z) * 1 * H z.1 + β (impact z) * 1 * H (reverseCollision z).1 := by
    ext z
    ring
  rw [e₄]
  refine ⟨i₁.add i₂,?_⟩
  rw [integral_add i₁ i₂,e₂,e₁,e₃]
  ring

theorem pair_square (c k : Vel) : ‖c + (1/2:ℝ) • k‖^2 + ‖c - (1/2:ℝ) • k‖^2 = 2*‖c‖^2 + ‖k‖^2/2 := by
  rw [norm_add_sq_real,norm_sub_sq_real,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  ring

/-- A Maxwellian does not change in a collision. -/
theorem maxwell_pair (m θ : ℝ) (e c k l : Vel) (h : ‖l‖ = ‖k‖) :
    pairValue (maxwellian m e θ) c l = pairValue (maxwellian m e θ) c k := by
  have key (k : Vel) : pairValue (maxwellian m e θ) c k = (m * (2*Real.pi*θ)^(-3/2:ℝ))^2 *
      Real.exp (-(2*‖c-e‖^2+‖k‖^2/2)/(2*θ)) := by
    unfold pairValue maxwellian
    have h₁ : c + (1/2:ℝ) • k - e = (c-e) + (1/2:ℝ) • k := by abel
    have h₂ : c - (1/2:ℝ) • k - e = (c-e) - (1/2:ℝ) • k := by abel
    rw [h₁,h₂,← pair_square (c-e) k]
    have : Real.exp (-(‖c-e + (1/2:ℝ) • k‖^2 + ‖c-e - (1/2:ℝ) • k‖^2)/(2*θ)) =
        Real.exp (-‖c-e + (1/2:ℝ) • k‖^2/(2*θ)) * Real.exp (-‖c-e - (1/2:ℝ) • k‖^2/(2*θ)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [this]
    ring
  rw [key,key,h]

/-- The comparison state with the exponent φ. -/
def tilt (M φ : Density) (v : Vel) : ℝ := M v * Real.exp (φ v)

theorem tilt_pair (M φ : Density) (c k : Vel) :
    pairValue (tilt M φ) c k = pairValue M c k * Real.exp (pairTest φ c k) := by
  unfold pairValue tilt pairTest
  rw [Real.exp_add]
  ring

theorem tilt_post {M φ : Density} (hM : ExactMaxwellian M) (z : Collision) :
    binaryDensity (tilt M φ) (reverseCollision z).1 =
      binaryDensity (tilt M φ) z.1 * Real.exp (jump φ z) := by
  obtain ⟨m,_,e,θ,_,rfl⟩ := hM
  change pairValue _ z.1.1 (‖z.1.2‖ • z.2.val) = pairValue _ z.1.1 z.1.2 * _
  rw [tilt_pair,tilt_pair,maxwell_pair m θ e z.1.1 z.1.2 _ (norm_direction_scaled _ _),mul_assoc,← Real.exp_add]
  congr 2
  unfold jump
  ring

theorem exact_below {M : Density} (hM : ExactMaxwellian M) : ∃ A a, 0 < A ∧ 0 < a ∧ Measurable M ∧
    (∀ v, 0 < M v) ∧ ∀ v, M v ≤ A * Real.exp (-a*‖v‖^2) := by
  obtain ⟨m,hm,e,θ,hθ,rfl⟩ := hM
  refine ⟨m*(2*Real.pi*θ)^(-3/2:ℝ)*Real.exp (‖e‖^2/(2*θ)),1/(4*θ),by positivity,by positivity,
    by unfold maxwellian; fun_prop,maxwell_pos e hm hθ,fun v => ?_⟩
  unfold maxwellian
  rw [mul_assoc _ (Real.exp (‖e‖^2/(2*θ))),← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have h₁ : ‖v‖^2 ≤ 2*‖v-e‖^2 + 2*‖e‖^2 := by
    have h₂ := pow_le_pow_left₀ (norm_nonneg v) (by simpa using norm_add_le (v-e) e) 2
    nlinarith [sq_nonneg (‖v-e‖-‖e‖)]
  have h₂ : -(1/(4*θ))*‖v‖^2 = -(‖v‖^2/2)/(2*θ) := by field_simp; ring
  rw [h₂,← add_div]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem tilt_below {M φ : Density} {A a R : ℝ} (hA : 0 < A) (hMm : Measurable M) (hMp : ∀ v, 0 < M v)
    (hMl : ∀ v, M v ≤ A * Real.exp (-a*‖v‖^2)) (hφ : Measurable φ) (hR : ∀ᵐ v, |φ v| ≤ R) :
    Below (A*Real.exp R) a (tilt M φ) := by
  refine ⟨hMm.mul hφ.exp,fun v => mul_pos (hMp v) (Real.exp_pos _),hR.mono fun v hv => ?_⟩
  have h₁ : Real.exp (φ v) ≤ Real.exp R := Real.exp_le_exp.mpr ((le_abs_self _).trans hv)
  calc tilt M φ v ≤ (A * Real.exp (-a*‖v‖^2)) * Real.exp R :=
        mul_le_mul (hMl v) h₁ (Real.exp_pos _).le (by positivity)
    _ = _ := by ring

theorem pair_ae {P : Vel → Prop} (h : ∀ᵐ v, P v) : ∀ᵐ z : Pair, P (z.1 + (1/2:ℝ) • z.2) ∧ P (z.1 - (1/2:ℝ) • z.2) := by
  have h₁ : ∀ᵐ z : Pair, P z.1 ∧ P z.2 := by
    have a : ∀ᵐ z : Pair, P z.1 := Measure.quasiMeasurePreserving_fst.ae h
    have b : ∀ᵐ z : Pair, P z.2 := Measure.quasiMeasurePreserving_snd.ae h
    filter_upwards [a,b] with z ha hb using ⟨ha,hb⟩
  exact coordinate_volume.quasiMeasurePreserving.ae h₁

theorem power_ball {s : ℝ} (hs : -3 < s) : IntegrableOn (fun k : Vel => ‖k‖^s) (Metric.ball 0 1) := by
  refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := -s) (by rw [vel_finrank]; norm_num)
    (by rw [vel_finrank]; push_cast; linarith) (ae_of_all _ fun k => ?_) (by fun_prop : Measurable fun k : Vel => ‖k‖^s).aestronglyMeasurable
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),one_mul,neg_neg]

theorem pair_weight {A a : ℝ} {g : Density} (hA : 0 < A) (ha : 0 < a) (hl : -4 ≤ γ) (hg : γ < 0)
    (h : Below A a g) : Integrable (fun z : Pair => ‖z.2‖^(γ+2) * binaryDensity g z) := by
  have hga := h.admissible hA ha
  have h₁ : Integrable (fun z : Pair => (A^2*Real.exp (-(2*a)*‖z.1‖^2)) *
      (Metric.ball (0:Vel) 1).indicator (fun k => ‖k‖^(γ+2)) z.2) :=
    ((gauss_int (b := 2*a) (by positivity)).const_mul (A^2)).mul_prod
      ((integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr (power_ball (by linarith)))
  have hpm : Measurable (fun z : Pair => ‖z.2‖^(γ+2)) := by fun_prop
  refine (h₁.add (binary_moment hga).1).mono' (hpm.mul (binary_measurable h.meas)).aestronglyMeasurable ?_
  filter_upwards [pair_ae h.le,pair_norm_pos] with z ⟨h₂,h₃⟩ hz
  have hn := binary_nn hga z
  have hp : 0 ≤ ‖z.2‖^(γ+2) := Real.rpow_nonneg (norm_nonneg _) _
  rw [Real.norm_of_nonneg (mul_nonneg hp hn)]
  simp only [Pi.add_apply]
  by_cases hk : ‖z.2‖ < 1
  · rw [indicator_of_mem (by simpa using hk)]
    have h₄ : binaryDensity g z ≤ A^2*Real.exp (-(2*a)*‖z.1‖^2) := by
      have h₅ := mul_le_mul h₂ h₃ (h.pos _).le (by positivity)
      refine h₅.trans ?_
      have h₆ : A * Real.exp (-a*‖z.1 + (1/2:ℝ) • z.2‖^2) * (A * Real.exp (-a*‖z.1 - (1/2:ℝ) • z.2‖^2)) =
          A^2*Real.exp (-a*(‖z.1 + (1/2:ℝ) • z.2‖^2 + ‖z.1 - (1/2:ℝ) • z.2‖^2)) := by
        rw [mul_add,Real.exp_add]
        ring
      rw [h₆,pair_square]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      nlinarith [mul_nonneg ha.le (sq_nonneg ‖z.2‖)]
    have := mul_le_mul_of_nonneg_left h₄ hp
    have : 0 ≤ ‖z.2‖^2 * binaryDensity g z := by positivity
    linarith
  · rw [indicator_of_notMem (by simpa using hk),mul_zero,zero_add]
    refine mul_le_mul_of_nonneg_right ?_ hn
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (not_lt.mp hk) (by push_cast; linarith)

/-- The states of large relative velocity are kept, the other ones are cut. -/
def kept (u g : Density) (z : Pair) : ℝ :=
  if ‖z.2‖ < 1 then binaryDensity g z * cap (binaryDensity u z/binaryDensity g z) else binaryDensity u z

/-- The part of a dense pair that the production has to pay for. -/
def dense (u g : Density) (z : Pair) : ℝ :=
  if ‖z.2‖ < 1 then max (binaryDensity u z - 8*binaryDensity g z) 0 else 0

variable {u g : Density}

theorem kept_meas (hu : Measurable u) (hg : Measurable g) : Measurable (kept u g) := by
  have h₁ := binary_measurable hu
  have h₂ := binary_measurable hg
  exact Measurable.ite (measurableSet_lt measurable_snd.norm measurable_const)
    (h₂.mul (cap_smooth.continuous.measurable.comp (h₁.div h₂))) h₁

theorem dense_meas (hu : Measurable u) (hg : Measurable g) : Measurable (dense u g) := by
  have h₁ := binary_measurable hu
  have h₂ := binary_measurable hg
  exact Measurable.ite (measurableSet_lt measurable_snd.norm measurable_const)
    ((h₁.sub (h₂.const_mul 8)).max measurable_const) measurable_const

theorem binary_pos (hg : ∀ v, 0 < g v) (z : Pair) : 0 < binaryDensity g z := mul_pos (hg _) (hg _)

theorem kept_bounds (hu : Admissible u) (hg : ∀ v, 0 < g v) (z : Pair) : 0 ≤ kept u g z ∧
    kept u g z ≤ binaryDensity u z ∧ (‖z.2‖ < 1 → kept u g z ≤ 32*binaryDensity g z) := by
  have h₁ := binary_nn hu z
  have h₂ := binary_pos hg z
  unfold kept
  split_ifs with h
  · obtain ⟨c₁,c₂,c₃⟩ := cap_bounds (div_nonneg h₁ h₂.le)
    refine ⟨mul_nonneg h₂.le c₁,?_,fun _ => ?_⟩
    · refine (mul_le_mul_of_nonneg_left c₂ h₂.le).trans (le_of_eq ?_)
      field_simp
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_right c₃ h₂.le
  · exact ⟨h₁,le_rfl,fun h' => absurd h' h⟩

theorem dense_bounds (hu : Admissible u) (hg : ∀ v, 0 < g v) (z : Pair) : 0 ≤ dense u g z ∧
    dense u g z ≤ binaryDensity u z := by
  have h₁ := binary_nn hu z
  have h₂ := binary_pos hg z
  unfold dense
  split_ifs
  · exact ⟨le_max_right _ _,max_le (by linarith) h₁⟩
  · exact ⟨le_rfl,h₁⟩

theorem dense_int (hu : Admissible u) (hgm : Measurable g) (hg : ∀ v, 0 < g v) : Integrable (dense u g) :=
  (binary_integrable hu.2.2.1).mono' (dense_meas hu.1 hgm).aestronglyMeasurable (ae_of_all _ fun z => by
    rw [Real.norm_of_nonneg (dense_bounds hu hg z).1]; exact (dense_bounds hu hg z).2)

/-- The majorant for the terms with the singular weight. -/
theorem kept_weight (hg0 : γ < 0) (hu : Admissible u) (hg : ∀ v, 0 < g v) (z : Pair) :
    ‖z.2‖^(γ+2) * kept u g z ≤ 32*(‖z.2‖^(γ+2) * binaryDensity g z) + ‖z.2‖^2*binaryDensity u z := by
  obtain ⟨k₁,k₂,k₃⟩ := kept_bounds hu hg z
  have h₁ := binary_nn hu z
  have h₂ := binary_pos hg z
  have hp : 0 ≤ ‖z.2‖^(γ+2) := Real.rpow_nonneg (norm_nonneg _) _
  by_cases hk : ‖z.2‖ < 1
  · have := mul_le_mul_of_nonneg_left (k₃ hk) hp
    have : 0 ≤ ‖z.2‖^2*binaryDensity u z := by positivity
    linarith
  · have h₃ : ‖z.2‖^(γ+2) ≤ ‖z.2‖^2 := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (not_lt.mp hk) (by push_cast; linarith)
    have := mul_le_mul h₃ k₂ k₁ (sq_nonneg _)
    have : 0 ≤ ‖z.2‖^(γ+2) * binaryDensity g z := by positivity
    linarith

theorem kept_int (hg0 : γ < 0) (hu : Admissible u) (hgm : Measurable g) (hg : ∀ v, 0 < g v)
    (hw : Integrable (fun z : Pair => ‖z.2‖^(γ+2) * binaryDensity g z)) :
    Integrable (fun z : Pair => ‖z.2‖^(γ+2) * kept u g z) := by
  have hpm : Measurable (fun z : Pair => ‖z.2‖^(γ+2)) := by fun_prop
  refine ((hw.const_mul 32).add (binary_moment hu).1).mono' (hpm.mul (kept_meas hu.1 hgm)).aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (kept_bounds hu hg z).1)]
  exact kept_weight hg0 hu hg z

end Unique

end Kinetic
end
