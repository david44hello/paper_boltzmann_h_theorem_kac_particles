module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.UniqueBoltz
public import Kinetic.Comparison

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic

namespace Unique

open Weak Graze Tail

variable {γ R η : ℝ} {b : ℝ → ℝ} {φ M : Density}

theorem exp_remainder {x Λ : ℝ} (h : |x| ≤ Λ) : |Real.exp x - 1 - x| ≤ Real.exp Λ * x^2 := by
  have h₀ := Real.add_one_le_exp x
  rw [abs_of_nonneg (by linarith)]
  rcases le_total 0 x with hx|hx
  · refine (exp_second hx).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ((le_abs_self _).trans h)) (sq_nonneg _)
  · have h₁ := exp_second (neg_nonneg.mpr hx)
    have h₂ : Real.exp x - 1 - x ≤ Real.exp (-x) - 1 - (-x) := by
      have := Real.self_le_sinh_iff.mpr (neg_nonneg.mpr hx)
      rw [Real.sinh_eq,neg_neg] at this
      linarith
    refine h₂.trans (h₁.trans ?_)
    rw [neg_sq,mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ((neg_le_abs _).trans h)) (sq_nonneg _)

/-- The jumps of two collisions that are symmetric to each other cancel to second order. -/
theorem axial_bow (h : Mild φ R) (z : Collision) :
    |axialJump φ z| ≤ 3*R*(bow (impact z)^2 * ‖z.1.2‖^2) := by
  have hR := h.nn
  have key (z : Collision) : |axialJump φ z| ≤ 3*R*(impact z^2*‖z.1.2‖^2) := by
    refine (h.axial z).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have := pow_le_pow_left₀ (norm_nonneg _) (Graze.step_norm z.1.2 z.2) 2
    rw [mul_pow] at this
    exact this
  have he : axialJump φ (reverseOut z) = axialJump φ z := by
    have h₁ : (z.1,dirMap (axialTurn z.1.2) (reverseOut z).2) = reverseOut (z.1,dirMap (axialTurn z.1.2) z.2) := by
      unfold reverseOut
      refine Prod.ext rfl (Subtype.ext ?_)
      change axialTurn z.1.2 (-z.2.val) = -(axialTurn z.1.2 z.2.val)
      exact map_neg _ _
    unfold axialJump
    change jump φ (reverseOut z) + jump φ (z.1,dirMap (axialTurn z.1.2) (reverseOut z).2) = _
    rw [h₁,jump_reverse,jump_reverse]
  have h₂ := key (reverseOut z)
  rw [he,impact_reverse] at h₂
  unfold bow
  rcases min_choice (impact z) (Real.pi - impact z) with hm|hm <;> rw [hm]
  · exact key z
  · exact h₂

theorem gain_measurable (hj : Measurable (jump φ)) (hb : Measurable b) (γ η : ℝ) : Measurable (gainB γ b η φ) := by
  have := sphere_prob
  have h₁ : Measurable (fun z : Collision => trim η b (angle z.1.2 z.2) * (Real.exp (jump φ z) - 1)) :=
    ((trim_meas hb η).comp impact_meas).mul (hj.exp.sub_const 1)
  have h₂ : Measurable (fun z : Pair => ∫ σ, trim η b (angle z.2 σ) * (Real.exp (jump φ (z,σ)) - 1) ∂sphereLaw) :=
    h₁.stronglyMeasurable.integral_prod_right'.measurable
  exact (by fun_prop : Measurable fun z : Pair => ‖z.2‖^γ).mul h₂

theorem jump_measurable (h : Measurable φ) : Measurable (jump φ) := by
  unfold jump pairTest
  exact ((h.comp (by fun_prop)).add (h.comp (by fun_prop))).sub
    ((h.comp (by fun_prop)).add (h.comp (by fun_prop)))

/-- The gain has only a mild singularity, uniformly in the cut of the angles. -/
theorem gain_bound (hb : Good b) (γ R : ℝ) : ∃ Q, 0 ≤ Q ∧ ∀ φ, Mild φ R → (∀ v, |φ v| ≤ R) → ∀ η > 0,
    ∀ z : Pair, 0 < ‖z.2‖ → |gainB γ b η φ z| ≤ Q * ‖z.2‖^(γ+2) := by
  let C₁ := 3*R + 2*Real.exp (4*R)*R^2
  refine ⟨|C₁| * rateMass (fun θ => b θ * bow θ^2),mul_nonneg (abs_nonneg _) ENNReal.toReal_nonneg,
    fun φ h hφ η hη z hz => ?_⟩
  have := sphere_prob
  have hR := h.nn
  have hC₁ : 0 ≤ C₁ := by positivity
  have hk : z.2 ≠ 0 := norm_pos_iff.mp hz
  have ht := trim_rate hb hη
  let E (σ : Direction) := Real.exp (jump φ (z,σ)) - 1
  let τ := dirMap (axialTurn z.2)
  have hEm : Measurable E := (h.jump_meas.comp measurable_prodMk_left).exp.sub_const 1
  have hτm : Measurable τ := (dirMap_continuous _).measurable
  have hEb (σ) : |E σ| ≤ Real.exp (4*R) * (4*R) := (exp_first (jump_four hφ (z,σ))).trans
    (mul_le_mul_of_nonneg_left (jump_four hφ (z,σ)) (Real.exp_pos _).le)
  have i₁ := ht.fint hk hEm hEb
  have i₂ := ht.fint hk (hEm.comp hτm) (fun σ => hEb (τ σ))
  have hax : axialTurn z.2 z.2 = z.2 :=
    Submodule.reflection_mem_subspace_eq_self (Submodule.subset_span (mem_singleton z.2))
  have e₁ := turn_rate ht.meas (axialTurn z.2) hax hEm
  have r₁ := bow_rate hb.meas hb.nn hb.fin
  have i₃ := r₁.wint hk
  have hpt (σ : Direction) : ‖trim η b (angle z.2 σ) * E σ + trim η b (angle z.2 σ) * (E ∘ τ) σ‖ ≤
      (b (angle z.2 σ) * bow (angle z.2 σ)^2) * (C₁*‖z.2‖^2) := by
    have hb0 := bow_nn (z,σ)
    have h₁ := axial_bow h (z,σ)
    have h₂ := exp_remainder (jump_four hφ (z,σ))
    have h₃ := exp_remainder (jump_four hφ (z,τ σ))
    have h₄ := pow_le_pow_left₀ (abs_nonneg _) (mild_bow h (z,σ)).1 2
    have h₅ := pow_le_pow_left₀ (abs_nonneg _) (mild_bow h (z,τ σ)).1 2
    rw [sq_abs] at h₄ h₅
    have hi : impact (z,τ σ) = impact (z,σ) := axialTurn_angle z.2 σ
    rw [hi] at h₅
    have hsum : |E σ + E (τ σ)| ≤ C₁*(bow (angle z.2 σ)^2*‖z.2‖^2) := by
      have e : E σ + E (τ σ) = axialJump φ (z,σ) + (Real.exp (jump φ (z,σ)) - 1 - jump φ (z,σ)) +
          (Real.exp (jump φ (z,τ σ)) - 1 - jump φ (z,τ σ)) := by
        simp only [E]
        change _ = (jump φ (z,σ) + jump φ (z,τ σ)) + _ + _
        ring
      rw [e]
      refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add h₁ h₂)) h₃).trans ?_)
      have p₁ := mul_le_mul_of_nonneg_left h₄ (Real.exp_pos (4*R)).le
      have p₂ := mul_le_mul_of_nonneg_left h₅ (Real.exp_pos (4*R)).le
      change 3*R*(bow (angle z.2 σ)^2*‖z.2‖^2) + _ + _ ≤ _
      change Real.exp (4*R)*jump φ (z,σ)^2 ≤ Real.exp (4*R)*(R*(bow (angle z.2 σ)*‖z.2‖))^2 at p₁
      change Real.exp (4*R)*jump φ (z,τ σ)^2 ≤ Real.exp (4*R)*(R*(bow (angle z.2 σ)*‖z.2‖))^2 at p₂
      simp only [C₁]
      linarith
    rw [← mul_add,norm_mul,Real.norm_of_nonneg (ht.nn _),Real.norm_eq_abs]
    refine (mul_le_mul (trim_le hb.nn η _) hsum (abs_nonneg _) (hb.nn _)).trans (le_of_eq (by ring))
  have h₁ := norm_integral_le_of_norm_le (i₃.mul_const (C₁*‖z.2‖^2)) (ae_of_all _ hpt)
  rw [integral_add i₁ i₂,integral_mul_const,rate_total r₁ hk] at h₁
  simp only [Function.comp_apply] at h₁
  rw [e₁,Real.norm_eq_abs] at h₁
  have h₂ : |∫ σ, trim η b (angle z.2 σ) * E σ ∂sphereLaw| ≤
      rateMass (fun θ => b θ * bow θ^2) * (C₁*‖z.2‖^2) := by
    have e : (∫ σ, trim η b (angle z.2 σ) * E σ ∂sphereLaw) + (∫ σ, trim η b (angle z.2 σ) * E σ ∂sphereLaw) =
        2 * ∫ σ, trim η b (angle z.2 σ) * E σ ∂sphereLaw := by ring
    rw [e,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at h₁
    linarith [abs_nonneg (∫ σ, trim η b (angle z.2 σ) * E σ ∂sphereLaw)]
  unfold gainB
  rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),power_two hz,abs_of_nonneg hC₁]
  refine (mul_le_mul_of_nonneg_left h₂ (Real.rpow_nonneg (norm_nonneg _) _)).trans (le_of_eq (by ring))

/-- The gain does not see the names of the particles. -/
theorem gain_even (hj : Measurable (jump φ)) (hb : Measurable b) (z : Pair) :
    gainB γ b η φ (z.1,-z.2) = gainB γ b η φ z := by
  unfold gainB
  rw [norm_neg]
  congr 1
  let N : Vel ≃ₗᵢ[ℝ] Vel := LinearIsometryEquiv.neg ℝ
  have hp := direction_preserving N
  let F (σ : Direction) := trim η b (angle (-z.2) σ) * (Real.exp (jump φ ((z.1,-z.2),σ)) - 1)
  have hFm : Measurable F := ((trim_meas hb η).comp (Graze.angle_meas _)).mul
    ((hj.comp measurable_prodMk_left).exp.sub_const 1)
  have := integral_map (μ := sphereLaw) hp.measurable.aemeasurable (f := F) hFm.aestronglyMeasurable
  rw [hp.map_eq] at this
  change (∫ σ, F σ ∂sphereLaw) = _
  rw [this]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  have h₁ : angle (-z.2) (dirMap N σ) = angle z.2 σ := by
    change Real.arccos (inner ℝ (-z.2) (-σ.val)/‖-z.2‖) = _
    rw [inner_neg_neg,norm_neg]
    rfl
  have h₂ : jump φ ((z.1,-z.2),dirMap N σ) = jump φ (z,σ) := by
    change pairTest φ z.1 (‖-z.2‖ • (-σ.val)) - pairTest φ z.1 (-z.2) = _
    simp [jump,pairTest,sub_eq_add_neg,add_comm]
  simp only [F,h₁,h₂]

/-- The comparison state has no gain in the mean. -/
theorem gain_mean (hb : Good b) (hM : ExactMaxwellian M) (h : Mild φ R) (hφ : ∀ v, |φ v| ≤ R) (hη : 0 < η)
    (hl : -4 ≤ γ) (hg : γ < 0) : (∫ z, binaryDensity (tilt M φ) z * gainB γ b η φ z) = 0 := by
  obtain ⟨A,a,hA,ha,hMm,hMp,hMl⟩ := exact_below hM
  have hB : Below (A*Real.exp R) a (tilt M φ) :=
    tilt_below hA hMm hMp hMl h.smooth.continuous.measurable (ae_of_all _ hφ)
  have hw := pair_weight (γ := γ) (mul_pos hA (Real.exp_pos R)) ha hl hg hB
  have hHm : Measurable (fun z : Pair => ‖z.2‖^(γ+2) * binaryDensity (tilt M φ) z) :=
    (by fun_prop : Measurable fun z : Pair => ‖z.2‖^(γ+2)).mul (binary_measurable hB.meas)
  have ht := trim_rate hb hη
  obtain ⟨i₁,e₁⟩ := rate_int ht (share_meas h) (share_bound h hφ) hHm hw
  obtain ⟨i₂,e₂⟩ := rate_swap ht (share_meas h) (share_bound h hφ) hHm hw
  have hpt (z : Collision) : trim η b (impact z) * share φ (reverseCollision z) *
      (‖(reverseCollision z).1.2‖^(γ+2) * binaryDensity (tilt M φ) (reverseCollision z).1) =
      -(trim η b (impact z) * share φ z * (‖z.1.2‖^(γ+2) * binaryDensity (tilt M φ) z.1)) := by
    have hn : ‖(reverseCollision z).1.2‖ = ‖z.1.2‖ := norm_direction_scaled _ _
    rw [tilt_post hM,hn]
    unfold share
    rw [hn,reverse_jump]
    have he : Real.exp (-jump φ z) * Real.exp (jump φ z) = 1 := by rw [← Real.exp_add]; simp
    linear_combination (trim η b (impact z) * (‖z.1.2‖^(γ+2) * binaryDensity (tilt M φ) z.1) / ‖z.1.2‖^2) * he
  rw [integral_congr_ae (ae_of_all _ hpt),integral_neg] at e₂
  have h0 : (∫ z, trim η b (impact z) * share φ z * (‖z.1.2‖^(γ+2) * binaryDensity (tilt M φ) z.1) ∂collisionLaw) = 0 := by
    linarith
  rw [h0] at e₁
  rw [e₁]
  refine integral_congr_ae (pair_norm_pos.mono fun p hp => ?_)
  simp only
  have : (∫ σ, trim η b (angle p.2 σ) * share φ (p,σ) ∂sphereLaw) =
      (∫ σ, trim η b (angle p.2 σ) * (Real.exp (jump φ (p,σ)) - 1) ∂sphereLaw)/‖p.2‖^2 := by
    rw [← integral_div]
    refine integral_congr_ae (ae_of_all _ fun σ => ?_)
    simp only [share]
    ring
  rw [this,power_two hp]
  unfold gainB
  field_simp

theorem jump_ae {ψ : ℕ → Density} {ρ : Density} (h : ∀ᵐ v, Tendsto (fun n => ψ n v) atTop (𝓝 (ρ v))) :
    ∀ᵐ z ∂collisionLaw, Tendsto (fun n => jump (ψ n) z) atTop (𝓝 (jump ρ z)) := by
  have := sphere_prob
  have h₁ : ∀ᵐ z ∂collisionLaw, Tendsto (fun n => pairTest (ψ n) z.1.1 z.1.2) atTop (𝓝 (pairTest ρ z.1.1 z.1.2)) :=
    Measure.quasiMeasurePreserving_fst.ae ((pair_ae h).mono fun z hz => hz.1.add hz.2)
  have h₂ := reverse_preserving.quasiMeasurePreserving.ae h₁
  filter_upwards [h₁,h₂] with z a b
  exact b.sub a

theorem gain_limit (hb : Good b) (hη : 0 < η) {ψ : ℕ → Density} {ρ : Density} (hψ : ∀ n, Measurable (ψ n))
    (hψb : ∀ n v, |ψ n v| ≤ R) (h : ∀ᵐ v, Tendsto (fun n => ψ n v) atTop (𝓝 (ρ v))) :
    ∀ᵐ z, Tendsto (fun n => gainB γ b η (ψ n) z) atTop (𝓝 (gainB γ b η ρ z)) := by
  have := sphere_prob
  have ht := trim_rate hb hη
  filter_upwards [Measure.ae_ae_of_ae_prod (jump_ae h),pair_norm_pos] with z hz hk
  refine Tendsto.const_mul _ (tendsto_integral_of_dominated_convergence
    (fun σ => trim η b (angle z.2 σ) * (Real.exp (4*R) * (4*R))) (fun n => ?_)
    ((ht.wint (norm_pos_iff.mp hk)).mul_const _) (fun n => ae_of_all _ fun σ => ?_) (hz.mono fun σ hσ => ?_))
  · exact ((ht.meas.comp (Graze.angle_meas _)).mul
      (((jump_measurable (hψ n)).comp measurable_prodMk_left).exp.sub_const 1)).aestronglyMeasurable
  · rw [norm_mul,Real.norm_of_nonneg (ht.nn _),Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((exp_first (jump_four (hψb n) (z,σ))).trans
      (mul_le_mul_of_nonneg_left (jump_four (hψb n) (z,σ)) (Real.exp_pos _).le)) (ht.nn _)
  · exact ((((Real.continuous_exp.tendsto _).comp hσ).sub_const 1)).const_mul _

/-- The two cuts of the angles lead to the same value. -/
theorem gain_value (h0 : ∀ θ ∈ Ioo 0 Real.pi, 0 ≤ b θ) {ρ : Density} {p : Vel → Covector} {A : Vel → Hessian}
    {v w : Vel} (hvw : v - w ≠ 0) {q : ℝ} (h : CollisionValue γ (.boltzmann b) ρ p A v w q) :
    Tendsto (fun j : ℕ => gainB γ (fun θ => max 0 (b θ)) (1/((j:ℝ)+1)) ρ ((1/2:ℝ) • (v+w),v-w)) atTop (𝓝 q) := by
  obtain ⟨h₁,h₂⟩ := h
  let k := v-w
  let E (σ : Direction) := Real.exp (jump ρ (((1/2:ℝ) • (v+w),k),σ)) - 1
  let F (n : ℕ) (σ : Direction) := if 1/((n:ℝ)+1) < angle k σ then b (angle k σ) * E σ else 0
  let G (n : ℕ) (σ : Direction) := trim (1/((n:ℝ)+1)) (fun θ => max 0 (b θ)) (angle k σ) * E σ
  have hreg := angle_regular (k := k) hvw
  have hF (n) : Integrable (F n) sphereLaw := h₁ n
  -- the two cuts differ only near the angle π
  have hdiff (n : ℕ) : ∀ᵐ σ ∂sphereLaw, F n σ - G n σ = if Real.pi - angle k σ ≤ 1/((n:ℝ)+1) then F n σ else 0 := by
    filter_upwards [hreg] with σ hσ
    have hm : max 0 (b (angle k σ)) = b (angle k σ) := max_eq_right (h0 _ hσ.1)
    by_cases a : 1/((n:ℝ)+1) < angle k σ
    · have eF : F n σ = b (angle k σ) * E σ := if_pos a
      by_cases c : Real.pi - angle k σ ≤ 1/((n:ℝ)+1)
      · have eG : G n σ = 0 := by
          have t : trim (1/((n:ℝ)+1)) (fun θ => max 0 (b θ)) (angle k σ) = 0 :=
            if_neg (fun hh : 1/((n:ℝ)+1) < min (angle k σ) (Real.pi - angle k σ) =>
              absurd (lt_min_iff.mp hh).2 (not_lt.mpr c))
          simp only [G]
          rw [t,zero_mul]
        rw [eG,if_pos c,sub_zero]
      · have eG : G n σ = b (angle k σ) * E σ := by
          have t : trim (1/((n:ℝ)+1)) (fun θ => max 0 (b θ)) (angle k σ) = max 0 (b (angle k σ)) :=
            if_pos (show 1/((n:ℝ)+1) < min (angle k σ) (Real.pi - angle k σ) from lt_min_iff.mpr ⟨a,not_le.mp c⟩)
          simp only [G]
          rw [t,hm]
        rw [eG,eF,if_neg c,sub_self]
    · have eF : F n σ = 0 := if_neg a
      have eG : G n σ = 0 := by
        have t : trim (1/((n:ℝ)+1)) (fun θ => max 0 (b θ)) (angle k σ) = 0 :=
          if_neg (fun hh : 1/((n:ℝ)+1) < min (angle k σ) (Real.pi - angle k σ) => absurd (lt_min_iff.mp hh).1 a)
        simp only [G]
        rw [t,zero_mul]
      rw [eF,eG]
      simp
  have hint (n : ℕ) : Integrable (fun σ => if Real.pi - angle k σ ≤ 1/((n:ℝ)+1) then F n σ else 0) sphereLaw := by
    have hs : MeasurableSet {σ : Direction | Real.pi - angle k σ ≤ 1/((n:ℝ)+1)} :=
      measurableSet_le (measurable_const.sub (Graze.angle_meas k)) measurable_const
    exact ((hF n).indicator hs).congr (ae_of_all _ fun σ => by simp [indicator])
  have hG (n) : Integrable (G n) sphereLaw := by
    refine ((hF n).sub (hint n)).congr ((hdiff n).mono fun σ hσ => ?_)
    simp only [Pi.sub_apply]
    linarith
  have hsmall : Tendsto (fun n : ℕ => ∫ σ, (if Real.pi - angle k σ ≤ 1/((n:ℝ)+1) then F n σ else 0) ∂sphereLaw)
      atTop (𝓝 0) := by
    have := tendsto_integral_filter_of_dominated_convergence (μ := sphereLaw) (l := atTop)
      (F := fun (n : ℕ) σ => if Real.pi - angle k σ ≤ 1/((n:ℝ)+1) then F n σ else 0) (f := fun _ => 0)
      (fun σ => |F 0 σ|) (Eventually.of_forall fun n => (hint n).aestronglyMeasurable) (by
        filter_upwards [eventually_ge_atTop 1] with n hn
        refine ae_of_all _ fun σ => ?_
        have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
        have e₁ : 1/((n:ℝ)+1) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
        split_ifs with c
        · have c₂ : 1 < angle k σ := by linarith [Real.pi_gt_three]
          have c₃ : 1/((n:ℝ)+1) < angle k σ := by linarith
          have e₂ : F n σ = F 0 σ := by
            simp only [F]
            rw [if_pos c₃,if_pos (by simpa using c₂)]
          rw [e₂,Real.norm_eq_abs]
        · rw [norm_zero]
          exact abs_nonneg _) (hF 0).abs (by
        filter_upwards [hreg] with σ hσ
        refine tendsto_const_nhds.congr' ?_
        have hpos : 0 < Real.pi - angle k σ := sub_pos.mpr hσ.1.2
        filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hpos)] with n hn
        rw [if_neg (not_le.mpr hn)])
    simpa using this
  have hlim := h₂.sub (hsmall.const_mul (‖k‖^γ))
  rw [mul_zero,sub_zero] at hlim
  refine hlim.congr fun n => ?_
  have e₁ : (∫ σ, (if Real.pi - angle k σ ≤ 1/((n:ℝ)+1) then F n σ else 0) ∂sphereLaw) =
      (∫ σ, F n σ ∂sphereLaw) - ∫ σ, G n σ ∂sphereLaw := by
    rw [← integral_sub (hF n) (hG n)]
    exact integral_congr_ae ((hdiff n).mono fun σ hσ => hσ.symm)
  rw [e₁]
  change ‖k‖^γ * (∫ σ, F n σ ∂sphereLaw) - _ = ‖k‖^γ * ∫ σ, G n σ ∂sphereLaw
  ring

end Unique

end Kinetic
end
