module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacShortSecond

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ComplexConjugate
namespace Kinetic.Short
open Kinetic.Graze

theorem angle_at (k : Vel) : Measurable (fun σ : Direction => angle k σ) := by
  have h : Continuous (fun σ : Direction => inner ℝ k σ.val) := continuous_const.inner continuous_subtype_val
  unfold angle
  exact Real.measurable_arccos.comp (h.measurable.div_const _)

/-- Almost every direction makes an angle strictly between 0 and π. -/
theorem angle_open {k : Vel} (hk : k ≠ 0) : ∀ᵐ σ ∂sphereLaw, angle k σ ∈ Ioo 0 Real.pi := by
  classical
  let g (θ : ℝ) : ℝ := (Ioo 0 Real.pi)ᶜ.indicator (fun _ => 1) θ
  have hg : Measurable g := measurable_const.indicator measurableSet_Ioo.compl
  have h := sphere_angle hg (fun θ => indicator_nonneg (fun _ _ => zero_le_one) θ) hk
  have h0 : (∫⁻ θ in Ioo (0:ℝ) Real.pi, ENNReal.ofReal (g θ * Real.sin θ / 2)) = 0 := by
    rw [setLIntegral_congr_fun (g := fun _ => 0) measurableSet_Ioo (fun θ hθ => by
      have : g θ = 0 := indicator_of_notMem (by simpa using hθ) _
      simp [this])]
    simp
  rw [h0,lintegral_eq_zero_iff ((show Measurable fun σ : Direction => g (angle k σ) from hg.comp (angle_at k)).ennreal_ofReal)] at h
  filter_upwards [h] with σ hσ
  by_contra hn
  have : g (angle k σ) = 1 := indicator_of_mem hn _
  simp [this] at hσ

/-- The cap around the angle zero can be left out in the limit. -/
theorem cut_limit {k : Vel} (hk : k ≠ 0) {F : Direction → ℝ} (hF : Integrable F sphereLaw) :
    (∀ n : ℕ, Integrable (fun σ : Direction => if 1/((n:ℝ)+1) < angle k σ then F σ else 0) sphereLaw) ∧
    Tendsto (fun n : ℕ => ∫ σ : Direction, (if 1/((n:ℝ)+1) < angle k σ then F σ else 0) ∂sphereLaw) atTop (𝓝 (∫ σ, F σ ∂sphereLaw)) := by
  classical
  have hcut (n : ℕ) : MeasurableSet {σ : Direction | 1/((n:ℝ)+1) < angle k σ} := measurableSet_lt measurable_const (angle_at k)
  have hi (n : ℕ) : Integrable (fun σ : Direction => if 1/((n:ℝ)+1) < angle k σ then F σ else 0) sphereLaw := by
    refine (hF.indicator (hcut n)).congr (ae_of_all _ fun σ => ?_)
    rw [indicator_apply]; rfl
  refine ⟨hi,tendsto_integral_of_dominated_convergence (fun σ => ‖F σ‖) (fun n => (hi n).aestronglyMeasurable) hF.norm
    (fun n => ae_of_all _ fun σ => ?_) ?_⟩
  · split_ifs
    · exact le_rfl
    · rw [norm_zero]; exact norm_nonneg _
  · filter_upwards [angle_open hk] with σ hσ
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hσ.1)] with n hn
    rw [if_pos hn]

variable {G : Gas} {K W κ κ₁ : ℝ} {ρ : Density} {f : ComplexVel → ℂ}

theorem real_gap (hf : ∀ x : Vel, f (up x) = (ρ x : ℂ)) (v : Vel) (q : Vel × Direction) :
    gap f (up v) q = ((jump ρ (((1/2:ℝ) • (v + (v - q.1)),q.1),q.2) : ℝ) : ℂ) := by
  unfold gap jump pairTest
  simp only
  rw [← up_add,← up_add,← up_add,hf,hf,hf,hf]
  push_cast
  have e₁ : v + one q = (1/2:ℝ) • (v + (v - q.1)) + (1/2:ℝ) • (‖q.1‖ • q.2.val) := by unfold one; module
  have e₂ : v + two q = (1/2:ℝ) • (v + (v - q.1)) - (1/2:ℝ) • (‖q.1‖ • q.2.val) := by unfold two; module
  have e₃ : v = (1/2:ℝ) • (v + (v - q.1)) + (1/2:ℝ) • q.1 := by module
  have e₄ : v + -q.1 = (1/2:ℝ) • (v + (v - q.1)) - (1/2:ℝ) • q.1 := by module
  rw [e₁,e₂,e₄,← e₃]
  ring

/-- Bounded increments give the bound of the load. -/
theorem round_gap (hR : Round K ρ) (hf : ∀ x : Vel, f (up x) = (ρ x : ℂ)) (h0 : 0 ≤ κ) (h1 : κ ≤ κ₁) (h2 : κ₁ ≤ 1) (v : Vel) (q : Vel × Direction) :
    ‖gap f (up v) q‖ ≤ K*(1*tilt κ₁ κ q) := by
  have hK := hR.nn
  let x := if ‖q.1‖ ≤ 1 then κ₁ else κ
  have hx : 0 ≤ x ∧ x ≤ 1 := by simp only [x]; split_ifs; exacts [⟨h0.trans h1,h2⟩,⟨h0,h1.trans h2⟩]
  have ha : 0 ≤ angle q.1 q.2 * ‖q.1‖ := mul_nonneg (Real.arccos_nonneg _) (norm_nonneg _)
  set a := angle q.1 q.2 * ‖q.1‖
  have step (w y : Vel) (hy : ‖y‖ ≤ a) : ‖f (up (w+y)) - f (up w)‖ ≤ 2*K*a^x := by
    rw [hf,hf,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    rcases le_total a 1 with h | h
    · have h₁ : a ≤ a^x := by
        rcases ha.eq_or_lt with h' | h'
        · rw [← h']; exact Real.rpow_nonneg le_rfl _
        · conv_lhs => rw [← Real.rpow_one a]
          exact Real.rpow_le_rpow_of_exponent_ge h' h hx.2
      have h₂ := (hR.lip w y).trans (mul_le_mul_of_nonneg_left (hy.trans h₁) hK)
      have : 0 ≤ K*a^x := by positivity
      linarith
    · have h₁ := Real.one_le_rpow h hx.1
      have h₂ : |ρ (w+y) - ρ w| ≤ 2*K := (abs_sub _ _).trans (by linarith [hR.bdd w,hR.bdd (w+y)])
      nlinarith
  obtain ⟨s₁,s₂⟩ := one_size q
  have a₁ := step v (one q) s₁
  have a₂ := step (v + -q.1) (two q - -q.1) s₂
  rw [show v + -q.1 + (two q - -q.1) = v + two q by abel] at a₂
  have e : gap f (up v) q = (f (up (v + one q)) - f (up v)) + (f (up (v + two q)) - f (up (v + -q.1))) := by
    unfold gap; rw [up_add,up_add,up_add]; ring
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add a₁ a₂).trans (le_of_eq ?_))
  unfold tilt
  change _ = K*(1*(4*a^x))
  ring

/-- The mean over the directions in the equation of the smooth solution. -/
def turnMean (G : Gas) (ρ : Density) (v w : Vel) : ℝ :=
  ‖v-w‖ ^ G.γ * ∫ σ, G.b (angle (v-w) σ) * (Real.exp (jump ρ (((1/2:ℝ) • (v+w),v-w),σ)) - 1) ∂sphereLaw

theorem value (hp : ∀ θ ∈ Ioo 0 Real.pi, 0 ≤ G.b θ) (hl : Load G W (tilt κ₁ κ)) (h0 : 0 ≤ κ) (h1 : κ ≤ κ₁) (h2 : κ₁ ≤ 1)
    (hR : Round K ρ) (hm : Measurable f) (hf : ∀ x : Vel, f (up x) = (ρ x : ℂ)) (p : Vel → Covector) (A : Vel → Hessian) (v : Vel) :
    (∀ᵐ w, CollisionValue G.γ (.boltzmann G.b) ρ p A v w (turnMean G ρ v w)) ∧
    Integrable (fun w => turnMean G ρ v w * (G.M w * Real.exp (ρ w))) ∧
    (∫ w, turnMean G ρ v w * (G.M w * Real.exp (ρ w))) = (G.N f (up v)).re := by
  have := Kinetic.Weak.sphere_prob
  have hK := hR.nn
  have hnear : Near K f (up v) := fun y => by rw [← up_add,hf,Complex.norm_real]; exact hR.bdd _
  have hint := (N_int hl hm (E := 1) (z := up v) (by rw [im_up]; simp) hnear zero_le_one (ae_of_all _ (round_gap hR hf h0 h1 h2 v))).1
  let J (q : Vel × Direction) : ℝ := Real.exp (jump ρ (((1/2:ℝ) • (v + (v - q.1)),q.1),q.2)) - 1
  let g (k : Vel) : ℝ := G.M (v-k) * Real.exp (ρ (v-k))
  have hg (k) : 0 < g k := mul_pos (G.M_pos _) (Real.exp_pos _)
  let R (q : Vel × Direction) : ℝ := G.rate q * g q.1 * J q
  have hpt (q : Vel × Direction) : (G.rate q : ℂ) * G.bulk (up v + up (-q.1)) * net f (up v) q = ((R q : ℝ) : ℂ) := by
    unfold net
    rw [real_gap hf,← up_add,G.bulk_up,hf]
    simp only [R,g,J,sub_eq_add_neg v]
    push_cast
    ring
  simp_rw [hpt] at hint
  have hRi : Integrable R ((volume : Measure Vel).prod sphereLaw) := by simpa using hint.re
  have hN : (G.N f (up v)).re = ∫ q, R q ∂((volume : Measure Vel).prod sphereLaw) := by
    unfold Gas.N
    simp_rw [hpt]
    have h : (∫ q, ((R q : ℝ) : ℂ) ∂((volume : Measure Vel).prod sphereLaw)) = ((∫ q, R q ∂((volume : Measure Vel).prod sphereLaw) : ℝ) : ℂ) :=
      integral_ofReal
    rw [h,Complex.ofReal_re]
  have hk0 : ∀ᵐ k : Vel, k ≠ 0 := by simp [ae_iff]
  -- the slice at one relative velocity
  have hsl : ∀ᵐ k : Vel, Integrable (fun σ => G.b (angle k σ) * J (k,σ)) sphereLaw ∧
      (∫ σ, R (k,σ) ∂sphereLaw) = (‖k‖^G.γ * ∫ σ, G.b (angle k σ) * J (k,σ) ∂sphereLaw) * g k := by
    filter_upwards [hRi.prod_right_ae,hk0] with k hk hk'
    have hpos : 0 < ‖k‖^G.γ * g k := mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hk') _) (hg k)
    have hae : (fun σ => R (k,σ)) =ᵐ[sphereLaw] fun σ => (‖k‖^G.γ * g k) * (G.b (angle k σ) * J (k,σ)) := by
      filter_upwards [angle_open hk'] with σ hσ
      simp only [R,Gas.rate,power]
      rw [max_eq_right (hp _ hσ)]
      ring
    have h₁ := hk.congr hae
    refine ⟨?_,?_⟩
    · have h₂ := h₁.const_mul (‖k‖^G.γ * g k)⁻¹
      refine h₂.congr (ae_of_all _ fun σ => ?_)
      simp only
      rw [inv_mul_cancel_left₀ hpos.ne']
    · rw [integral_congr_ae hae,integral_const_mul]
      ring
  have hmean (k : Vel) : turnMean G ρ v (v-k) = ‖k‖^G.γ * ∫ σ, G.b (angle k σ) * J (k,σ) ∂sphereLaw := by
    unfold turnMean
    rw [sub_sub_cancel]
  have hflip {P : Vel → Prop} (h : ∀ᵐ k, P (v-k)) : ∀ᵐ w, P w := by
    have hq := (Measure.measurePreserving_sub_left (volume : Measure Vel) v).quasiMeasurePreserving.ae h
    filter_upwards [hq] with w hw
    simpa using hw
  have hiter : Integrable (fun k => turnMean G ρ v (v-k) * g k) := by
    refine hRi.integral_prod_left.congr ?_
    filter_upwards [hsl] with k hk
    rw [hk.2,hmean]
  refine ⟨hflip ?_,?_,?_⟩
  · filter_upwards [hsl,hk0] with k hk hk'
    have hb := cut_limit hk' hk.1
    refine ⟨fun n => ?_,?_⟩
    · simp only [sub_sub_cancel]
      exact hb.1 n
    · rw [hmean]
      unfold truncatedQ
      simp only [sub_sub_cancel]
      exact hb.2.const_mul _
  · have h₁ := hiter.comp_sub_left v
    simpa [g] using h₁
  · rw [hN,integral_prod _ hRi,← integral_sub_left_eq_self (fun w => turnMean G ρ v w * (G.M w * Real.exp (ρ w))) volume v]
    refine integral_congr_ae ?_
    filter_upwards [hsl] with k hk
    rw [hk.2,hmean]

end Kinetic.Short
end
