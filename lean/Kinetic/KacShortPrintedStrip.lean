module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacShortSecond

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ComplexConjugate
namespace Kinetic.Short.Wide

variable {ρ K κ₁ κ R : ℝ} {f : ComplexVel → ℂ}

/-- The price for the shrinking of a strip of any width. -/
def cost (R κ₁ s : ℝ) : ℝ := 2 * max 1 R * s^(-κ₁)

theorem cost_anti (h : 0 ≤ κ₁) {s s' : ℝ} (hs : 0 < s) (hss : s ≤ s') : cost R κ₁ s' ≤ cost R κ₁ s :=
  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hs hss (by linarith)) (by positivity)

theorem cost_nn (R κ₁ : ℝ) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ cost R κ₁ s := mul_nonneg (by positivity) (Real.rpow_nonneg hs _)

/-- Room around a point of the strip. -/
theorem line_room {z : ComplexVel} (hz : z ∈ tube ρ) (e : Vel) : ∃ δ > 0, δ ≤ 1 ∧ δ*‖e‖ ≤ 1 ∧
    ∀ s ∈ Metric.ball (0:ℂ) δ, z + s • up e ∈ tube ρ ∧ (ρ-‖im z‖)/2 ≤ ρ-‖im (z + s • up e)‖ := by
  have hσ : 0 < ρ-‖im z‖ := sub_pos.mpr hz
  have hn := norm_nonneg e
  let a := min 1 (ρ-‖im z‖)
  have ha : 0 < a := lt_min one_pos hσ
  have ha1 : a ≤ 1 := min_le_left _ _
  have ha2 : a ≤ ρ-‖im z‖ := min_le_right _ _
  refine ⟨a/(2*(‖e‖+1)),by positivity,?_,?_,fun s hs => ?_⟩
  · rw [div_le_one (by positivity)]; linarith
  · rw [div_mul_eq_mul_div,div_le_one (by positivity)]; nlinarith
  · rw [mem_ball_zero_iff,lt_div_iff₀ (by positivity)] at hs
    have h₁ : ‖im (z + s • up e)‖ ≤ ‖im z‖ + ‖s‖*‖e‖ := by
      rw [im_slice]
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm s) hn
    have h₂ : ‖s‖*‖e‖ ≤ (ρ-‖im z‖)/2 := by nlinarith [norm_nonneg s]
    exact ⟨by change ‖im (z + s • up e)‖ < ρ; linarith,by linarith⟩

theorem gap_bound (hf : Sliced ρ f) (hb : ∀ z ∈ tube ρ, ‖f z‖ ≤ K) (hz : z ∈ tube ρ) {κ₁ κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ ≤ κ₁) (h2 : κ₁ ≤ 1)
    {R : ℝ} (hρ : ρ ≤ R) (q : Vel × Direction) : ‖gap f z q‖ ≤ K*(cost R κ₁ (ρ-‖im z‖) * tilt κ₁ κ q) := by
  have hs : 0 < ρ-‖im z‖ := sub_pos.mpr hz
  have hm1 : 1 ≤ max 1 R := le_max_left _ _
  have hs1 : ρ-‖im z‖ ≤ max 1 R := by linarith [norm_nonneg (im z),le_max_right 1 R]
  have hK : 0 ≤ K := (norm_nonneg _).trans (hb z hz)
  let x := if ‖q.1‖ ≤ 1 then κ₁ else κ
  have hx : 0 ≤ x ∧ x ≤ κ₁ := by simp only [x]; split_ifs; exacts [⟨h0.trans h1,le_rfl⟩,⟨h0,h1⟩]
  obtain ⟨s₁,s₂⟩ := one_size q
  have a₁ := hf.holder hb hz (one q) s₁ hx.1 (hx.2.trans h2)
  have a₂ := hf.holder hb (tube_shift hz (-q.1)) (two q - -q.1) s₂ hx.1 (hx.2.trans h2)
  have e : z + up (-q.1) + up (two q - -q.1) = z + up (two q) := by rw [add_assoc,← up_add]; congr 2; abel
  rw [e,im_shift] at a₂
  have hang : 0 ≤ angle q.1 q.2 * ‖q.1‖ := mul_nonneg (Real.arccos_nonneg _) (norm_nonneg _)
  have hpow : (angle q.1 q.2 * ‖q.1‖/(ρ-‖im z‖))^x ≤ (angle q.1 q.2 * ‖q.1‖)^x * (max 1 R * (ρ-‖im z‖)^(-κ₁)) := by
    rw [Real.div_rpow hang hs.le,div_eq_mul_inv,← Real.rpow_neg hs.le]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hang _)
    have e : (ρ-‖im z‖)^(-x) = (ρ-‖im z‖)^(κ₁-x) * (ρ-‖im z‖)^(-κ₁) := by rw [← Real.rpow_add hs]; congr 1; ring
    rw [e]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hs.le _)
    refine (Real.rpow_le_rpow hs.le hs1 (by linarith [hx.2])).trans ?_
    conv_rhs => rw [← Real.rpow_one (max 1 R)]
    exact Real.rpow_le_rpow_of_exponent_le hm1 (by linarith [hx.1])
  have hsum : gap f z q = (f (z + up (one q)) - f z) + (f (z + up (two q)) - f (z + up (-q.1))) := by unfold gap; ring
  rw [hsum]
  refine (norm_add_le _ _).trans ((add_le_add a₁ a₂).trans ?_)
  have := mul_le_mul_of_nonneg_left hpow (show 0 ≤ 8*K by positivity)
  unfold cost tilt
  change _ ≤ K*(2 * max 1 R * (ρ-‖im z‖)^(-κ₁) * (4 * (angle q.1 q.2 * ‖q.1‖)^x))
  linarith

/-- The Maxwellian near a point, in a strip of any width. -/
theorem bulk_wide (G : Gas) {S : ℝ} (hS : 0 ≤ S) (x : Vel) {z : ComplexVel} (hz : ‖re z - x‖ ≤ 3) (hi : ‖im z‖ ≤ S) :
    ‖G.bulk z‖ ≤ Real.exp (S^2/(2*G.θ)) * (2^(3/2:ℝ) * Real.exp (14/G.θ)) * G.warm.M x := by
  have h₁ := bulk_near G x (z := up (re z)) (by rw [re_up]; exact hz) (by rw [im_up,norm_zero]; norm_num)
  rw [G.bulk_norm,im_up,re_up,norm_zero] at h₁
  rw [G.bulk_norm]
  have h₂ : Real.exp (‖im z‖^2/(2*G.θ)) ≤ Real.exp (S^2/(2*G.θ)) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hi 2) (by have := G.hθ; positivity))
  have h₃ : G.M (re z) ≤ 2^(3/2:ℝ) * Real.exp (14/G.θ) * G.warm.M x := by simpa using h₁
  rw [mul_assoc]
  exact mul_le_mul h₂ h₃ (G.M_pos _).le (Real.exp_pos _).le

/-- The collision operator keeps holomorphic slices. -/
theorem N_slice (G : Gas) {W : ℝ} (hl : Load G.warm W (tilt κ₁ κ)) (h0 : 0 ≤ κ) (h1 : κ ≤ κ₁) (h2 : κ₁ ≤ 1) (hρ : ρ ≤ R)
    (hf : Measurable f) (hs : Sliced ρ f) (hb : ∀ z ∈ tube ρ, ‖f z‖ ≤ K) : Sliced ρ (G.N f) := by
  intro z hz e
  have hK : 0 ≤ K := (norm_nonneg _).trans (hb z hz)
  have hσ : 0 < ρ-‖im z‖ := sub_pos.mpr hz
  have hR : 0 ≤ R := (norm_nonneg (im z)).trans ((le_of_lt hz).trans hρ)
  obtain ⟨δ,hδ,hδ1,hδe,hr⟩ := line_room hz e
  let A := Real.exp (R^2/(2*G.θ)) * (2^(3/2:ℝ) * Real.exp (14/G.θ))
  have hA : 0 ≤ A := by positivity
  let B := Real.exp (5*K)*(K*cost R κ₁ ((ρ-‖im z‖)/2))
  have hB : 0 ≤ B := by have := cost_nn R κ₁ (s := (ρ-‖im z‖)/2) (by positivity); positivity
  have key := holo_integral (μ := (volume : Measure Vel).prod sphereLaw)
    (H := fun s q => (G.rate q : ℂ) * (G.bulk (z + s • up e + up (-q.1)) * net f (z + s • up e) q))
    (b := fun q => A*B*(G.warm.rate q * G.warm.M (re z + -q.1) * tilt κ₁ κ q)) hδ
    (fun s _ => (integrand_at G hf _).aestronglyMeasurable) ((hl.int (re z)).const_mul _)
    (ae_of_all _ fun q s hs' => ?_) (ae_of_all _ fun q s hs' => ?_)
  · have e' : (fun s : ℂ => G.N f (z + s • up e)) = fun s => ∫ q : Vel × Direction,
        (G.rate q : ℂ) * (G.bulk (z + s • up e + up (-q.1)) * net f (z + s • up e) q) ∂((volume : Measure Vel).prod sphereLaw) := by
      funext s
      unfold Gas.N
      exact integral_congr_ae (ae_of_all _ fun q => mul_assoc _ _ _)
    rw [e']
    exact key
  · obtain ⟨hin,hroom⟩ := hr s hs'
    rw [mem_ball_zero_iff] at hs'
    have hse : ‖s‖*‖e‖ ≤ 1 := (mul_le_mul_of_nonneg_right hs'.le (norm_nonneg e)).trans hδe
    have b₁ : ‖G.bulk (z + s • up e + up (-q.1))‖ ≤ A*G.warm.M (re z + -q.1) := by
      refine bulk_wide G hR _ ?_ ?_
      · have : re (z + s • up e + up (-q.1)) - (re z + -q.1) = s.re • e := by ext i; simp [re,up]
        rw [this,norm_smul]
        exact (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm s) (norm_nonneg e)).trans (by linarith)
      · rw [im_shift]
        have : ‖im (z + s • up e)‖ < ρ := hin
        linarith
    have b₂ : ‖net f (z + s • up e) q‖ ≤ B*tilt κ₁ κ q := by
      refine (net_size (fun v => hb _ (tube_shift hin v)) q (gap_bound hs hb hin h0 h1 h2 hρ q)).trans ?_
      have h₃ := mul_le_mul_of_nonneg_right (cost_anti (R := R) (h0.trans h1) (by positivity) hroom) (tilt_nn κ₁ κ q)
      have h₄ := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ Real.exp (5*K)*K by positivity)
      simp only [B]
      linarith
    have hM := (G.warm.M_pos (re z + -q.1)).le
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (G.rate_nn q),G.warm_rate]
    have h₅ := mul_le_mul_of_nonneg_left (mul_le_mul b₁ b₂ (norm_nonneg _) (mul_nonneg hA hM)) (G.rate_nn q)
    exact h₅.trans (le_of_eq (by ring))
  · obtain ⟨hin,_⟩ := hr s hs'
    have hy (y : Vel) : DifferentiableAt ℂ (fun s : ℂ => f (z + s • up e + up y)) s := by
      have e₁ : (fun s : ℂ => f (z + s • up e + up y)) = fun s : ℂ => f (z + up y + s • up e) := by
        funext s; congr 1; abel
      rw [e₁]
      refine hs.at ?_
      have := tube_shift hin y
      rwa [add_right_comm] at this
    have hbk : DifferentiableAt ℂ (fun s : ℂ => G.bulk (z + s • up e + up (-q.1))) s := by
      have e₁ : (fun s : ℂ => G.bulk (z + s • up e + up (-q.1))) = fun s : ℂ => G.bulk (z + up (-q.1) + s • up e) := by
        funext s; congr 1; abel
      rw [e₁]
      exact bulk_slice G _ e s
    have hn : DifferentiableAt ℂ (fun s : ℂ => net f (z + s • up e) q) s := by
      unfold net gap
      exact (hy _).cexp.mul (((((hy _).add (hy _)).sub (hs.at hin)).sub (hy _)).cexp.sub_const 1)
    exact ((hbk.mul hn).const_mul _).differentiableWithinAt

/-- Uniform limits keep holomorphic slices. -/
theorem sliced_limit {u : ℕ → ComplexVel → ℂ} {ε : ℕ → ℝ} (hu : ∀ n, Sliced ρ (u n)) (hε : Tendsto ε atTop (𝓝 0))
    (hn : ∀ n, ∀ z ∈ tube ρ, ‖u n z - f z‖ ≤ ε n) : Sliced ρ f := by
  intro z hz e
  obtain ⟨δ,hδ,_,_,hr⟩ := line_room hz e
  have hU : TendstoUniformlyOn (fun n (s : ℂ) => u n (z + s • up e)) (fun s => f (z + s • up e)) atTop (Metric.ball 0 δ) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro η hη
    filter_upwards [hε.eventually (gt_mem_nhds hη)] with n h s hs
    rw [dist_comm,dist_eq_norm]
    exact (hn n _ (hr s hs).1).trans_lt h
  have := hU.tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall fun n s hs => ((hu n).at (hr s hs).1).differentiableWithinAt) Metric.isOpen_ball
  exact this.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))

/-! ### The narrowing strip -/

theorem cost_time {T t : ℝ} (hR : 0 < R) (hT : 0 < T) (ht : t ∈ Icc 0 T) (h0 : 0 ≤ κ₁) (h1 : κ₁ < 1) {z : ComplexVel} (hz : z ∈ tube (rad R T t)) :
    IntegrableOn (fun τ => cost R κ₁ (rad R T τ-‖im z‖)) (Ioo 0 t) ∧
    (∫ τ in Ioo 0 t, cost R κ₁ (rad R T τ-‖im z‖)) ≤ 2*max 1 R*(R/2)^(-κ₁)/(1-κ₁)*T := by
  let m := R/(2*T)
  have hm : 0 < m := by positivity
  have hz' : ‖im z‖ < rad R T t := hz
  let g (τ : ℝ) : ℝ := 2*max 1 R*m^(-κ₁)*(t-τ)^(-κ₁)
  have hg : IntervalIntegrable g volume 0 t := by
    have h₁ : IntervalIntegrable (fun x : ℝ => x^(-κ₁)) volume 0 t := intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have h₂ := (h₁.comp_sub_left t).symm
    simp only [sub_zero,sub_self] at h₂
    exact h₂.const_mul _
  have hle (τ) (hτ : τ ∈ Ioo 0 t) : cost R κ₁ (rad R T τ-‖im z‖) ≤ g τ := by
    have hpos : 0 < m*(t-τ) := mul_pos hm (by linarith [hτ.2])
    have hge : m*(t-τ) ≤ rad R T τ-‖im z‖ := by
      have : rad R T τ - rad R T t = m*(t-τ) := by simp only [rad,m]; ring
      linarith
    refine (cost_anti h0 hpos hge).trans (le_of_eq ?_)
    unfold cost
    rw [Real.mul_rpow hm.le (by linarith [hτ.2])]
    simp only [g]; ring
  have hg' : IntegrableOn g (Ioo 0 t) := (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mp hg
  have hmeas : Measurable (fun τ => cost R κ₁ (rad R T τ-‖im z‖)) := by
    unfold cost rad
    exact ((((measurable_id.const_mul _).const_sub _).sub_const _).pow_const _).const_mul _
  have hnn (τ) (hτ : τ ∈ Ioo 0 t) : 0 ≤ cost R κ₁ (rad R T τ-‖im z‖) :=
    cost_nn _ _ (by have := rad_anti hR hT hτ.2.le; linarith)
  have hi : IntegrableOn (fun τ => cost R κ₁ (rad R T τ-‖im z‖)) (Ioo 0 t) := by
    refine hg'.mono' hmeas.aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioo).mono fun τ hτ => ?_)
    rw [Real.norm_of_nonneg (hnn τ hτ)]
    exact hle τ hτ
  refine ⟨hi,(setIntegral_mono_on hi hg' measurableSet_Ioo hle).trans ?_⟩
  have e₁ : (∫ τ in Ioo 0 t, g τ) = 2*max 1 R*m^(-κ₁)*(t^(1-κ₁)/(1-κ₁)) := by
    rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le ht.1]
    simp only [g]
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_sub_left (fun x : ℝ => x^(-κ₁)),sub_self,sub_zero,
      integral_rpow (Or.inl (by linarith))]
    rw [show -κ₁+1 = 1-κ₁ by ring,Real.zero_rpow (by linarith),sub_zero]
  rw [e₁]
  have e₂ : m^(-κ₁) = (R/2)^(-κ₁)*T^κ₁ := by
    rw [show m = (R/2)*T⁻¹ by simp only [m]; field_simp,Real.mul_rpow (by positivity) (by positivity),Real.inv_rpow hT.le,
      Real.rpow_neg hT.le,inv_inv]
  have e₃ : T^κ₁*t^(1-κ₁) ≤ T := by
    have h₁ : t^(1-κ₁) ≤ T^(1-κ₁) := Real.rpow_le_rpow ht.1 ht.2 (by linarith)
    calc T^κ₁*t^(1-κ₁) ≤ T^κ₁*T^(1-κ₁) := mul_le_mul_of_nonneg_left h₁ (by positivity)
      _ = T := by rw [← Real.rpow_add hT]; simp
  have h1' : 0 < 1-κ₁ := by linarith
  rw [e₂]
  have h₂ := mul_le_mul_of_nonneg_left e₃ (show 0 ≤ 2*max 1 R*(R/2)^(-κ₁)/(1-κ₁) by positivity)
  calc _ = 2*max 1 R*(R/2)^(-κ₁)/(1-κ₁)*(T^κ₁*t^(1-κ₁)) := by field_simp
    _ ≤ _ := h₂

end Kinetic.Short.Wide
end
