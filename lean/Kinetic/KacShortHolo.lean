module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacShortFirst

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ComplexConjugate
namespace Kinetic.Short

/-- A strip around the real velocities. -/
def tube (ρ : ℝ) : Set ComplexVel := {z | ‖im z‖ < ρ}

/-- Differentiability along the complex lines in real directions. -/
def Sliced (ρ : ℝ) (f : ComplexVel → ℂ) : Prop := ∀ z ∈ tube ρ, ∀ e : Vel, DifferentiableAt ℂ (fun s : ℂ => f (z + s • up e)) 0

variable {ρ K : ℝ} {f h : ComplexVel → ℂ} {z : ComplexVel} {e : Vel}

theorem slice_move (z : ComplexVel) (s t : ℂ) (e : Vel) : z + (s+t) • up e = z + s • up e + t • up e := by
  rw [add_smul,add_assoc]

theorem tube_shift (hz : z ∈ tube ρ) (v : Vel) : z + up v ∈ tube ρ := by
  change ‖im (z + up v)‖ < ρ
  rw [im_shift]; exact hz

theorem tube_line {s : ℂ} (hz : ‖im z‖ + ‖s‖*‖e‖ < ρ) : z + s • up e ∈ tube ρ := by
  change ‖im (z + s • up e)‖ < ρ
  rw [im_slice]
  have h₁ := norm_add_le (im z) (s.im • e)
  rw [norm_smul] at h₁
  have h₂ := mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm s) (norm_nonneg e)
  rw [← Real.norm_eq_abs] at h₂
  linarith

theorem Sliced.at (hf : Sliced ρ f) {s : ℂ} (hs : z + s • up e ∈ tube ρ) : DifferentiableAt ℂ (fun s : ℂ => f (z + s • up e)) s := by
  have h₁ := hf _ hs e
  have e₁ : (fun t : ℂ => f (z + t • up e)) = (fun t : ℂ => f (z + s • up e + t • up e)) ∘ fun t => t - s := by
    funext t
    simp only [Function.comp_apply]
    rw [← slice_move]; congr 3; ring
  rw [e₁]
  refine DifferentiableAt.comp s ?_ (differentiableAt_id.sub_const s)
  simpa using h₁

theorem Sliced.sub (hf : Sliced ρ f) (hh : Sliced ρ h) : Sliced ρ fun z => f z - h z :=
  fun z hz e => (hf z hz e).sub (hh z hz e)

theorem Sliced.mono {ρ' : ℝ} (hf : Sliced ρ f) (h : ρ' ≤ ρ) : Sliced ρ' f :=
  fun z hz e => hf z (lt_of_lt_of_le hz h) e

/-- Differences along the real velocities, with every power up to one. -/
theorem Sliced.holder (hf : Sliced ρ f) (hb : ∀ z ∈ tube ρ, ‖f z‖ ≤ K) (hz : z ∈ tube ρ) (y : Vel) {a q : ℝ} (ha : ‖y‖ ≤ a)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : ‖f (z + up y) - f z‖ ≤ 4*K*(a/(ρ-‖im z‖))^q := by
  have hs : 0 < ρ-‖im z‖ := sub_pos.mpr hz
  set s := ρ-‖im z‖
  have hK : 0 ≤ K := (norm_nonneg _).trans (hb z hz)
  have hbig : ‖f (z + up y) - f z‖ ≤ 2*K := (norm_sub_le _ _).trans (by linarith [hb z hz,hb _ (tube_shift hz y)])
  have ha0 : 0 ≤ a := (norm_nonneg y).trans ha
  have hlin : ‖f (z + up y) - f z‖ ≤ 4*K*(a/s) := by
    rcases eq_or_ne y 0 with rfl | hy
    · rw [up_zero,add_zero,sub_self,norm_zero]; positivity
    have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy
    rcases le_total ‖y‖ (s/2) with h | h
    · let e : Vel := (‖y‖⁻¹) • y
      have he : ‖e‖ = 1 := by simp only [e]; rw [norm_smul,norm_inv,norm_norm]; field_simp
      have hye : y = ‖y‖ • e := by simp only [e]; rw [smul_smul,mul_inv_cancel₀ hn.ne',one_smul]
      have hin (t : ℂ) (ht : t ∈ Metric.ball (0:ℂ) s) : z + t • up e ∈ tube ρ := by
        rw [mem_ball_zero_iff] at ht
        exact tube_line (by rw [he,mul_one]; simp only [s] at ht; linarith)
      have h₁ := holo_first (φ := fun t : ℂ => f (z + t • up e)) hs (fun t ht => (hf.at (hin t ht)).differentiableWithinAt)
        (fun t ht => hb _ (hin t ht)) (s := ((‖y‖ : ℝ) : ℂ)) (by rw [Complex.norm_real,norm_norm]; exact h)
      simp only [zero_smul,add_zero,Complex.norm_real,norm_norm,← up_smul,← hye] at h₁
      refine h₁.trans ?_
      have := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ha hs.le) (show 0 ≤ 4*K by positivity)
      calc _ = 4*K*(‖y‖/s) := by ring
        _ ≤ _ := this
    · refine hbig.trans ?_
      have : 1/2 ≤ a/s := by rw [le_div_iff₀ hs]; linarith
      have := mul_le_mul_of_nonneg_left this (show 0 ≤ 4*K by positivity)
      linarith
  rcases le_total (a/s) 1 with h | h
  · refine hlin.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rcases (show 0 ≤ a/s by positivity).eq_or_lt with h0 | h0
    · rw [← h0]; exact Real.rpow_nonneg le_rfl _
    · conv_lhs => rw [← Real.rpow_one (a/s)]
      exact Real.rpow_le_rpow_of_exponent_ge h0 h hq1
  · refine hbig.trans ?_
    have := mul_le_mul_of_nonneg_left (Real.one_le_rpow h hq0) (show 0 ≤ 4*K by positivity)
    linarith

/-- The price for the shrinking of the strip. -/
def cost (κ₁ : ℝ) (s : ℝ) : ℝ := 2 * s^(-κ₁)

theorem Sliced.gap_bound (hf : Sliced ρ f) (hb : ∀ z ∈ tube ρ, ‖f z‖ ≤ K) (hz : z ∈ tube ρ) {κ₁ κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ ≤ κ₁) (h2 : κ₁ ≤ 1)
    (hρ : ρ ≤ 1) (q : Vel × Direction) : ‖gap f z q‖ ≤ K*(cost κ₁ (ρ-‖im z‖) * tilt κ₁ κ q) := by
  have hs : 0 < ρ-‖im z‖ := sub_pos.mpr hz
  have hs1 : ρ-‖im z‖ ≤ 1 := by linarith [norm_nonneg (im z)]
  have hK : 0 ≤ K := (norm_nonneg _).trans (hb z hz)
  let x := if ‖q.1‖ ≤ 1 then κ₁ else κ
  have hx : 0 ≤ x ∧ x ≤ κ₁ := by simp only [x]; split_ifs; exacts [⟨h0.trans h1,le_rfl⟩,⟨h0,h1⟩]
  obtain ⟨s₁,s₂⟩ := one_size q
  have a₁ := hf.holder hb hz (one q) s₁ hx.1 (hx.2.trans h2)
  have a₂ := hf.holder hb (tube_shift hz (-q.1)) (two q - -q.1) s₂ hx.1 (hx.2.trans h2)
  have e : z + up (-q.1) + up (two q - -q.1) = z + up (two q) := by rw [add_assoc,← up_add]; congr 2; abel
  rw [e,im_shift] at a₂
  have hang : 0 ≤ angle q.1 q.2 * ‖q.1‖ := mul_nonneg (Real.arccos_nonneg _) (norm_nonneg _)
  have hpow : (angle q.1 q.2 * ‖q.1‖/(ρ-‖im z‖))^x ≤ (angle q.1 q.2 * ‖q.1‖)^x * (ρ-‖im z‖)^(-κ₁) := by
    rw [Real.div_rpow hang hs.le,div_eq_mul_inv,← Real.rpow_neg hs.le]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hs hs1 (by linarith [hx.2])) (Real.rpow_nonneg hang _)
  have hsum : gap f z q = (f (z + up (one q)) - f z) + (f (z + up (two q)) - f (z + up (-q.1))) := by unfold gap; ring
  rw [hsum]
  refine (norm_add_le _ _).trans ((add_le_add a₁ a₂).trans ?_)
  have := mul_le_mul_of_nonneg_left hpow (show 0 ≤ 8*K by positivity)
  unfold cost tilt
  change _ ≤ K*(2 * (ρ-‖im z‖)^(-κ₁) * (4 * (angle q.1 q.2 * ‖q.1‖)^x))
  linarith

/-! ### Holomorphic dependence of integrals -/

theorem holo_integral {X : Type*} [MeasurableSpace X] {μ : Measure X} {H : ℂ → X → ℂ} {b : X → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hm : ∀ s ∈ Metric.ball (0:ℂ) δ, AEStronglyMeasurable (H s) μ) (hbi : Integrable b μ)
    (hb : ∀ᵐ a ∂μ, ∀ s ∈ Metric.ball (0:ℂ) δ, ‖H s a‖ ≤ b a)
    (hd : ∀ᵐ a ∂μ, DifferentiableOn ℂ (fun s => H s a) (Metric.ball 0 δ)) : DifferentiableAt ℂ (fun s => ∫ a, H s a ∂μ) 0 := by
  have h0 : (0:ℂ) ∈ Metric.ball (0:ℂ) δ := Metric.mem_ball_self hδ
  have hsub : Metric.ball (0:ℂ) (δ/4) ⊆ Metric.ball 0 δ := Metric.ball_subset_ball (by linarith)
  have hnh : Metric.ball (0:ℂ) δ ∈ 𝓝 (0:ℂ) := Metric.isOpen_ball.mem_nhds h0
  have hderm : AEStronglyMeasurable (fun a => deriv (fun s => H s a) 0) μ := by
    obtain ⟨w,hw,hwb⟩ : ∃ w : ℕ → ℂ, Tendsto w atTop (𝓝[≠] 0) ∧ ∀ n, w n ∈ Metric.ball (0:ℂ) δ := by
      refine ⟨fun n => (((δ/2)*(1/((n:ℝ)+1)) : ℝ) : ℂ),tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun n => ?_⟩,fun n => ?_⟩
      · have h₁ := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (δ/2)
        rw [mul_zero] at h₁
        have h₂ := (Complex.continuous_ofReal.tendsto 0).comp h₁
        rwa [Complex.ofReal_zero] at h₂
      · exact Complex.ofReal_ne_zero.mpr (by positivity)
      · rw [mem_ball_zero_iff,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
        have : 1/((n:ℝ)+1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
        nlinarith
    refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun (n : ℕ) a => (w n)⁻¹ • (H (w n) a - H 0 a)) (fun n => ?_) ?_
    · exact AEStronglyMeasurable.const_smul ((hm _ (hwb n)).sub (hm 0 h0)) (w n)⁻¹
    · filter_upwards [hd] with a ha
      have h₁ := (ha.differentiableAt hnh).hasDerivAt.tendsto_slope_zero.comp hw
      refine h₁.congr fun n => ?_
      simp only [Function.comp_apply,zero_add]
  have hF := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ) (μ := μ) (F := H) (F' := fun s a => deriv (fun s => H s a) s)
    (x₀ := 0) (s := Metric.ball 0 (δ/4)) (bound := fun a => 2/δ * b a) (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity)))
    ((Filter.eventually_of_mem hnh) fun s hs => hm s hs)
    (hbi.mono' (hm 0 h0) (hb.mono fun a ha => ha 0 h0)) hderm (by
      filter_upwards [hb,hd] with a ha hda s hs
      rw [mem_ball_zero_iff] at hs
      refine (holo_deriv hδ hda ha (a := δ/2) (by positivity) (by linarith)).trans (le_of_eq ?_)
      field_simp) (hbi.const_mul _) (by
      filter_upwards [hd] with a ha s hs
      exact (ha.differentiableAt (Metric.isOpen_ball.mem_nhds (hsub hs))).hasDerivAt)
  exact hF.2.differentiableAt

end Kinetic.Short
end
