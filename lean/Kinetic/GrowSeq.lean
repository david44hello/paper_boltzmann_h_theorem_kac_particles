module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.GrowLimit
public import Kinetic.GrowMol

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic

namespace Grow

open Unique Weak Graze Tail

variable {γ R B B₁ B₂ C A m : ℝ} {κ : ℕ} {K : Dynamics} {M φ ψ g : Density}

/-- The logarithm of the reference Gaussian. -/
def bell (v : Vel) : ℝ := -(‖v‖^2/2)
/-- The reference Gaussian. -/
def star (v : Vel) : ℝ := Real.exp (bell v)

theorem star_exact : ExactMaxwellian star := by
  refine ⟨(2*Real.pi*1)^(3/2:ℝ),by positivity,0,1,one_pos,funext fun v => ?_⟩
  unfold maxwellian star bell
  rw [← Real.rpow_add (by positivity)]
  norm_num
  congr 1
  ring

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem sub_deriv {a b : E → F} {v : E} (ha : DifferentiableAt ℝ a v) (hb : DifferentiableAt ℝ b v) :
    ‖fderiv ℝ (fun v => a v - b v) v‖ ≤ ‖fderiv ℝ a v‖ + ‖fderiv ℝ b v‖ := by
  rw [show fderiv ℝ (fun v => a v - b v) v = fderiv ℝ a v - fderiv ℝ b v from (ha.hasFDerivAt.sub hb.hasFDerivAt).fderiv]
  exact norm_sub_le _ _
end

theorem Rise.sub (h₁ : Rise φ B₁ κ) (h₂ : Rise ψ B₂ κ) : Rise (fun v => φ v - ψ v) (B₁+B₂) κ := by
  have d₁ := h₁.smooth.differentiable (by simp)
  have d₂ := h₂.smooth.differentiable (by simp)
  have s₁ : ContDiff ℝ ∞ (fderiv ℝ φ) := h₁.smooth.fderiv_right (by simp)
  have s₂ : ContDiff ℝ ∞ (fderiv ℝ ψ) := h₂.smooth.fderiv_right (by simp)
  have e : fderiv ℝ (fun v => φ v - ψ v) = fun v => fderiv ℝ φ v - fderiv ℝ ψ v :=
    funext fun v => ((d₁ v).hasFDerivAt.sub (d₂ v).hasFDerivAt).fderiv
  refine ⟨h₁.smooth.sub h₂.smooth,add_nonneg h₁.nn h₂.nn,fun v => ?_,fun v => ?_⟩
  · refine (sub_deriv (d₁ v) (d₂ v)).trans ((add_le_add (h₁.der v) (h₂.der v)).trans (le_of_eq (by ring)))
  · rw [e]
    refine (sub_deriv ((s₁.differentiable (by simp)) v) ((s₂.differentiable (by simp)) v)).trans
      ((add_le_add (h₁.two v) (h₂.two v)).trans (le_of_eq (by ring)))

theorem bell_fderiv : fderiv ℝ bell = fun v => -(innerSL ℝ v) := by
  funext v
  have h := ((hasStrictFDerivAt_norm_sq v).hasFDerivAt.mul_const ((2:ℝ)⁻¹)).neg
  have e : bell = fun v => -(‖v‖^2*2⁻¹) := funext fun v => by unfold bell; ring
  rw [e]
  refine h.fderiv.trans ?_
  ext x
  simp

theorem bell_smooth : ContDiff ℝ ∞ bell := by
  unfold bell
  exact ((contDiff_norm_sq ℝ).div_const _).neg

theorem bell_rise (hκ : 1 ≤ κ) : Rise bell 1 κ := by
  have h1 (v : Vel) : lift v ≤ lift v^κ := le_self_pow₀ (lift_one v) (by omega)
  refine ⟨bell_smooth,zero_le_one,fun v => ?_,fun v => ?_⟩
  · rw [bell_fderiv,norm_neg,innerSL_apply_norm,one_mul]
    exact (by unfold lift; linarith : ‖v‖ ≤ lift v).trans (h1 v)
  · have h₁ : LipschitzWith 1 (fderiv ℝ bell) := LipschitzWith.of_dist_le_mul fun x y => by
      rw [dist_eq_norm,dist_eq_norm,bell_fderiv]
      have : -(innerSL ℝ x) - -(innerSL ℝ y) = innerSL ℝ (y-x) := by rw [map_sub]; abel
      rw [this,innerSL_apply_norm,norm_sub_rev]
      simp
    have h₂ := norm_fderiv_le_of_lipschitz ℝ h₁ (x₀ := v)
    rw [one_mul]
    exact h₂.trans ((lift_one v).trans (h1 v))

theorem inner_diff (x y : Vel) : -(innerSL ℝ x) - -(innerSL ℝ y) = -(innerSL ℝ (x-y)) := by
  rw [map_sub]
  abel

theorem apply_diff (L₁ L₂ L₃ L₄ : Covector) (k : Vel) : ((L₁-L₃)-(L₂-L₄)) k = (L₁-L₂) k - (L₃-L₄) k := by
  change (L₁ k-L₃ k)-(L₂ k-L₄ k) = (L₁ k-L₂ k)-(L₃ k-L₄ k)
  ring

/-- The reference Gaussian does not change along the rotations. -/
theorem bell_flat (z : Pair) (i : Fin 3) : testL bell z i = 0 := by
  have h : fderiv ℝ bell (z.1 + (1/2:ℝ) • z.2) - fderiv ℝ bell (z.1 - (1/2:ℝ) • z.2) = -(innerSL ℝ z.2) := by
    have e : (z.1 + (1/2:ℝ) • z.2) - (z.1 - (1/2:ℝ) • z.2) = z.2 := by module
    simp only [bell_fderiv]
    rw [inner_diff,e]
  rw [testL_component bell_smooth,h]
  have := tangent_axis i z.2
  rw [real_inner_comm] at this
  simp [this]

theorem gainL_bell (hφ : ContDiff ℝ ∞ φ) (γ : ℝ) (z : Pair) : gainL γ (fun v => φ v - bell v) z = gainL γ φ z := by
  have hs : ContDiff ℝ ∞ (fun v => φ v - bell v) := hφ.sub bell_smooth
  have e : fderiv ℝ (fun v => φ v - bell v) = fun v => fderiv ℝ φ v - fderiv ℝ bell v :=
    funext fun v => (((hφ.differentiable (by simp)) v).hasFDerivAt.sub ((bell_smooth.differentiable (by simp)) v).hasFDerivAt).fderiv
  have h₁ (z : Pair) (i : Fin 3) : testL (fun v => φ v - bell v) z i = testL φ z i := by
    have h₂ := bell_flat z i
    rw [testL_component bell_smooth] at h₂
    rw [testL_component hs,testL_component hφ,e,apply_diff]
    linarith
  have h₂ : testL (fun v => φ v - bell v) z = testL φ z := by ext i; exact h₁ z i
  unfold gainL
  rw [h₂]
  simp only [h₁]

/-- For the Boltzmann equation the comparison state is a perturbation of a Maxwellian. -/
def Based (K : Dynamics) (M : Density) : Prop :=
  match K with
  | .boltzmann _ => ExactMaxwellian M
  | .landau => True

/-- The Maxwellian of the comparison state. -/
def refM (K : Dynamics) (M : Density) : Density :=
  match K with
  | .boltzmann _ => M
  | .landau => star

/-- Its logarithm where it is not part of the state. -/
def refL (K : Dynamics) : Density :=
  match K with
  | .boltzmann _ => fun _ => 0
  | .landau => bell

theorem refL_zero (K : Dynamics) : refL K 0 = 0 := by cases K <;> simp [refL,bell]
theorem refL_smooth (K : Dynamics) : ContDiff ℝ ∞ (refL K) := by
  cases K with
  | boltzmann b => exact contDiff_const
  | landau => exact bell_smooth

theorem zero_rise : Rise (fun _ => 0) 1 κ := by
  refine ⟨contDiff_const,zero_le_one,fun v => ?_,fun v => ?_⟩
  · rw [fderiv_const_apply,norm_zero]
    exact mul_nonneg zero_le_one (pow_nonneg (by positivity) _)
  · have : fderiv ℝ (fun _ : Vel => (0:ℝ)) = fun _ => 0 := funext fun v => fderiv_const_apply _
    rw [this,zero_op (fderiv_const_apply _)]
    exact mul_nonneg zero_le_one (pow_nonneg (by positivity) _)

theorem refL_rise (K : Dynamics) (hκ : 1 ≤ κ) : Rise (refL K) 1 κ := by
  cases K with
  | boltzmann b => exact zero_rise
  | landau => exact bell_rise hκ

theorem refM_exact (hM : Based K M) : ExactMaxwellian (refM K M) := by
  cases K with
  | boltzmann b => exact hM
  | landau => exact star_exact

/-- The smooth exponent before the cut. -/
def smoothed (K : Dynamics) (n : ℕ) (ρ : Density) (v : Vel) : ℝ := mol n ρ v - refL K v
/-- The test exponents. -/
def seq (K : Dynamics) (n : ℕ) (ρ : Density) : Density := cutAt ((n:ℝ)+1) (smoothed K n ρ)

/-- The comparison state at one time. -/
structure Frame (K : Dynamics) (M : Density) (R C : ℝ) (κ : ℕ) (ρ : Density) (p : Vel → Covector) (A : Vel → Hessian)
    (g : Density) : Prop where
  steep : Steep ρ p A C κ
  shape : match K with
    | .boltzmann _ => (∀ v, g v = M v*Real.exp (ρ v)) ∧ ∀ v, |ρ v| ≤ R
    | .landau => (∀ v, g v = Real.exp (ρ v)) ∧ (∀ v, g v ≤ R) ∧ Load R (18*(2*κ+2)) g

variable {ρ : Density} {p : Vel → Covector} {A' : Vel → Hessian}

theorem Frame.state (h : Frame K M R C κ ρ p A' g) : g = tilt (refM K M) (fun v => ρ v - refL K v) := by
  cases K with
  | boltzmann b =>
    funext v
    rw [h.shape.1 v]
    simp [tilt,refM,refL]
  | landau =>
    funext v
    rw [h.shape.1 v]
    unfold tilt refM refL star
    rw [← Real.exp_add]
    congr 1
    ring

theorem smoothed_rise (hκ : 1 ≤ κ) (h : Steep ρ p A' C κ) (n : ℕ) : Rise (smoothed K n ρ) (2^κ*C+1) κ :=
  (h.rise n).sub (refL_rise K hκ)

theorem cutAt_bound {r : ℝ} (h : Rise ψ B κ) (hr : 0 < r) (v : Vel) : |cutAt r ψ v| ≤ |ψ 0| + B*(1+2*r)^κ*(2*r) := by
  have hB := h.nn
  rcases le_total (2*r) ‖v‖ with hv|hv
  · rw [cutAt_out hr hv]
    have : 0 ≤ B*(1+2*r)^κ*(2*r) := by positivity
    linarith
  · have h₁ := h.diff v
    have h₂ : B*(1+‖v‖)^κ*‖v‖ ≤ B*(1+2*r)^κ*(2*r) := by gcongr
    unfold cutAt
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul,abs_of_nonneg plateau.nonneg]
    exact (mul_le_of_le_one_left (abs_nonneg _) plateau.le_one).trans (h₁.trans h₂)

theorem cutAt_grow {r : ℝ} (h : Rise ψ B κ) (v : Vel) : |cutAt r ψ v| ≤ (|ψ 0| + B)*lift v^(κ+1) := by
  have hB := h.nn
  have h₁ := h.diff v
  have hL := lift_one v
  have hL0 := lift_pos v
  have h₂ : B*(1+‖v‖)^κ*‖v‖ ≤ B*lift v^(κ+1) := by
    change B*lift v^κ*‖v‖ ≤ _
    have : ‖v‖ ≤ lift v := by unfold lift; linarith
    have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ B*lift v^κ)
    rw [pow_succ]
    linarith
  have h₃ : |ψ 0| ≤ |ψ 0| * lift v^(κ+1) := le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hL)
  unfold cutAt
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg plateau.nonneg]
  have := (mul_le_of_le_one_left (abs_nonneg (ψ v - ψ 0)) (plateau.le_one (x := r⁻¹ • v))).trans (h₁.trans h₂)
  linarith

theorem seq_conv (h : Steep ρ p A' C κ) : ∀ᵐ v, Tendsto (fun n => seq K n ρ v) atTop (𝓝 (ρ v - refL K v)) := by
  filter_upwards [mol_limit h.jet.1.1] with v hv
  refine (hv.sub_const (refL K v)).congr' ?_
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop ‖v‖] with n hn
  exact (cutAt_in (φ := smoothed K n ρ) (r := (n:ℝ)+1) (by positivity) (by linarith)).symm

theorem exp_mix {a b s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : Real.exp ((1-s)*a+s*b) ≤ Real.exp a + Real.exp b := by
  have h₁ := Real.exp_pos a
  have h₂ := Real.exp_pos b
  rcases le_total a b with h|h
  · have : (1-s)*a+s*b ≤ b := by nlinarith
    linarith [Real.exp_le_exp.mpr this]
  · have : (1-s)*a+s*b ≤ a := by nlinarith
    linarith [Real.exp_le_exp.mpr this]

theorem Held.mono {A₂ m₂ : ℝ} {n : ℕ} (h : Held A m n g) (hA : A ≤ A₂) (hm : m ≤ m₂) : Held A₂ m₂ n g :=
  ⟨h.meas,h.pos,h.le.mono fun _ hv => hv.trans hA,h.int,h.mom.trans hm⟩

/-- A state below the sum of two states. -/
theorem held_below {n : ℕ} {a : Density} {m₂ : ℝ} (hgm : Measurable g) (hg : ∀ v, 0 < g v) (hle : ∀ v, g v ≤ a v) (hA : ∀ v, a v ≤ A)
    (ha : Load m₂ n a) : Held A m₂ n g := by
  have hL (v : Vel) : 0 ≤ lift v^n := pow_nonneg (lift_pos v).le _
  have hp (v : Vel) := mul_le_mul_of_nonneg_left (hle v) (hL v)
  have hi : Integrable fun v => lift v^n*g v := ha.int.mono' ((lift_meas.pow_const n).mul hgm).aestronglyMeasurable (ae_of_all _ fun v => by
    rw [Real.norm_of_nonneg (mul_nonneg (hL v) (hg v).le)]
    exact hp v)
  exact ⟨hgm,hg,ae_of_all _ fun v => (hle v).trans (hA v),hi,(integral_mono hi ha.int hp).trans ha.mom⟩

theorem Load.scale {n : ℕ} {a : Density} (ha : Load m n a) {c : ℝ} (hc : 0 ≤ c) : Load (c*m) n (fun v => c*a v) := by
  have e : (fun v => lift v^n*(c*a v)) = fun v => c*(lift v^n*a v) := by ext v; ring
  refine ⟨ha.meas.const_mul c,fun v => mul_nonneg hc (ha.nn v),by rw [e]; exact ha.int.const_mul c,?_⟩
  rw [e,integral_const_mul]
  exact mul_le_mul_of_nonneg_left ha.mom hc

theorem Load.add {n : ℕ} {a b : Density} {m₂ : ℝ} (ha : Load m n a) (hb : Load m₂ n b) : Load (m+m₂) n (fun v => a v + b v) := by
  have e : (fun v => lift v^n*(a v+b v)) = fun v => lift v^n*a v + lift v^n*b v := by ext v; ring
  refine ⟨ha.meas.add hb.meas,fun v => add_nonneg (ha.nn v) (hb.nn v),by rw [e]; exact ha.int.add hb.int,?_⟩
  rw [e,integral_add ha.int hb.int]
  exact add_le_add ha.mom hb.mom

/-- The bounds for the states of the test exponents. They are uniform. -/
theorem seq_states (hM : Based K M) (R C : ℝ) (κ : ℕ) :
    ∃ A m, 0 < A ∧ 0 ≤ m ∧ ∀ ρ p A' g, Frame K M R C κ ρ p A' g → Held A m (18*(2*κ+2)) g ∧
      (∀ n, Fit K R (seq K n ρ)) ∧ (∀ n, Held A m (18*(2*κ+2)) (tilt (refM K M) (seq K n ρ))) ∧
      Tendsto (fun n => ∫ v, |tilt (refM K M) (seq K n ρ) v - g v|) atTop (𝓝 0) := by
  have sm {K : Dynamics} {ρ : Density} {p : Vel → Covector} {A' : Vel → Hessian} (h : Steep ρ p A' C κ) (n : ℕ) :
      Measurable (seq K n ρ) :=
    (cutAt_smooth ((mol_smooth n h.jet.1.1).sub (refL_smooth K)) _).continuous.measurable
  cases K with
  | boltzmann b =>
    obtain ⟨A₀,m₀,hA₀,hm₀,hMp,hMA,hML⟩ := exact_load (show ExactMaxwellian M from hM) (18*(2*κ+2))
    refine ⟨Real.exp R*A₀,Real.exp R*m₀,by positivity,by positivity,fun ρ p A' g h => ?_⟩
    obtain ⟨hg,hρ⟩ := h.shape
    have hL := hML.scale (Real.exp_pos R).le
    have below {φ : Density} (hφm : Measurable φ) (hφ : ∀ v, |φ v| ≤ R) : Held (Real.exp R*A₀) (Real.exp R*m₀) (18*(2*κ+2)) (tilt M φ) ∧
        ∀ v, tilt M φ v ≤ Real.exp R*M v := by
      have hle (v : Vel) : tilt M φ v ≤ Real.exp R*M v := by
        unfold tilt
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ((le_abs_self _).trans (hφ v))) (hMp v).le
      exact ⟨held_below (hML.meas.mul hφm.exp) (fun v => mul_pos (hMp v) (Real.exp_pos _)) hle
        (fun v => mul_le_mul_of_nonneg_left (hMA v) (Real.exp_pos R).le) hL,hle⟩
    have hfit (n : ℕ) (v : Vel) : |seq (.boltzmann b) n ρ v| ≤ R := by
      obtain ⟨s,s0,s1,e⟩ := cutAt_mix ((n:ℝ)+1) (smoothed (.boltzmann b) n ρ) v
      have hb (w : Vel) : |smoothed (.boltzmann b) n ρ w| ≤ R := by
        simp only [smoothed,refL,sub_zero]
        exact mol_bound n (ae_of_all _ hρ) w
      have h₁ := abs_le.mp (hb 0)
      have h₂ := abs_le.mp (hb v)
      unfold seq
      rw [e]
      exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩
    have hge : g = tilt M ρ := funext hg
    have hgH := (below h.steep.meas hρ)
    rw [← hge] at hgH
    refine ⟨hgH.1,hfit,fun n => (below (sm h.steep n) (hfit n)).1,?_⟩
    have hconv := seq_conv (K := .boltzmann b) h.steep
    have hdom : Integrable fun v => 2*(Real.exp R*M v) := (hML.zero.1.const_mul _).const_mul 2
    have := tendsto_integral_of_dominated_convergence (F := fun n v => |tilt M (seq (.boltzmann b) n ρ) v - g v|) (f := fun _ => 0)
      (fun v => 2*(Real.exp R*M v)) (fun n => (((hML.meas.mul (sm h.steep n).exp).sub hgH.1.meas).abs).aestronglyMeasurable) hdom
      (fun n => ae_of_all _ fun v => by
        have h₁ := (below (sm h.steep n) (hfit n)).2 v
        have h₂ := hgH.2 v
        have h₃ := (below (sm h.steep n) (hfit n)).1.pos v
        have h₄ := hgH.1.pos v
        rw [Real.norm_eq_abs,abs_abs]
        exact abs_le.mpr ⟨by linarith,by linarith⟩) (by
        filter_upwards [hconv] with v hv
        have h₁ : Tendsto (fun n => tilt M (seq (.boltzmann b) n ρ) v) atTop (𝓝 (g v)) := by
          rw [hge]
          have := ((Real.continuous_exp.tendsto _).comp hv).const_mul (M v)
          simpa [refL,tilt] using this
        have h₂ := (h₁.sub_const (g v)).abs
        rwa [sub_self,abs_zero] at h₂)
    rw [integral_zero] at this
    exact this
  | landau =>
    obtain ⟨A₀,m₀,hA₀,hm₀,hMp,hMA,hML⟩ := exact_load star_exact (18*(2*κ+2))
    refine ⟨|R| * A₀+|R|+1,|R| * m₀+2^(18*(2*κ+2)) * |R|,by positivity,by positivity,fun ρ p A' g h => ?_⟩
    obtain ⟨hg,hgR,hgL⟩ := h.shape
    have hR : 0 < R := (show 0 < g 0 by rw [hg]; exact Real.exp_pos _).trans_le (hgR 0)
    rw [abs_of_pos hR]
    have hgp (v : Vel) : 0 < g v := by rw [hg]; exact Real.exp_pos _
    have hge : (fun v => Real.exp (ρ v)) = g := (funext hg).symm
    have ig := hgL.zero.1
    have hexp (n : ℕ) (v : Vel) : Real.exp (mol n ρ v) ≤ mol n g v := by
      have := mol_exp n h.steep.jet.1.1 (by rw [hge]; exact ig) v
      rwa [hge] at this
    have hmR (n : ℕ) (v : Vel) : mol n g v ≤ R := (le_abs_self _).trans
      (mol_bound n (ae_of_all _ fun v => by rw [abs_of_pos (hgp v)]; exact hgR v) v)
    have hle (n : ℕ) (v : Vel) : tilt star (seq .landau n ρ) v ≤ R*star v + mol n g v := by
      obtain ⟨s,s0,s1,e⟩ := cutAt_mix ((n:ℝ)+1) (smoothed .landau n ρ) v
      have h₁ := exp_mix (a := smoothed .landau n ρ 0) (b := smoothed .landau n ρ v) s0 s1
      have h₂ : Real.exp (smoothed .landau n ρ 0) ≤ R := by
        have : smoothed .landau n ρ 0 = mol n ρ 0 := by unfold smoothed; rw [refL_zero,sub_zero]
        rw [this]
        exact (hexp n 0).trans (hmR n 0)
      have h₃ : star v*Real.exp (smoothed .landau n ρ v) = Real.exp (mol n ρ v) := by
        unfold star smoothed refL
        rw [← Real.exp_add]
        congr 1
        ring
      have h₄ := mul_le_mul_of_nonneg_left (h₁.trans (add_le_add h₂ le_rfl)) (hMp v).le
      unfold tilt seq
      rw [e]
      refine h₄.trans ?_
      rw [mul_add,h₃]
      linarith [hexp n v]
    have hload (n : ℕ) := (hML.scale hR.le).add (mol_moment n _ hgL)
    have hstates (n : ℕ) : Held (R*A₀+R+1) (R*m₀+2^(18*(2*κ+2))*R) (18*(2*κ+2)) (tilt star (seq .landau n ρ)) :=
      held_below (hML.meas.mul (sm h.steep n).exp) (fun v => mul_pos (hMp v) (Real.exp_pos _)) (hle n)
        (fun v => by have := mul_le_mul_of_nonneg_left (hMA v) hR.le; linarith [hmR n v]) (hload n)
    have hgH : Held (R*A₀+R+1) (R*m₀+2^(18*(2*κ+2))*R) (18*(2*κ+2)) g := by
      refine Held.mono (A := R) (m := R) ⟨hgL.meas,hgp,ae_of_all _ hgR,hgL.int,hgL.mom⟩ (by nlinarith [mul_pos hR hA₀]) ?_
      have h₁ : (1:ℝ) ≤ 2^(18*(2*κ+2)) := one_le_pow₀ (by norm_num)
      have := le_mul_of_one_le_left hR.le h₁
      have : 0 ≤ R*m₀ := by positivity
      linarith
    refine ⟨hgH,fun _ => trivial,hstates,?_⟩
    have hconv := seq_conv (K := .landau) h.steep
    have iS := hML.zero.1.const_mul R
    have iY (n : ℕ) : Integrable fun v => R*star v + mol n g v + g v := (iS.add (mol_int n ig).1).add ig
    have iY₀ : Integrable fun v => R*star v + g v + g v := (iS.add ig).add ig
    have := dominated_moving (μ := volume) (X := fun n v => |tilt star (seq .landau n ρ) v - g v|) (X₀ := fun _ => 0)
      (Y := fun n v => R*star v + mol n g v + g v) (Y₀ := fun v => R*star v + g v + g v)
      (fun n => (((hML.meas.mul (sm h.steep n).exp).sub hgH.meas).abs).aestronglyMeasurable) iY iY₀
      (fun n => ae_of_all _ fun v => by
        have h₁ := hle n v
        have h₃ := (hstates n).pos v
        have h₄ := hgp v
        rw [abs_abs]
        exact abs_le.mpr ⟨by linarith,by linarith⟩) (ae_of_all _ fun v => by
          rw [abs_zero]
          have := hgp v
          have := hMp v
          positivity) (by
        filter_upwards [hconv] with v hv
        have h₁ : Tendsto (fun n => tilt star (seq .landau n ρ) v) atTop (𝓝 (g v)) := by
          rw [h.state]
          exact ((Real.continuous_exp.tendsto _).comp hv).const_mul (star v)
        have h₂ := (h₁.sub_const (g v)).abs
        rwa [sub_self,abs_zero] at h₂) (by
        refine (mol_mean ig fun v => (hgp v).le).congr fun n => integral_congr_ae (ae_of_all _ fun v => ?_)
        simp only
        congr 1
        ring)
    rw [integral_zero] at this
    exact this

/-- The logarithm of a Maxwellian grows like the energy. -/
theorem exact_log (hM : ExactMaxwellian M) : ∃ S, 0 ≤ S ∧ ∀ v, |Real.log (M v)| ≤ S*lift v^2 := by
  obtain ⟨m,hm,e,θ,hθ,rfl⟩ := hM
  refine ⟨|Real.log (m * (2 * Real.pi * θ) ^ (-3/2 : ℝ))| + (1+‖e‖)^2/(2*θ),by positivity,fun v => ?_⟩
  rw [maxwell_log e hm hθ v]
  refine (abs_sub _ _).trans ?_
  have hL := lift_one v
  have h₁ : ‖v-e‖ ≤ (1+‖e‖)*lift v := by
    have := norm_sub_le v e
    unfold lift
    nlinarith [norm_nonneg v,norm_nonneg e,mul_nonneg (norm_nonneg v) (norm_nonneg e)]
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) h₁ 2
  rw [mul_pow] at h₂
  rw [abs_of_nonneg (by positivity : 0 ≤ ‖v-e‖^2/(2*θ))]
  have h₃ := div_le_div_of_nonneg_right h₂ (by positivity : 0 ≤ 2*θ)
  have h₄ := le_mul_of_one_le_right (abs_nonneg (Real.log (m * (2 * Real.pi * θ) ^ (-3/2 : ℝ)))) (one_le_pow₀ hL (n := 2))
  have h₅ : (1+‖e‖)^2*lift v^2/(2*θ) = (1+‖e‖)^2/(2*θ)*lift v^2 := by ring
  rw [h₅] at h₃
  linarith

/-- The gains of the test exponents converge to the collision values. -/
theorem tool_exists (hl : -4 ≤ γ) (hg : γ < 0) (hK : Plain K)
    (hM : Based K M) (R B C m : ℝ) (hA : 0 < A) (κ : ℕ) :
    ∃ P Q C' e, Kin γ K (refM K M) R B A m κ P Q C' e ∧ ∀ (ρ : Density) (p : Vel → Covector) (A' : Vel → Hessian)
      (g : Density) (val : Pair → ℝ), Frame K M R C κ ρ p A' g →
      (∀ n, Fit K R (seq K n ρ)) → (∀ᵐ z : Pair, CollisionValue γ K ρ p A' (left z) (right z) (val z)) →
      ∃ Pj : ℕ → Pair → ℝ, (∀ j, ∀ᵐ z, Tendsto (fun n => P j (seq K n ρ) z) atTop (𝓝 (Pj j z))) ∧
        ∀ᵐ z, Tendsto (fun j => Pj j z) atTop (𝓝 (val z)) := by
  have e₂ (z : Pair) : left z - right z = z.2 := by unfold left right; module
  have e₁ (z : Pair) : (1/2:ℝ) • (left z + right z) = z.1 := by unfold left right; module
  cases K with
  | landau =>
    obtain ⟨Q,C',h⟩ := kin_landau (γ := γ) (M := star) hl hg star_exact R B m hA κ
    refine ⟨_,Q,C',_,h,fun ρ p A' g val hF _ hv => ⟨fun _ => valueL γ p A',fun _ => ?_,?_⟩⟩
    · filter_upwards [jet_gain hF.steep.jet γ] with z hz
      refine hz.congr' ?_
      filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (size z)] with n hn
      have hs := mol_smooth n hF.steep.jet.1.1
      have hs' : ContDiff ℝ ∞ (fun v => mol n ρ v - bell v) := hs.sub bell_smooth
      rw [← gainL_bell hs γ z]
      exact (gainL_local (cutAt_smooth hs' _) hs' γ fun v hv => cutAt_in (r := (n:ℝ)+1) (by positivity) (by linarith)).symm
    · filter_upwards [hv] with z hz
      have hq : val z = 4 * ‖left z - right z‖^γ * landauTerm p A' (left z) (right z) := hz
      rw [hq,e₂]
      exact tendsto_const_nhds
  | boltzmann b =>
    have hb : Plain (.boltzmann b) := hK
    rcases (zero_le (a := angularMoment b 2)).eq_or_lt with h0|h0
    · refine ⟨_,_,_,_,kin_idle hb h0.symm,fun ρ p A' g val _ _ hv => ⟨fun _ _ => 0,fun _ => ae_of_all _ fun _ => tendsto_const_nhds,?_⟩⟩
      filter_upwards [hv,pair_norm_pos] with z hz hk
      obtain ⟨_,h₂⟩ := hz
      have hvw : left z - right z ≠ 0 := by rw [e₂]; exact norm_pos_iff.mp hk
      have ht (n : ℕ) : truncatedQ γ b ρ (left z) (right z) n = 0 := by
        have hi : (∫ σ : Direction, if (1/(n+1:ℝ)) < angle (left z - right z) σ then b (angle (left z - right z) σ) *
            (Real.exp (jump ρ (((1/2:ℝ) • (left z + right z),left z - right z),σ)) - 1) else 0 ∂sphereLaw) = 0 :=
          integral_eq_zero_of_ae ((idle_sphere hb h0.symm hvw).mono fun σ hσ => by simp [hσ])
        change ‖left z - right z‖^γ * (∫ σ : Direction, if (1/(n+1:ℝ)) < angle (left z - right z) σ then b (angle (left z - right z) σ) *
            (Real.exp (jump ρ (((1/2:ℝ) • (left z + right z),left z - right z),σ)) - 1) else 0 ∂sphereLaw) = 0
        rw [hi,mul_zero]
      rw [show truncatedQ γ b ρ (left z) (right z) = fun _ => 0 from funext ht] at h₂
      exact h₂
    · have hgood := good_of_plain hb h0
      obtain ⟨Q,C',h⟩ := kin_good (M := M) hl hg hM hgood R B m hA κ
      refine ⟨_,Q,C',_,h,fun ρ p A' g val hF hfit hv => ⟨fun j => gainB γ b (1/((j:ℝ)+1)) ρ,fun j => ?_,?_⟩⟩
      · refine gain_limit hgood (by positivity) (fun n => ?_) hfit ?_
        · exact (cutAt_smooth ((mol_smooth n hF.steep.jet.1.1).sub (refL_smooth _)) _).continuous.measurable
        · have := seq_conv (K := .boltzmann b) hF.steep
          simpa only [refL,sub_zero] using this
      · filter_upwards [hv,pair_norm_pos] with z hz hk
        have hvw : left z - right z ≠ 0 := by rw [e₂]; exact norm_pos_iff.mp hk
        have := gain_value (fun θ _ => hb.2.1 θ) hvw hz
        rw [max_plain hb.2.1,e₁,e₂] at this
        exact this

end Grow

end Kinetic
end
