module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.GrowFamily

@[expose] public section
noncomputable section
open MeasureTheory Filter Set InformationTheory
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic

namespace Grow

open Unique Weak Graze Tail

/-- Dominated convergence with majorants that converge in the mean. -/
theorem dominated_moving {α : Type*} [MeasurableSpace α] {μ : Measure α} {X Y : ℕ → α → ℝ} {X₀ Y₀ : α → ℝ}
    (hX : ∀ n, AEStronglyMeasurable (X n) μ) (hY : ∀ n, Integrable (Y n) μ) (hY₀ : Integrable Y₀ μ)
    (hb : ∀ n, ∀ᵐ a ∂μ, |X n a| ≤ Y n a) (hb₀ : ∀ᵐ a ∂μ, |X₀ a| ≤ Y₀ a)
    (hl : ∀ᵐ a ∂μ, Tendsto (fun n => X n a) atTop (𝓝 (X₀ a)))
    (hd : Tendsto (fun n => ∫ a, |Y n a - Y₀ a| ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ a, X n a ∂μ) atTop (𝓝 (∫ a, X₀ a ∂μ)) := by
  have hX₀ : AEStronglyMeasurable X₀ μ := aestronglyMeasurable_of_tendsto_ae atTop hX hl
  have iX (n) : Integrable (X n) μ := (hY n).mono' (hX n) (hb n)
  have iX₀ : Integrable X₀ μ := hY₀.mono' hX₀ hb₀
  let W (n : ℕ) (a : α) : ℝ := min |X n a - X₀ a| (2*|Y₀ a|)
  have hW0 (n a) : 0 ≤ W n a := le_min (abs_nonneg _) (by positivity)
  have hWm (n) : AEStronglyMeasurable (W n) μ := ((hX n).sub hX₀).norm.inf (hY₀.abs.const_mul 2).aestronglyMeasurable
  have hWi (n) : Integrable (W n) μ := (hY₀.abs.const_mul 2).mono' (hWm n) (ae_of_all _ fun a => by
    rw [Real.norm_of_nonneg (hW0 n a)]; exact min_le_right _ _)
  have wl : Tendsto (fun n => ∫ a, W n a ∂μ) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (F := W) (f := fun _ => 0) (fun a => 2*|Y₀ a|) hWm
      (hY₀.abs.const_mul 2) (fun n => ae_of_all _ fun a => by rw [Real.norm_of_nonneg (hW0 n a)]; exact min_le_right _ _)
      (hl.mono fun a ha => by
        have h₁ : Tendsto (fun n => |X n a - X₀ a|) atTop (𝓝 0) := by
          have := (ha.sub_const (X₀ a)).abs
          rwa [sub_self,abs_zero] at this
        have h₂ := h₁.min (tendsto_const_nhds (x := 2*|Y₀ a|))
        rwa [min_eq_left (by positivity)] at h₂)
    simpa using this
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hs := wl.add hd
  rw [add_zero] at hs
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hs
  have iD : Integrable (fun a => |Y n a - Y₀ a|) μ := ((hY n).sub hY₀).abs
  rw [← integral_sub (iX n) iX₀,← integral_add (hWi n) iD]
  refine norm_integral_le_of_norm_le ((hWi n).add iD) ?_
  filter_upwards [hb n,hb₀] with a h₁ h₂
  simp only [Pi.add_apply,Real.norm_eq_abs,W]
  have h₃ : 0 ≤ Y₀ a := (abs_nonneg _).trans h₂
  rcases min_choice |X n a - X₀ a| (2*|Y₀ a|) with h|h
  · rw [h]
    linarith [abs_nonneg (Y n a - Y₀ a)]
  · rw [h,abs_of_nonneg h₃]
    have := abs_sub (X n a) (X₀ a)
    linarith [le_abs_self (Y n a - Y₀ a)]

/-- States that converge in the mean with a weight. -/
structure Flow (p : ℕ) (a : ℕ → Vel → ℝ) (a₀ : Vel → ℝ) : Prop where
  meas : ∀ n, Measurable (a n)
  meas₀ : Measurable a₀
  nn : ∀ n v, 0 ≤ a n v
  nn₀ : ∀ v, 0 ≤ a₀ v
  int : ∀ n, Integrable (fun v => lift v^p*a n v)
  int₀ : Integrable (fun v => lift v^p*a₀ v)
  l1 : Tendsto (fun n => ∫ v, |lift v^p*a n v - lift v^p*a₀ v|) atTop (𝓝 0)
  pt : ∀ᵐ v, Tendsto (fun n => a n v) atTop (𝓝 (a₀ v))

variable {γ R B A m Q C : ℝ} {κ q p : ℕ} {K : Dynamics} {M u g : Density}

theorem plain_int {f : Vel → ℝ} (hm : Measurable f) (h0 : ∀ v, 0 ≤ f v) (hi : Integrable fun v => lift v^p*f v) : Integrable f :=
  hi.mono' hm.aestronglyMeasurable (ae_of_all _ fun v => by
    rw [Real.norm_of_nonneg (h0 v)]
    exact le_mul_of_one_le_left (h0 v) (one_le_pow₀ (lift_one v)))

theorem Flow.const (hu : Load m p u) : Flow p (fun _ => u) u :=
  ⟨fun _ => hu.meas,hu.meas,fun _ => hu.nn,hu.nn,fun _ => hu.int,hu.int,by simp,ae_of_all _ fun _ => tendsto_const_nhds⟩

/-- Convergence in the mean and bounded higher moments give convergence with a weight. -/
theorem flow_of_l1 {a : ℕ → Density} {a₀ : Density} (ha : ∀ n, Load m (2*p) (a n)) (ha₀ : Load m (2*p) a₀)
    (h : Tendsto (fun n => ∫ v, |a n v - a₀ v|) atTop (𝓝 0)) (hp : ∀ᵐ v, Tendsto (fun n => a n v) atTop (𝓝 (a₀ v))) :
    Flow p a a₀ := by
  have hj : p ≤ 2*p := by omega
  refine ⟨fun n => (ha n).meas,ha₀.meas,fun n => (ha n).nn,ha₀.nn,fun n => ((ha n).low hj).int,(ha₀.low hj).int,?_,hp⟩
  have h₁ : Tendsto (fun n => Real.sqrt (2*m*∫ v, |a n v - a₀ v|)) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto _).comp (h.const_mul (2*m))
    rwa [mul_zero,Real.sqrt_zero] at this
  refine squeeze_zero (fun n => integral_nonneg fun v => abs_nonneg _) (fun n => ?_) h₁
  refine Real.le_sqrt_of_sq_le ?_
  have hL (v : Vel) (j : ℕ) : 0 ≤ lift v^j := pow_nonneg (lift_pos v).le _
  have i₁ : Integrable fun v => |a n v - a₀ v| := ((ha n).zero.1.sub ha₀.zero.1).abs
  have h₂ := cs_int (((ha n).low hj).int.sub (ha₀.low hj).int).abs ((ha n).int.add ha₀.int) i₁
    (ae_of_all _ fun v => add_nonneg (mul_nonneg (hL v _) ((ha n).nn v)) (mul_nonneg (hL v _) (ha₀.nn v)))
    (ae_of_all _ fun v => abs_nonneg _) (ae_of_all _ fun v => by
      simp only [Pi.sub_apply,Pi.add_apply]
      have h₃ : |a n v - a₀ v| ≤ a n v + a₀ v :=
        abs_le.mpr ⟨by linarith [(ha n).nn v,ha₀.nn v],by linarith [(ha n).nn v,ha₀.nn v]⟩
      have h₄ := mul_le_mul_of_nonneg_left h₃ (mul_nonneg (hL v (2*p)) (abs_nonneg (a n v - a₀ v)))
      have e : |lift v^p*a n v - lift v^p*a₀ v|^2 = lift v^(2*p) * |a n v - a₀ v| * |a n v - a₀ v| := by
        rw [← mul_sub,abs_mul,abs_of_nonneg (hL v p),mul_pow,← pow_mul,mul_comm p 2]
        ring
      rw [e]
      linarith)
  have h₃ : (∫ v, (lift v^(2*p)*a n v + lift v^(2*p)*a₀ v)) ≤ 2*m := by
    rw [integral_add (ha n).int ha₀.int]
    linarith [(ha n).mom,ha₀.mom]
  exact h₂.trans (mul_le_mul_of_nonneg_right h₃ (integral_nonneg fun v => abs_nonneg _))

theorem major_point {s A Q T E x x' y y' u u₀ w w₀ : ℝ} (hs : 0 ≤ s) (hA : 0 ≤ A) (hQ : 0 ≤ Q) (hT : 0 ≤ T) (hE : 0 ≤ E)
    (hw : 0 ≤ w) (hu : 0 ≤ u₀) :
    |Q*(T*(s*(A*x) + s*(A*x')) + E*(u*w)) - Q*(T*(s*(A*y) + s*(A*y')) + E*(u₀*w₀))| ≤
      Q*(T*A*(s * |x-y| + s * |x'-y'|) + E*(|u-u₀| * w + u₀ * |w-w₀|)) := by
  have e : Q*(T*(s*(A*x) + s*(A*x')) + E*(u*w)) - Q*(T*(s*(A*y) + s*(A*y')) + E*(u₀*w₀)) =
      Q*(T*A*(s*(x-y) + s*(x'-y')) + E*((u-u₀)*w + u₀*(w-w₀))) := by ring
  rw [e,abs_mul,abs_of_nonneg hQ]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ ?_)) hQ
  · rw [abs_mul,abs_of_nonneg (mul_nonneg hT hA)]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (le_of_eq ?_)) (mul_nonneg hT hA)
    rw [abs_mul,abs_mul,abs_of_nonneg hs]
  · rw [abs_mul,abs_of_nonneg hE]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (le_of_eq ?_)) hE
    rw [abs_mul,abs_mul,abs_of_nonneg hw,abs_of_nonneg hu]

/-- The distance of a weighted state to its limit. -/
def drift (p : ℕ) (a a₀ : Vel → ℝ) (v : Vel) : ℝ := |lift v^p*a v - lift v^p*a₀ v|

theorem drift_one (p : ℕ) (a a₀ : Vel → ℝ) (v : Vel) : |a v - a₀ v| ≤ drift p a a₀ v := by
  unfold drift
  rw [← mul_sub,abs_mul,abs_of_nonneg (pow_nonneg (lift_pos v).le _)]
  exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (lift_one v))

theorem major_step (hA : 0 ≤ A) (hQ : 0 ≤ Q) {a b a₀ b₀ : Vel → ℝ} (hb : ∀ v, 0 ≤ b v) (ha₀ : ∀ v, 0 ≤ a₀ v) (z : Pair) :
    |Q*major q (fun v => A*a v) a b z - Q*major q (fun v => A*a₀ v) a₀ b₀ z| ≤
      Q*(3^q*A*(sing z.2*drift (9*q) a a₀ (left z) + sing z.2*drift (9*q) a a₀ (right z)) +
        2*2^(9*q)*(drift (9*q) a a₀ (left z)*(lift (right z)^(9*q)*b (right z)) +
          (lift (left z)^(9*q)*a₀ (left z))*drift (9*q) b b₀ (right z))) := by
  have s0 := sing_nn z.2
  have h₁ := major_point (x := a (left z)) (x' := a (right z)) (y := a₀ (left z)) (y' := a₀ (right z))
    (u := lift (left z)^(9*q)*a (left z)) (u₀ := lift (left z)^(9*q)*a₀ (left z))
    (w := lift (right z)^(9*q)*b (right z)) (w₀ := lift (right z)^(9*q)*b₀ (right z)) s0 hA hQ
    (by positivity : (0:ℝ) ≤ 3^q) (by positivity : (0:ℝ) ≤ 2*2^(9*q))
    (mul_nonneg (pow_nonneg (lift_pos _).le _) (hb _)) (mul_nonneg (pow_nonneg (lift_pos _).le _) (ha₀ _))
  refine h₁.trans (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (drift_one _ _ _ _) s0) (mul_le_mul_of_nonneg_left (drift_one _ _ _ _) s0)) (by positivity)) le_rfl) hQ)

theorem major_move (hA : 0 ≤ A) (hQ : 0 ≤ Q) {a b a₀ b₀ : Vel → ℝ} (ham : Measurable a) (ham₀ : Measurable a₀)
    (a0 : ∀ v, 0 ≤ a v) (a₀0 : ∀ v, 0 ≤ a₀ v) (b0 : ∀ v, 0 ≤ b v)
    (ia : Integrable fun v => lift v^(9*q)*a v) (ib : Integrable fun v => lift v^(9*q)*b v)
    (ia₀ : Integrable fun v => lift v^(9*q)*a₀ v) (ib₀ : Integrable fun v => lift v^(9*q)*b₀ v) :
    (∫ z, |Q*major q (fun v => A*a v) a b z - Q*major q (fun v => A*a₀ v) a₀ b₀ z|) ≤
      Q*(3^q*A*(2*((∫ k, sing k)*∫ v, drift (9*q) a a₀ v)) + 2*2^(9*q)*((∫ v, drift (9*q) a a₀ v)*
        ((∫ v, lift v^(9*q)*b₀ v)+∫ v, drift (9*q) b b₀ v) + (∫ v, lift v^(9*q)*a₀ v)*∫ v, drift (9*q) b b₀ v)) := by
  have ida : Integrable (drift (9*q) a a₀) := (ia.sub ia₀).abs
  have idb : Integrable (drift (9*q) b b₀) := (ib.sub ib₀).abs
  obtain ⟨⟨i₁,e₁⟩,i₂,e₂⟩ := sing_one ida
  obtain ⟨i₃,e₃⟩ := two_one ida ib
  obtain ⟨i₄,e₄⟩ := two_one ia₀ idb
  have i₅ : Integrable fun z : Pair => sing z.2*drift (9*q) a a₀ (left z) + sing z.2*drift (9*q) a a₀ (right z) := i₁.add i₂
  have i₆ : Integrable fun z : Pair => drift (9*q) a a₀ (left z)*(lift (right z)^(9*q)*b (right z)) +
      (lift (left z)^(9*q)*a₀ (left z))*drift (9*q) b b₀ (right z) := i₃.add i₄
  have i₇ := ((i₅.const_mul (3^q*A)).add (i₆.const_mul (2*2^(9*q)))).const_mul Q
  have iY := (major_int (q := q) ((plain_int ham a0 ia).const_mul A) ia ib).1.const_mul Q
  have iY₀ := (major_int (q := q) ((plain_int ham₀ a₀0 ia₀).const_mul A) ia₀ ib₀).1.const_mul Q
  refine (integral_mono (iY.sub iY₀).abs i₇ (major_step hA hQ b0 a₀0)).trans ?_
  have h₂ : (∫ z, Q*(3^q*A*(sing z.2*drift (9*q) a a₀ (left z) + sing z.2*drift (9*q) a a₀ (right z)) +
        2*2^(9*q)*(drift (9*q) a a₀ (left z)*(lift (right z)^(9*q)*b (right z)) +
          (lift (left z)^(9*q)*a₀ (left z))*drift (9*q) b b₀ (right z)))) =
      Q*(3^q*A*(2*((∫ k, sing k)*∫ v, drift (9*q) a a₀ v)) + 2*2^(9*q)*((∫ v, drift (9*q) a a₀ v)*(∫ v, lift v^(9*q)*b v) +
        (∫ v, lift v^(9*q)*a₀ v)*∫ v, drift (9*q) b b₀ v)) := by
    rw [integral_const_mul,integral_add (i₅.const_mul (3^q*A)) (i₆.const_mul (2*2^(9*q))),integral_const_mul,integral_const_mul,
      integral_add i₁ i₂,integral_add i₃ i₄,e₁,e₂,e₃,e₄]
    ring
  refine h₂.le.trans ?_
  have h₃ : (∫ v, lift v^(9*q)*b v) ≤ (∫ v, lift v^(9*q)*b₀ v) + ∫ v, drift (9*q) b b₀ v := by
    rw [← integral_add ib₀ idb]
    exact integral_mono ib (ib₀.add idb) fun v => by
      simp only [Pi.add_apply,drift]
      linarith [le_abs_self (lift v^(9*q)*b v - lift v^(9*q)*b₀ v)]
  have h₄ : 0 ≤ ∫ v, drift (9*q) a a₀ v := integral_nonneg fun v => abs_nonneg _
  have h₅ := mul_le_mul_of_nonneg_left h₃ h₄
  have h₆ := mul_le_mul_of_nonneg_left h₅ (by positivity : (0:ℝ) ≤ 2*2^(9*q))
  exact mul_le_mul_of_nonneg_left (by linarith) hQ

/-- The passage to the limit in the terms with the gain. -/
theorem product_limit (hl : -4 ≤ γ) (hg : γ < 0) (hq : 1 ≤ q) (hA : 0 ≤ A) (hQ : 0 ≤ Q) {a b : ℕ → Vel → ℝ} {a₀ b₀ : Vel → ℝ}
    (ha : Flow (9*q) a a₀) (hb : Flow (9*q) b b₀) (bA : ∀ n, ∀ᵐ v, b n v ≤ A) (bA₀ : ∀ᵐ v, b₀ v ≤ A)
    {P : ℕ → Pair → ℝ} {P₀ : Pair → ℝ} (hPm : ∀ n, AEStronglyMeasurable (P n) volume)
    (hP : ∀ n, ∀ᵐ z : Pair, |P n z| ≤ Q*(size z^q*‖z.2‖^(γ+2))) (hP₀ : ∀ᵐ z : Pair, |P₀ z| ≤ Q*(size z^q*‖z.2‖^(γ+2)))
    (hPl : ∀ᵐ z, Tendsto (fun n => P n z) atTop (𝓝 (P₀ z))) :
    Tendsto (fun n => ∫ z, a n (left z)*b n (right z)*P n z) atTop (𝓝 (∫ z, a₀ (left z)*b₀ (right z)*P₀ z)) := by
  have hP₀m : AEStronglyMeasurable P₀ volume := aestronglyMeasurable_of_tendsto_ae atTop hPm hPl
  have key {c d : Vel → ℝ} (hcm : Measurable c) (hdm : Measurable d) (c0 : ∀ v, 0 ≤ c v) (d0 : ∀ v, 0 ≤ d v)
      (ic : Integrable fun v => lift v^(9*q)*c v) (id : Integrable fun v => lift v^(9*q)*d v) (dA : ∀ᵐ v, d v ≤ A)
      {S : Pair → ℝ} (hSm : AEStronglyMeasurable S volume) (hS : ∀ᵐ z : Pair, |S z| ≤ Q*(size z^q*‖z.2‖^(γ+2))) :
      ∀ᵐ z, |c (left z)*d (right z)*S z| ≤ Q*major q (fun v => A*c v) c d z := by
    refine (gain_int hl hg hq (a := fun v => A*c v) (α := c) (β := d) (F := fun z => c (left z)*d (right z))
      (fun v => mul_nonneg hA (c0 v)) c0 d0 ((plain_int hcm c0 ic).const_mul A) ic id hQ
      ((hcm.comp left_meas).mul (hdm.comp right_meas)) hSm (fun z => mul_nonneg (c0 _) (d0 _)) ?_
      (ae_of_all _ fun z _ => le_rfl) hS).1
    filter_upwards [pair_ae dA] with z hz _
    have h₂ := mul_le_mul_of_nonneg_left (show d (right z) ≤ A from hz.2) (c0 (left z))
    have := mul_nonneg hA (c0 (right z))
    linarith
  refine dominated_moving (Y := fun n z => Q*major q (fun v => A*a n v) (a n) (b n) z)
    (Y₀ := fun z => Q*major q (fun v => A*a₀ v) a₀ b₀ z)
    (fun n => (((ha.meas n).comp left_meas).mul ((hb.meas n).comp right_meas)).aestronglyMeasurable.mul (hPm n))
    (fun n => (major_int ((plain_int (ha.meas n) (ha.nn n) (ha.int n)).const_mul A) (ha.int n) (hb.int n)).1.const_mul Q)
    ((major_int ((plain_int ha.meas₀ ha.nn₀ ha.int₀).const_mul A) ha.int₀ hb.int₀).1.const_mul Q)
    (fun n => key (ha.meas n) (hb.meas n) (ha.nn n) (hb.nn n) (ha.int n) (hb.int n) (bA n) (hPm n) (hP n))
    (key ha.meas₀ hb.meas₀ ha.nn₀ hb.nn₀ ha.int₀ hb.int₀ bA₀ hP₀m hP₀) ?_ ?_
  · filter_upwards [pair_ae ha.pt,pair_ae hb.pt,hPl] with z h₁ h₂ h₃
    exact (h₁.1.mul h₂.2).mul h₃
  -- the majorants converge in the mean
  have h₁ := ((ha.l1.const_mul (∫ k, sing k)).const_mul 2).const_mul (3^q*A)
  have h₂ := ((ha.l1.mul (hb.l1.const_add (∫ v, lift v^(9*q)*b₀ v))).add (hb.l1.const_mul (∫ v, lift v^(9*q)*a₀ v))).const_mul (2*2^(9*q))
  have h₃ := (h₁.add h₂).const_mul Q
  have e : Q*(3^q*A*(2*((∫ k, sing k)*0)) + 2*2^(9*q)*(0*((∫ v, lift v^(9*q)*b₀ v)+0) + (∫ v, lift v^(9*q)*a₀ v)*0)) = 0 := by ring
  rw [e] at h₃
  exact squeeze_zero (fun n => integral_nonneg fun z => abs_nonneg _) (fun n => major_move hA hQ (ha.meas n) ha.meas₀
    (ha.nn n) ha.nn₀ (hb.nn n) (ha.int n) (hb.int n) ha.int₀ hb.int₀) h₃

/-- The relative entropy when the logarithm of the comparison state grows like a power. -/
theorem gap_log {n j : ℕ} {S : ℝ} (hj : j ≤ n) (hu : Load m n u) (hi : EntropyFinite u) (hg : Held A m n g)
    (hS : ∀ᵐ v, |Real.log (g v)| ≤ S*lift v^j) :
    Integrable (fun v => g v * klFun (u v/g v)) ∧ Integrable (fun v => Real.log (g v)*u v) ∧
    gap u g = entropy u - (∫ v, Real.log (g v)*u v) - mass u + mass g := by
  have i₀ := hu.zero.1
  have ig := hg.load.zero.1
  have i₁ : Integrable (fun v => Real.log (g v)*u v) := by
    refine ((hu.low hj).int.const_mul S).mono' ((Real.measurable_log.comp hg.meas).mul hu.meas).aestronglyMeasurable
      (hS.mono fun v hv => ?_)
    rw [norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg (hu.nn v)]
    exact (mul_le_mul_of_nonneg_right hv (hu.nn v)).trans (le_of_eq (by ring))
  have hpt (v : Vel) : g v * klFun (u v/g v) = ((u v * Real.log (u v) - Real.log (g v)*u v) - u v) + g v := by
    rw [scaled_kl (hg.pos v) (hu.nn v)]
    ring
  have j₁ : Integrable (fun v => u v * Real.log (u v) - Real.log (g v)*u v) := hi.sub i₁
  have j₂ : Integrable (fun v => (u v * Real.log (u v) - Real.log (g v)*u v) - u v) := j₁.sub i₀
  refine ⟨by simp_rw [hpt]; exact j₂.add ig,i₁,?_⟩
  unfold Unique.gap
  simp_rw [hpt]
  rw [integral_add j₂ ig,integral_sub j₁ i₀,integral_sub hi i₁]
  rfl

/-- Test exponents whose states and gains converge to the comparison state and its values. -/
structure Close (K : Dynamics) (M : Density) (R B A m : ℝ) (κ : ℕ) (P : ℕ → Density → Pair → ℝ) (S : ℝ) (g : Density)
    (val : Pair → ℝ) (φ : ℕ → Density) : Prop where
  soft : ∀ n, Soft K M R B A m κ (φ n)
  held : Held A m (18*(2*κ+2)) g
  pt : ∀ᵐ v, Tendsto (fun n => tilt M (φ n) v) atTop (𝓝 (g v))
  l1 : Tendsto (fun n => ∫ v, |tilt M (φ n) v - g v|) atTop (𝓝 0)
  gain : ∃ Pj : ℕ → Pair → ℝ, (∀ j, ∀ᵐ z, Tendsto (fun n => P j (φ n) z) atTop (𝓝 (Pj j z))) ∧
    ∀ᵐ z, Tendsto (fun j => Pj j z) atTop (𝓝 (val z))
  grow : ∀ n v, |Real.log (tilt M (φ n) v)| ≤ S*lift v^(κ+2)

variable {P : ℕ → Density → Pair → ℝ} {e : ℕ → ℝ} {S : ℝ} {val : Pair → ℝ} {φ : ℕ → Density}

theorem Close.log (h : Close K M R B A m κ P S g val φ) :
    (∀ᵐ v, Tendsto (fun n => Real.log (tilt M (φ n) v)) atTop (𝓝 (Real.log (g v)))) ∧
    ∀ᵐ v, |Real.log (g v)| ≤ S*lift v^(κ+2) := by
  have h₁ : ∀ᵐ v, Tendsto (fun n => Real.log (tilt M (φ n) v)) atTop (𝓝 (Real.log (g v))) :=
    h.pt.mono fun v hv => (Real.continuousAt_log (h.held.pos v).ne').tendsto.comp hv
  exact ⟨h₁,h₁.mono fun v hv => le_of_tendsto' hv.abs fun n => h.grow n v⟩

/-- The relative entropies converge. -/
theorem Close.gaps (h : Close K M R B A m κ P S g val φ) (hu : Load m (18*(2*κ+2)) u) (hi : EntropyFinite u) :
    Tendsto (fun n => gap u (tilt M (φ n))) atTop (𝓝 (gap u g)) := by
  have hj : κ+2 ≤ 18*(2*κ+2) := by omega
  obtain ⟨l₁,l₂⟩ := h.log
  have hn (n) := (gap_log hj hu hi (h.soft n).held (ae_of_all _ (h.grow n))).2.2
  rw [(gap_log hj hu hi h.held l₂).2.2]
  simp only [hn]
  have c₁ : Tendsto (fun n => ∫ v, Real.log (tilt M (φ n) v)*u v) atTop (𝓝 (∫ v, Real.log (g v)*u v)) := by
    refine tendsto_integral_of_dominated_convergence (fun v => S*(lift v^(κ+2)*u v))
      (fun n => ((Real.measurable_log.comp (h.soft n).held.meas).mul hu.meas).aestronglyMeasurable) ((hu.low hj).int.const_mul S)
      (fun n => ae_of_all _ fun v => ?_) (l₁.mono fun v hv => hv.mul_const _)
    rw [norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg (hu.nn v)]
    exact (mul_le_mul_of_nonneg_right (h.grow n v) (hu.nn v)).trans (le_of_eq (by ring))
  have c₂ : Tendsto (fun n => mass (tilt M (φ n))) atTop (𝓝 (mass g)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) h.l1
    have i₁ := (h.soft n).held.load.zero.1
    have i₂ := h.held.load.zero.1
    unfold mass
    rw [← integral_sub i₁ i₂]
    exact norm_integral_le_integral_norm _
  exact (((tendsto_const_nhds.sub c₁).sub tendsto_const_nhds).add c₂)

/-- The limits of the gains. -/
theorem Kin.values (h : Kin γ K M R B A m κ P Q C e) (hC : Close K M R B A m κ P S g val φ) : ∃ Pj : ℕ → Pair → ℝ,
    (∀ j, ∀ᵐ z, Tendsto (fun n => P j (φ n) z) atTop (𝓝 (Pj j z))) ∧
    (∀ j, ∀ᵐ z : Pair, |Pj j z| ≤ Q*(size z^(2*κ+2)*‖z.2‖^(γ+2))) ∧ (∀ j, AEStronglyMeasurable (Pj j) volume) ∧
    (∀ᵐ z, Tendsto (fun j => Pj j z) atTop (𝓝 (val z))) ∧
    (∀ᵐ z : Pair, |val z| ≤ Q*(size z^(2*κ+2)*‖z.2‖^(γ+2))) := by
  obtain ⟨Pj,h₁,h₂⟩ := hC.gain
  have h₃ (j) : ∀ᵐ z : Pair, |Pj j z| ≤ Q*(size z^(2*κ+2)*‖z.2‖^(γ+2)) := by
    filter_upwards [h₁ j,pair_norm_pos] with z hz hk
    exact le_of_tendsto' hz.abs fun n => h.bound j _ (hC.soft n) z hk
  refine ⟨Pj,h₁,h₃,fun j => aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => (h.meas j _ (hC.soft n)).aestronglyMeasurable) (h₁ j),h₂,?_⟩
  filter_upwards [h₂,ae_all_iff.mpr h₃] with z a b
  exact le_of_tendsto' a.abs b

theorem Close.flow (hC : Close K M R B A m κ P S g val φ) : Flow (9*(2*κ+2)) (fun n => tilt M (φ n)) g := by
  have e : 2*(9*(2*κ+2)) = 18*(2*κ+2) := by ring
  exact flow_of_l1 (m := m) (fun n => by rw [e]; exact (hC.soft n).held.load) (by rw [e]; exact hC.held.load) hC.l1 hC.pt

/-- The comparison state has no gain in the mean. -/
theorem Kin.mean_zero (h : Kin γ K M R B A m κ P Q C e) (hl : -4 ≤ γ) (hg : γ < 0) (hA : 0 < A)
    (hC : Close K M R B A m κ P S g val φ) : (∫ z, g (left z)*g (right z)*val z) = 0 := by
  obtain ⟨Pj,l₁,l₂,l₃,l₄,l₅⟩ := h.values hC
  have hf := hC.flow
  have hf₀ : Flow (9*(2*κ+2)) (fun _ => g) g := Flow.const (hC.held.load.low (by omega))
  have s₁ (j : ℕ) : (∫ z, g (left z)*g (right z)*Pj j z) = 0 := by
    have := product_limit hl hg (by omega) hA.le h.Qnn hf hf (fun n => (hC.soft n).held.le) hC.held.le
      (fun n => (h.meas j _ (hC.soft n)).aestronglyMeasurable)
      (fun n => pair_norm_pos.mono fun z hz => h.bound j _ (hC.soft n) z hz) (l₂ j) (l₁ j)
    have e (n : ℕ) : (∫ z, tilt M (φ n) (left z)*tilt M (φ n) (right z)*P j (φ n) z) = 0 := h.mean j _ (hC.soft n)
    simp only [e] at this
    exact tendsto_nhds_unique this tendsto_const_nhds
  have := product_limit hl hg (by omega) hA.le h.Qnn hf₀ hf₀ (fun _ => hC.held.le) hC.held.le l₃ l₂ l₅ l₄
  simp only [s₁] at this
  exact tendsto_nhds_unique this tendsto_const_nhds

/-- The estimate at one time after the passage to the limit. -/
theorem Kin.fixed (h : Kin γ K M R B A m κ P Q C e) (hl : -4 ≤ γ) (hg : γ < 0) (hA : 0 < A) (hm : 0 ≤ m) :
    ∃ C', 0 ≤ C' ∧ ∀ S : ℝ, ∃ U : ℝ, 0 ≤ U ∧ ∀ g val φ u, Close K M R B A m κ P S g val φ → Load m (18*(2*κ+2)) u →
      EntropyFinite u → prodD γ K u < ⊤ →
      (∀ n, -(prodD γ K u).toReal - pairing γ K (φ n) u ≤ U + C'*entropy u) ∧
      ∀ ε > 0, ∀ᶠ n in atTop, -(prodD γ K u).toReal - pairing γ K (φ n) u ≤
        (∫ z, u (left z)*g (right z)*val z) + C'*gap u g + ε := by
  obtain ⟨C',hC',hpt⟩ := h.pointed hl hg hA hm
  have hj : κ+2 ≤ 18*(2*κ+2) := by omega
  refine ⟨C',hC',fun S => ?_⟩
  let V := 3^(2*κ+2)*(2*((∫ k, sing k)*(A*m))) + 2*2^(9*(2*κ+2))*(m*m)
  have hV : 0 ≤ V := by have h0 : 0 ≤ ∫ k, sing k := integral_nonneg fun k => sing_nn k; positivity
  have he := h.enn 0
  have hQ := h.Qnn
  have hCn := h.Cnn
  refine ⟨Q*V + C'*(|S| * m+m) + C*(e 0*(2^(2*κ+2)*m^2)),by positivity,fun g val φ u hC hu hi hD => ⟨fun n => ?_,fun ε hε => ?_⟩⟩
  · -- the uniform bound
    have hs := hC.soft n
    obtain ⟨k₁,k₂,k₃⟩ := gap_log hj hu hi hs.held (ae_of_all _ (hC.grow n))
    have h₁ := hpt 0 (φ n) u hs hu hD k₁
    have h9 : 9*(2*κ+2) ≤ 18*(2*κ+2) := by omega
    have hu₉ := hu.low h9
    have hg₉ := hs.held.load.low h9
    have h₂ := (gain_int hl hg (q := 2*κ+2) (by omega) (a := fun v => A*u v) (α := u) (β := tilt M (φ n)) (F := Unique.cross u (tilt M (φ n)))
      (fun v => mul_nonneg hA.le (hu.nn v)) hu.nn hg₉.nn (hu.zero.1.const_mul A) hu₉.int hg₉.int hQ
      (cross_meas hu.meas hs.held.meas) (h.meas 0 _ hs).aestronglyMeasurable (fun z => mul_nonneg (hu.nn _) (hg₉.nn _)) (by
        filter_upwards [pair_ae hs.held.le] with z hz _
        have h₂ := mul_le_mul_of_nonneg_left (show tilt M (φ n) (right z) ≤ A from hz.2) (hu.nn (left z))
        have := mul_nonneg hA.le (hu.nn (right z))
        change u (left z)*tilt M (φ n) (right z) ≤ _
        linarith) (ae_of_all _ fun z _ => le_rfl) (pair_norm_pos.mono fun z hz => h.bound 0 _ hs z hz)).2.2
    have h₃ : (∫ z, major (2*κ+2) (fun v => A*u v) u (tilt M (φ n)) z) ≤ V := by
      rw [(major_int (hu.zero.1.const_mul A) hu₉.int hg₉.int).2,integral_const_mul]
      have a₁ := mul_le_mul_of_nonneg_left hu.zero.2 hA.le
      have a₂ := mul_le_mul hu₉.mom hg₉.mom (integral_nonneg fun v => mul_nonneg (pow_nonneg (lift_pos v).le _) (hg₉.nn v)) hm
      have a₃ : 0 ≤ ∫ k, sing k := integral_nonneg fun k => sing_nn k
      have a₄ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left a₁ a₃) (by positivity : (0:ℝ) ≤ 3^(2*κ+2)*2)
      have a₅ := mul_le_mul_of_nonneg_left a₂ (by positivity : (0:ℝ) ≤ 2*2^(9*(2*κ+2)))
      simp only [V]
      linarith
    have h₄ := (le_abs_self _).trans (h₂.trans (mul_le_mul_of_nonneg_left h₃ hQ))
    have h₅ : gap u (tilt M (φ n)) ≤ entropy u + (|S| * m+m) := by
      rw [k₃]
      have b₁ : |∫ v, Real.log (tilt M (φ n) v)*u v| ≤ |S| * m := by
        have := norm_integral_le_of_norm_le (f := fun v => Real.log (tilt M (φ n) v)*u v) ((hu.low hj).int.const_mul |S|)
          (ae_of_all _ fun v => by
            rw [norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg (hu.nn v)]
            have hL : 0 ≤ lift v^(κ+2) := pow_nonneg (lift_pos v).le _
            have := (hC.grow n v).trans (mul_le_mul_of_nonneg_right (le_abs_self S) hL)
            exact (mul_le_mul_of_nonneg_right this (hu.nn v)).trans (le_of_eq (by ring)))
        rw [integral_const_mul,Real.norm_eq_abs] at this
        exact this.trans (mul_le_mul_of_nonneg_left (hu.low hj).mom (abs_nonneg _))
      have b₂ : 0 ≤ mass u := integral_nonneg hu.nn
      have b₃ : mass (tilt M (φ n)) ≤ m := hs.held.load.zero.2
      have := (abs_le.mp b₁).1
      linarith
    have h₆ := mul_le_mul_of_nonneg_left h₅ hC'
    linarith
  · -- the limit
    obtain ⟨Pj,l₁,l₂,l₃,l₄,l₅⟩ := h.values hC
    have hf := hC.flow
    have hf₀ : Flow (9*(2*κ+2)) (fun _ => g) g := Flow.const (hC.held.load.low (by omega))
    have hfu : Flow (9*(2*κ+2)) (fun _ => u) u := Flow.const (hu.low (by omega))
    have c₁ (j : ℕ) := product_limit hl hg (by omega) hA.le h.Qnn hfu hf (fun n => (hC.soft n).held.le) hC.held.le
      (fun n => (h.meas j _ (hC.soft n)).aestronglyMeasurable)
      (fun n => pair_norm_pos.mono fun z hz => h.bound j _ (hC.soft n) z hz) (l₂ j) (l₁ j)
    have c₂ := product_limit hl hg (by omega) hA.le h.Qnn hfu hf₀ (fun _ => hC.held.le) hC.held.le l₃ l₂ l₅ l₄
    have c₃ : Tendsto (fun j => C*(e j*(2^(2*κ+2)*m^2))) atTop (𝓝 0) := by
      simpa using (h.small.mul_const (2^(2*κ+2)*m^2)).const_mul C
    obtain ⟨j,hj₁,hj₂⟩ := ((c₂.eventually (gt_mem_nhds (show (∫ z, u (left z)*g (right z)*val z) <
      (∫ z, u (left z)*g (right z)*val z) + ε/3 by linarith))).and
      (c₃.eventually (gt_mem_nhds (show 0 < ε/3 by positivity)))).exists
    have c₄ := (c₁ j).add ((hC.gaps hu hi).const_mul C')
    filter_upwards [c₄.eventually (gt_mem_nhds (show _ < (∫ z, u (left z)*g (right z)*Pj j z) + C'*gap u g + ε/3 by linarith))] with n hn
    have hs := hC.soft n
    have := hpt j (φ n) u hs hu hD (gap_log hj hu hi hs.held (ae_of_all _ (hC.grow n))).1
    change _ ≤ (∫ z, u (left z)*tilt M (φ n) (right z)*P j (φ n) z) + _ + _ at this
    linarith

end Grow

end Kinetic
end
