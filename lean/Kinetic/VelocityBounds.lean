module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model
public import Kinetic.Smoothing

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

/-- Smooth, with value, derivative and Lipschitz constant of the derivative bounded by `M`. -/
private structure VB {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : ℝ) (f : E → ℝ) : Prop where
  nn : 0 ≤ M
  cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f
  val : ∀ v, |f v| ≤ M
  der : ∀ v, ‖fderiv ℝ f v‖ ≤ M
  lip : ∀ v w, ‖fderiv ℝ f v - fderiv ℝ f w‖ ≤ M * ‖v - w‖

private lemma vb_diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : ℝ} {f : E → ℝ} (h : VB M f) : Differentiable ℝ f :=
  h.cd.differentiable (by simp)

private lemma vb_lipf {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : ℝ} {f : E → ℝ} (h : VB M f) (v w : E) : |f v - f w| ≤ M * ‖v - w‖ := by
  have h1 := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := f) (C := M)
    (s := (Set.univ : Set E)) (x := w) (y := v)
    (fun z _ => vb_diff h z) (fun z _ => h.der z) convex_univ (Set.mem_univ w) (Set.mem_univ v)
  rwa [Real.norm_eq_abs] at h1

private lemma nsm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a A B : ℝ} {L : E →L[ℝ] ℝ} (hA : 0 ≤ A) (ha : |a| ≤ A) (hL : ‖L‖ ≤ B) :
    ‖a • L‖ ≤ A * B := by
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul ha hL (norm_nonneg _) hA

private lemma vb_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : ℝ) :
    VB |c| (fun _ : E => c) := by
  have hD : ∀ v : E, fderiv ℝ (fun _ : E => c) v = 0 := fun v =>
    (hasFDerivAt_const c v).fderiv
  refine ⟨abs_nonneg c, contDiff_const, fun _ => le_refl _, ?_, ?_⟩
  · intro v
    rw [hD v, norm_zero]
    exact abs_nonneg c
  · intro v w
    rw [hD v, hD w, sub_self, norm_zero]
    exact mul_nonneg (abs_nonneg c) (norm_nonneg _)

private lemma vb_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : ℝ} {f g : E → ℝ} (hf : VB A f) (hg : VB B g) :
    VB (4 * (A * B)) (fun v => f v * g v) := by
  have hA := hf.nn
  have hB := hg.nn
  have hAB : 0 ≤ A * B := mul_nonneg hA hB
  have hD : ∀ v, fderiv ℝ (fun v => f v * g v) v
      = f v • fderiv ℝ g v + g v • fderiv ℝ f v := by
    intro v
    have h := (vb_diff hf v).hasFDerivAt.mul (vb_diff hg v).hasFDerivAt
    exact h.fderiv
  refine ⟨by linarith, hf.cd.mul hg.cd, ?_, ?_, ?_⟩
  · intro v
    have h : |f v * g v| ≤ A * B := by
      rw [abs_mul]
      exact mul_le_mul (hf.val v) (hg.val v) (abs_nonneg _) hA
    show |f v * g v| ≤ 4 * (A * B)
    linarith
  · intro v
    rw [hD v]
    have h1 := nsm_le hA (hf.val v) (hg.der v)
    have h2 := nsm_le hB (hg.val v) (hf.der v)
    have h3 := norm_add_le (f v • fderiv ℝ g v) (g v • fderiv ℝ f v)
    have h4 : B * A = A * B := mul_comm B A
    linarith
  · intro v w
    rw [hD v, hD w]
    have e : f v • fderiv ℝ g v + g v • fderiv ℝ f v
          - (f w • fderiv ℝ g w + g w • fderiv ℝ f w)
        = (f v • (fderiv ℝ g v - fderiv ℝ g w) + (f v - f w) • fderiv ℝ g w)
          + (g v • (fderiv ℝ f v - fderiv ℝ f w) + (g v - g w) • fderiv ℝ f w) := by
      simp only [smul_sub, sub_smul]
      abel
    rw [e]
    have hd : 0 ≤ ‖v - w‖ := norm_nonneg _
    have t1 := nsm_le hA (hf.val v) (hg.lip v w)
    have t2 := nsm_le (mul_nonneg hA hd) (vb_lipf hf v w) (hg.der w)
    have t3 := nsm_le hB (hg.val v) (hf.lip v w)
    have t4 := nsm_le (mul_nonneg hB hd) (vb_lipf hg v w) (hf.der w)
    have s1 := norm_add_le
      (f v • (fderiv ℝ g v - fderiv ℝ g w) + (f v - f w) • fderiv ℝ g w)
      (g v • (fderiv ℝ f v - fderiv ℝ f w) + (g v - g w) • fderiv ℝ f w)
    have s2 := norm_add_le (f v • (fderiv ℝ g v - fderiv ℝ g w)) ((f v - f w) • fderiv ℝ g w)
    have s3 := norm_add_le (g v • (fderiv ℝ f v - fderiv ℝ f w)) ((g v - g w) • fderiv ℝ f w)
    have r : A * (B * ‖v - w‖) + A * ‖v - w‖ * B + (B * (A * ‖v - w‖) + B * ‖v - w‖ * A)
        = 4 * (A * B) * ‖v - w‖ := by ring
    rw [← r]
    exact s1.trans (add_le_add (s2.trans (add_le_add t1 t2)) (s3.trans (add_le_add t3 t4)))

private lemma vb_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {M : ℝ} {f : F → ℝ} (hf : VB M f)
    (L : E →L[ℝ] F) (c : F) (hL : ‖L‖ ≤ 1) : VB M (fun v => f (L v + c)) := by
  have hD : ∀ v, fderiv ℝ (fun v => f (L v + c)) v = (fderiv ℝ f (L v + c)).comp L := by
    intro v
    have h1 : HasFDerivAt (fun v => L v + c) L v := L.hasFDerivAt.add_const c
    have h2 : HasFDerivAt f (fderiv ℝ f (L v + c)) ((fun v => L v + c) v) :=
      (vb_diff hf (L v + c)).hasFDerivAt
    have h3 := HasFDerivAt.comp v h2 h1
    exact h3.fderiv
  have hc : ∀ (T : F →L[ℝ] ℝ) (K : ℝ), ‖T‖ ≤ K → ‖T.comp L‖ ≤ K := by
    intro T K hT
    calc ‖T.comp L‖ ≤ ‖T‖ * ‖L‖ := ContinuousLinearMap.opNorm_comp_le T L
      _ ≤ ‖T‖ * 1 := mul_le_mul_of_nonneg_left hL (norm_nonneg _)
      _ = ‖T‖ := mul_one _
      _ ≤ K := hT
  refine ⟨hf.nn, ?_, fun v => hf.val _, ?_, ?_⟩
  · have hin : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun v => L v + c) :=
      L.contDiff.add contDiff_const
    exact hf.cd.comp hin
  · intro v
    rw [hD v]
    exact hc _ _ (hf.der _)
  · intro v w
    rw [hD v, hD w]
    have e : (fderiv ℝ f (L v + c)).comp L - (fderiv ℝ f (L w + c)).comp L
        = (fderiv ℝ f (L v + c) - fderiv ℝ f (L w + c)).comp L := by
      ext y
      rfl
    rw [e]
    refine hc _ _ ((hf.lip _ _).trans ?_)
    have e2 : L v + c - (L w + c) = L (v - w) := by
      rw [map_sub]
      abel
    rw [e2]
    refine mul_le_mul_of_nonneg_left ?_ hf.nn
    calc ‖L (v - w)‖ ≤ ‖L‖ * ‖v - w‖ := L.le_opNorm _
      _ ≤ 1 * ‖v - w‖ := mul_le_mul_of_nonneg_right hL (norm_nonneg _)
      _ = ‖v - w‖ := one_mul _

private lemma vb_compact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    (h1 : HasCompactSupport f) (h2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) :
    ∃ M, VB M f := by
  obtain ⟨F, hF⟩ : ∃ F : SchwartzMap E ℝ, (F : E → ℝ) = f := ⟨h1.toSchwartzMap h2, rfl⟩
  obtain ⟨F1, hF1⟩ : ∃ F1 : SchwartzMap E (E →L[ℝ] ℝ), (F1 : E → (E →L[ℝ] ℝ)) = fderiv ℝ f :=
    ⟨SchwartzMap.fderivCLM ℝ E ℝ F, by
      funext v
      rw [SchwartzMap.fderivCLM_apply, hF]⟩
  obtain ⟨F2, hF2⟩ : ∃ F2 : SchwartzMap E (E →L[ℝ] (E →L[ℝ] ℝ)),
      (F2 : E → (E →L[ℝ] (E →L[ℝ] ℝ))) = fderiv ℝ (fderiv ℝ f) :=
    ⟨SchwartzMap.fderivCLM ℝ E (E →L[ℝ] ℝ) F1, by
      funext v
      rw [SchwartzMap.fderivCLM_apply, hF1]⟩
  obtain ⟨a0, b0⟩ : ∃ a, ∀ v, ‖f v‖ ≤ a :=
    ⟨_, fun v => by
      have h := F.norm_le_seminorm ℝ v
      rw [hF] at h
      exact h⟩
  obtain ⟨a1, b1⟩ : ∃ a, ∀ v, ‖fderiv ℝ f v‖ ≤ a :=
    ⟨_, fun v => by
      have h := F1.norm_le_seminorm ℝ v
      rw [hF1] at h
      exact h⟩
  obtain ⟨a2, b2⟩ : ∃ a, ∀ v, ‖fderiv ℝ (fderiv ℝ f) v‖ ≤ a :=
    ⟨_, fun v => by
      have h := F2.norm_le_seminorm ℝ v
      rw [hF2] at h
      exact h⟩
  have hdiff : Differentiable ℝ (fderiv ℝ f) := by
    rw [← hF1]
    exact F1.differentiable
  have n0 : 0 ≤ a0 := (norm_nonneg _).trans (b0 0)
  have n1 : 0 ≤ a1 := (norm_nonneg _).trans (b1 0)
  have n2 : 0 ≤ a2 := by
    first
      | exact le_trans (ContinuousLinearMap.opNorm_nonneg (fderiv ℝ (fderiv ℝ f) 0)) (b2 0)
      | exact le_trans (norm_nonneg (fderiv ℝ (fderiv ℝ f) 0)) (b2 0)
  refine ⟨a0 + a1 + a2, by linarith, h2, ?_, ?_, ?_⟩
  · intro v
    have h := b0 v
    rw [Real.norm_eq_abs] at h
    linarith
  · intro v
    have h := b1 v
    linarith
  · intro v w
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fderiv ℝ f) (C := a2)
      (s := (Set.univ : Set E)) (x := w) (y := v)
      (fun z _ => hdiff z) (fun z _ => b2 z) convex_univ (Set.mem_univ w) (Set.mem_univ v)
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

private lemma vb_oneD {h d e : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h)
    (h1 : ∀ s, HasDerivAt h (d s) s) (h2 : ∀ s, HasDerivAt d (e s) s)
    (bh : ∀ s, |h s| ≤ M) (bd : ∀ s, |d s| ≤ M) (be : ∀ s, |e s| ≤ M) : VB M h := by
  have hD : ∀ s y, fderiv ℝ h s y = y * d s := by
    intro s y
    rw [fderiv_eq_smul_deriv, (h1 s).deriv, smul_eq_mul]
  refine ⟨hM, hc, bh, ?_, ?_⟩
  · intro s
    refine ContinuousLinearMap.opNorm_le_bound _ hM (fun y => ?_)
    rw [hD s y, norm_mul, mul_comm M ‖y‖]
    exact mul_le_mul_of_nonneg_left (bd s) (norm_nonneg y)
  · intro v w
    have hl : ‖d v - d w‖ ≤ M * ‖v - w‖ :=
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := d) (f' := e) (C := M)
        (s := (Set.univ : Set ℝ)) (x := w) (y := v)
        (fun z _ => (h2 z).hasDerivWithinAt) (fun z _ => be z) convex_univ
        (Set.mem_univ w) (Set.mem_univ v)
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hM (norm_nonneg _)) (fun y => ?_)
    have ey : (fderiv ℝ h v - fderiv ℝ h w) y = y * (d v - d w) := by
      change fderiv ℝ h v y - fderiv ℝ h w y = _
      rw [hD v y, hD w y, mul_sub]
    rw [ey, norm_mul, mul_comm (M * ‖v - w‖) ‖y‖]
    exact mul_le_mul_of_nonneg_left hl (norm_nonneg y)

private lemma gauss_alg {a s P : ℝ} (ha : 0 < a) (hP : 0 ≤ P) (hP1 : P ≤ 1)
    (hq : P * (a * s ^ 2) ≤ 1) :
    |P * (-a * (2 * s))| ≤ 6 * a + 2 ∧
      |P * (-a * (2 * s)) * (-a * (2 * s)) + P * (-a * 2)| ≤ 6 * a + 2 := by
  have p1 : 0 ≤ P * (a * (s - 1) ^ 2) := by positivity
  have p2 : 0 ≤ P * (a * (s + 1) ^ 2) := by positivity
  have p3 : P * a ≤ a := by nlinarith
  have p4 : 0 ≤ P * a := by positivity
  have p5 : 0 ≤ a * (P * (a * s ^ 2)) := by positivity
  have p6 : a * (P * (a * s ^ 2)) ≤ a * 1 := mul_le_mul_of_nonneg_left hq ha.le
  have q1 : P * (a * (s - 1) ^ 2) = P * (a * s ^ 2) + P * (-a * (2 * s)) + P * a := by ring
  have q2 : P * (a * (s + 1) ^ 2) = P * (a * s ^ 2) - P * (-a * (2 * s)) + P * a := by ring
  have q3 : P * (-a * (2 * s)) * (-a * (2 * s)) + P * (-a * 2)
      = 4 * (a * (P * (a * s ^ 2))) - 2 * (P * a) := by ring
  constructor
  · rw [abs_le]
    constructor <;> linarith
  · rw [q3, abs_le]
    constructor <;> linarith

private lemma vb_gauss1 {a : ℝ} (ha : 0 < a) :
    VB (6 * a + 2) (fun s : ℝ => Real.exp (-a * s ^ 2)) := by
  have h0 : ∀ s : ℝ, HasDerivAt (fun x : ℝ => -a * x ^ 2) (-a * (2 * s)) s := by
    intro s
    exact ((hasDerivAt_pow 2 s).const_mul (-a)).congr_deriv (by norm_num)
  have h1 : ∀ s : ℝ, HasDerivAt (fun x : ℝ => Real.exp (-a * x ^ 2))
      (Real.exp (-a * s ^ 2) * (-a * (2 * s))) s := fun s => (h0 s).exp
  have hl : ∀ s : ℝ, HasDerivAt (fun x : ℝ => -a * (2 * x)) (-a * 2) s := by
    intro s
    exact (((hasDerivAt_id' s).const_mul 2).const_mul (-a)).congr_deriv (by ring)
  have h2 : ∀ s : ℝ, HasDerivAt (fun x : ℝ => Real.exp (-a * x ^ 2) * (-a * (2 * x)))
      (Real.exp (-a * s ^ 2) * (-a * (2 * s)) * (-a * (2 * s))
        + Real.exp (-a * s ^ 2) * (-a * 2)) s := by
    intro s
    have h := (h1 s).mul (hl s)
    exact h
  have hP : ∀ s : ℝ, 0 ≤ Real.exp (-a * s ^ 2) := fun s => (Real.exp_pos _).le
  have hP1 : ∀ s : ℝ, Real.exp (-a * s ^ 2) ≤ 1 := by
    intro s
    rw [Real.exp_le_one_iff]
    have : 0 ≤ a * s ^ 2 := by positivity
    linarith
  have hq : ∀ s : ℝ, Real.exp (-a * s ^ 2) * (a * s ^ 2) ≤ 1 := by
    intro s
    have hx : a * s ^ 2 ≤ Real.exp (a * s ^ 2) := by
      have := Real.add_one_le_exp (a * s ^ 2)
      linarith
    calc Real.exp (-a * s ^ 2) * (a * s ^ 2)
        ≤ Real.exp (-a * s ^ 2) * Real.exp (a * s ^ 2) :=
          mul_le_mul_of_nonneg_left hx (hP s)
      _ = 1 := by
          rw [← Real.exp_add, show -a * s ^ 2 + a * s ^ 2 = 0 by ring, Real.exp_zero]
  refine vb_oneD (by linarith) (by fun_prop) h1 h2 ?_ ?_ ?_
  · intro s
    show |Real.exp (-a * s ^ 2)| ≤ 6 * a + 2
    rw [abs_of_nonneg (hP s)]
    have := hP1 s
    linarith
  · intro s
    exact (gauss_alg ha (hP s) (hP1 s) (hq s)).1
  · intro s
    exact (gauss_alg ha (hP s) (hP1 s) (hq s)).2

private lemma vb_coord {a : ℝ} (ha : 0 < a) (x : Vel) (i : Fin 3) :
    VB (6 * a + 2) (fun v : Vel => Real.exp (-a * (x i - v i) ^ 2)) := by
  have hn : ‖-(EuclideanSpace.proj i : Vel →L[ℝ] ℝ)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun v => ?_)
    change ‖-(v i)‖ ≤ 1 * ‖v‖
    rw [norm_neg, one_mul]
    exact PiLp.norm_apply_le v i
  have h := vb_comp (vb_gauss1 ha) (-(EuclideanSpace.proj i : Vel →L[ℝ] ℝ)) (x i) hn
  have e : (fun v : Vel => Real.exp (-a * (x i - v i) ^ 2))
      = fun v : Vel => (fun s : ℝ => Real.exp (-a * s ^ 2))
          ((-(EuclideanSpace.proj i : Vel →L[ℝ] ℝ)) v + x i) := by
    funext v
    change Real.exp (-a * (x i - v i) ^ 2) = Real.exp (-a * (-(v i) + x i) ^ 2)
    have h3 : x i - v i = -(v i) + x i := by ring
    rw [h3]
  rw [e]
  exact h

private lemma vb_gVel {δ : ℝ} (hd : 0 < δ) (x : Vel) :
    ∃ M, VB M (fun v => gVel δ (x - v)) := by
  obtain ⟨a, hae⟩ : ∃ a : ℝ, a = 1 / (2 * δ ^ 2) := ⟨_, rfl⟩
  have ha : 0 < a := by
    rw [hae]
    positivity
  have h := vb_mul (vb_const (E := Vel) ((2 * Real.pi * δ ^ 2) ^ (-3 / 2 : ℝ)))
    (vb_mul (vb_coord ha x 0) (vb_mul (vb_coord ha x 1) (vb_coord ha x 2)))
  have e : (fun v : Vel => gVel δ (x - v)) = fun v : Vel =>
      (2 * Real.pi * δ ^ 2) ^ (-3 / 2 : ℝ) *
        (Real.exp (-a * (x 0 - v 0) ^ 2) *
          (Real.exp (-a * (x 1 - v 1) ^ 2) * Real.exp (-a * (x 2 - v 2) ^ 2))) := by
    funext v
    have es : ∀ i : Fin 3, (x - v) i = x i - v i := by
      intro i
      first
        | rfl
        | simp
    have e1 : -‖x - v‖ ^ 2 / (2 * δ ^ 2)
        = -a * (x 0 - v 0) ^ 2 + (-a * (x 1 - v 1) ^ 2 + -a * (x 2 - v 2) ^ 2) := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, hae]
      simp only [es]
      ring
    unfold gVel
    rw [e1, Real.exp_add, Real.exp_add]
  first
    | exact ⟨_, (congrArg (VB _) e).mpr h⟩
    | (rw [e]; exact ⟨_, h⟩)

private lemma bump_seq (χ : ContDiffBump (0 : Vel)) (hr : χ.rIn = 1) {B : ℝ} {g : Vel → ℝ}
    (hg : VB B g) :
    ∃ φ : ℕ → Density, (∀ n, IsTest (φ n)) ∧
      (∀ v, ∀ᶠ n in atTop, φ n =ᶠ[𝓝 v] g) ∧
      ∃ M : ℝ, ∀ n, VB M (φ n) := by
  obtain ⟨A, hA⟩ := vb_compact (f := fun v : Vel => χ v) χ.hasCompactSupport χ.contDiff
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have hle : ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 1 := by
    intro n
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have key : ∀ n : ℕ, VB (4 * (A * B)) (fun v : Vel => χ ((1 / ((n : ℝ) + 1)) • v) * g v) := by
    intro n
    have hn : ‖(1 / ((n : ℝ) + 1)) • ContinuousLinearMap.id ℝ Vel‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun v => ?_)
      change ‖(1 / ((n : ℝ) + 1)) • v‖ ≤ 1 * ‖v‖
      rw [norm_smul, Real.norm_of_nonneg (hpos n).le]
      exact mul_le_mul_of_nonneg_right (hle n) (norm_nonneg v)
    have h := vb_comp hA ((1 / ((n : ℝ) + 1)) • ContinuousLinearMap.id ℝ Vel) 0 hn
    have e : (fun v : Vel => χ ((1 / ((n : ℝ) + 1)) • v))
        = fun v : Vel => (fun u : Vel => χ u)
            (((1 / ((n : ℝ) + 1)) • ContinuousLinearMap.id ℝ Vel) v + 0) := by
      funext v
      change χ ((1 / ((n : ℝ) + 1)) • v) = χ ((1 / ((n : ℝ) + 1)) • v + 0)
      rw [add_zero]
    have h' : VB A (fun v : Vel => χ ((1 / ((n : ℝ) + 1)) • v)) := by
      rw [e]
      exact h
    exact vb_mul h' hg
  refine ⟨fun n v => χ ((1 / ((n : ℝ) + 1)) • v) * g v, ?_, ?_, 4 * (A * B), key⟩
  · intro n
    unfold IsTest
    refine ⟨(key n).cd, ?_⟩
    have h1 : HasCompactSupport (fun v : Vel => χ ((1 / ((n : ℝ) + 1)) • v)) :=
      HasCompactSupport.comp_smul χ.hasCompactSupport (hpos n).ne'
    have h2 := h1.mul_right (f' := g)
    exact h2
  · intro v
    filter_upwards [eventually_ge_atTop (Nat.ceil ‖v‖)] with n hn
    have h0 : ‖v‖ < (n : ℝ) + 1 := by
      have h2 := Nat.le_ceil ‖v‖
      have h3 : ((Nat.ceil ‖v‖ : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds h0)] with w hw
    have hmem : (1 / ((n : ℝ) + 1)) • w ∈ Metric.closedBall (0 : Vel) χ.rIn := by
      rw [mem_closedBall_zero_iff, hr, norm_smul, Real.norm_of_nonneg (hpos n).le,
        one_div, ← div_eq_inv_mul, div_le_one (by positivity)]
      exact le_of_lt hw
    show χ ((1 / ((n : ℝ) + 1)) • w) * g w = g w
    rw [χ.one_of_mem_closedBall hmem, one_mul]

open scoped ContDiff

def SmoothApproxTests (g : Density) : Prop :=
  ContDiff ℝ ∞ g ∧ ∃ φ : ℕ → Density, (∀ n, IsTest (φ n)) ∧
    (∀ v, ∀ᶠ n in atTop, φ n =ᶠ[𝓝 v] g) ∧
    ∃ M : ℝ, 0 ≤ M ∧ (∀ n v, |φ n v| ≤ M) ∧
      (∀ n v, ‖fderiv ℝ (φ n) v‖ ≤ M) ∧
      (∀ n v w, ‖fderiv ℝ (φ n) v - fderiv ℝ (φ n) w‖ ≤ M * ‖v-w‖)

private theorem vb_approx {M : ℝ} {g : Density} (h : VB M g) : SmoothApproxTests g := by
  obtain ⟨φ,h₁,h₂,C,hC⟩ :=
    bump_seq (⟨1,2,by norm_num,by norm_num⟩ : ContDiffBump (0 : Vel)) rfl h
  exact ⟨h.cd,φ,h₁,h₂,C,(hC 0).nn,fun n => (hC n).val,fun n => (hC n).der,
    fun n => (hC n).lip⟩

theorem gaussian_approx {δ : ℝ} (hd : 0 < δ) (x : Vel) :
    SmoothApproxTests (fun v => gVel δ (x-v)) := by
  obtain ⟨B,hB⟩ := vb_gVel hd x
  exact vb_approx hB

theorem constant_approx : SmoothApproxTests (fun _ => 1) := vb_approx (vb_const (E := Vel) 1)

theorem germ_point_limit {φ : ℕ → Density} {g : Density}
    (h : ∀ v, ∀ᶠ n in atTop, φ n =ᶠ[𝓝 v] g) (v : Vel) :
    Tendsto (fun n => φ n v) atTop (𝓝 (g v)) :=
  tendsto_const_nhds.congr' ((h v).mono fun _ he => he.self_of_nhds.symm)

theorem gaussian_test_sequence {δ : ℝ} (hd : 0 < δ) (x : Vel) :
    ∃ φ : ℕ → Density, (∀ n, IsTest (φ n)) ∧
      (∀ v, Tendsto (fun n => φ n v) atTop (𝓝 (gVel δ (x-v)))) ∧
      ∃ M : ℝ, 0 ≤ M ∧ (∀ n v, |φ n v| ≤ M) ∧
        (∀ n v, ‖fderiv ℝ (φ n) v‖ ≤ M) ∧
        (∀ n v w, ‖fderiv ℝ (φ n) v - fderiv ℝ (φ n) w‖ ≤ M * ‖v-w‖) := by
  obtain ⟨_,φ,h₁,h₂,h₃⟩ := gaussian_approx hd x
  exact ⟨φ,h₁,germ_point_limit h₂,h₃⟩

theorem constant_test_sequence :
    ∃ φ : ℕ → Density, (∀ n, IsTest (φ n)) ∧
      (∀ v, Tendsto (fun n => φ n v) atTop (𝓝 1)) ∧
      ∃ M : ℝ, 0 ≤ M ∧ (∀ n v, |φ n v| ≤ M) ∧
        (∀ n v, ‖fderiv ℝ (φ n) v‖ ≤ M) ∧
        (∀ n v w, ‖fderiv ℝ (φ n) v - fderiv ℝ (φ n) w‖ ≤ M * ‖v-w‖) := by
  obtain ⟨_,φ,h₁,h₂,h₃⟩ := constant_approx
  exact ⟨φ,h₁,germ_point_limit h₂,h₃⟩

theorem compact_test_bound {φ : Density} (h : IsTest φ) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ v, ‖fderiv ℝ φ v‖ ≤ M) ∧
      (∀ v w, ‖fderiv ℝ φ v - fderiv ℝ φ w‖ ≤ M * ‖v-w‖) := by
  obtain ⟨M,hM⟩ := vb_compact h.2 h.1
  exact ⟨M,hM.nn,hM.der,hM.lip⟩

end Kinetic
end
