module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.UniqueScalar

@[expose] public section
noncomputable section
open MeasureTheory Filter Set InformationTheory
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic

namespace Unique

/-- A positive state below a Gaussian, with fixed constants. -/
structure Below (A a : ℝ) (g : Density) : Prop where
  meas : Measurable g
  pos : ∀ v, 0 < g v
  le : ∀ᵐ v, g v ≤ A * Real.exp (-a*‖v‖^2)

/-- The relative entropy as a real integral. -/
def gap (u g : Density) : ℝ := ∫ v, g v * klFun (u v/g v)

variable {A a : ℝ} {u g : Density}

theorem gauss_moment {a : ℝ} (ha : 0 < a) : Integrable (fun v : Vel => (1+‖v‖^2)^2 * Real.exp (-a*‖v‖^2)) := by
  have hi := (Tail.gauss_int (b := a/2) (by positivity)).const_mul ((1+4/a)^2)
  refine hi.mono' (by fun_prop) (ae_of_all _ fun v => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h₁ := Real.add_one_le_exp (a/4*‖v‖^2)
  have h₂ : 1+‖v‖^2 ≤ (1+4/a)*Real.exp (a/4*‖v‖^2) := by
    have h₃ : 0 ≤ a/4*‖v‖^2 := by positivity
    have h₄ : 1 ≤ Real.exp (a/4*‖v‖^2) := Real.one_le_exp h₃
    have h₅ : ‖v‖^2 = 4/a*(a/4*‖v‖^2) := by field_simp
    have h₆ : 4/a*(a/4*‖v‖^2) ≤ 4/a*Real.exp (a/4*‖v‖^2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have h₇ := pow_le_pow_left₀ (by positivity) h₂ 2
  have h₈ : Real.exp (a/4*‖v‖^2)^2 * Real.exp (-a*‖v‖^2) = Real.exp (-(a/2)*‖v‖^2) := by
    rw [sq,← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  calc (1+‖v‖^2)^2 * Real.exp (-a*‖v‖^2) ≤ ((1+4/a)*Real.exp (a/4*‖v‖^2))^2 * Real.exp (-a*‖v‖^2) :=
        mul_le_mul_of_nonneg_right h₇ (Real.exp_pos _).le
    _ = (1+4/a)^2 * (Real.exp (a/4*‖v‖^2)^2 * Real.exp (-a*‖v‖^2)) := by ring
    _ = _ := by rw [h₈]

theorem Below.weight (h : Below A a g) (hA : 0 < A) (ha : 0 < a) :
    Integrable (fun v => (1+‖v‖^2)^2 * Real.exp (a/2*(1+‖v‖^2)) * g v) ∧
    (∫ v, (1+‖v‖^2)^2 * Real.exp (a/2*(1+‖v‖^2)) * g v) ≤
      A * Real.exp (a/2) * ∫ v : Vel, (1+‖v‖^2)^2 * Real.exp (-(a/2)*‖v‖^2) := by
  have hi := (gauss_moment (a := a/2) (by positivity)).const_mul (A * Real.exp (a/2))
  have hle : ∀ᵐ v, (1+‖v‖^2)^2 * Real.exp (a/2*(1+‖v‖^2)) * g v ≤
      A * Real.exp (a/2) * ((1+‖v‖^2)^2 * Real.exp (-(a/2)*‖v‖^2)) := by
    filter_upwards [h.le] with v hv
    refine (mul_le_mul_of_nonneg_left hv (by positivity)).trans (le_of_eq ?_)
    have : Real.exp (a/2*(1+‖v‖^2)) * Real.exp (-a*‖v‖^2) = Real.exp (a/2) * Real.exp (-(a/2)*‖v‖^2) := by
      rw [← Real.exp_add,← Real.exp_add]
      congr 1
      ring
    linear_combination ((1+‖v‖^2)^2*A)*this
  have hm : Measurable (fun v : Vel => (1+‖v‖^2)^2 * Real.exp (a/2*(1+‖v‖^2)) * g v) :=
    (by fun_prop : Measurable fun v : Vel => (1+‖v‖^2)^2 * Real.exp (a/2*(1+‖v‖^2))).mul h.meas
  have h₁ : Integrable (fun v => (1+‖v‖^2)^2 * Real.exp (a/2*(1+‖v‖^2)) * g v) := by
    refine hi.mono' hm.aestronglyMeasurable (hle.mono fun v hv => ?_)
    rwa [Real.norm_of_nonneg (mul_nonneg (by positivity) (h.pos v).le)]
  refine ⟨h₁,(integral_mono_ae h₁ hi hle).trans (le_of_eq (integral_const_mul _ _))⟩

theorem Below.admissible (h : Below A a g) (hA : 0 < A) (ha : 0 < a) : Admissible g := by
  have hw := (h.weight hA ha).1
  have h₁ (v : Vel) : 1 ≤ Real.exp (a/2*(1+‖v‖^2)) := Real.one_le_exp (by positivity)
  have h₂ (v : Vel) : 1+‖v‖^2 ≤ (1+‖v‖^2)^2 * Real.exp (a/2*(1+‖v‖^2)) := by
    have h₃ : 1+‖v‖^2 ≤ (1+‖v‖^2)^2 := by nlinarith [sq_nonneg ‖v‖]
    exact h₃.trans (le_mul_of_one_le_right (by positivity) (h₁ v))
  refine ⟨h.meas,fun v => (h.pos v).le,hw.mono' h.meas.aestronglyMeasurable (ae_of_all _ fun v => ?_),
    hw.mono' ((by fun_prop : Measurable fun v : Vel => ‖v‖^2).mul h.meas).aestronglyMeasurable (ae_of_all _ fun v => ?_)⟩
  · rw [Real.norm_of_nonneg (h.pos v).le]
    exact le_mul_of_one_le_left (h.pos v).le (by linarith [h₂ v,sq_nonneg ‖v‖])
  · rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (h.pos v).le)]
    exact mul_le_mul_of_nonneg_right (by linarith [h₂ v]) (h.pos v).le

theorem gap_point (h : Below A a g) (hu : Admissible u) (v : Vel) : 0 ≤ g v * klFun (u v/g v) :=
  mul_nonneg (h.pos v).le (klFun_nonneg (div_nonneg (hu.2.1 v) (h.pos v).le))

/-- The relative entropy controls the difference with the weight of the energy. -/
theorem gap_moment (hA : 0 < A) (ha : 0 < a) (m : ℝ) : ∃ C, 0 ≤ C ∧ ∀ u g, Below A a g → Admissible u →
    mass u ≤ m → Integrable (fun v => g v * klFun (u v/g v)) →
    (∫ v, |u v - g v|) * (∫ v, (1+‖v‖^2) * |u v - g v|) ≤ C * gap u g := by
  let K := A * Real.exp (a/2) * ∫ v : Vel, (1+‖v‖^2)^2 * Real.exp (-(a/2)*‖v‖^2)
  have hK : 0 ≤ K := mul_nonneg (by positivity) (integral_nonneg fun v => by positivity)
  let l := a/2
  have hl : 0 < l := by positivity
  let m' := |m| + K
  refine ⟨(1+K)^2 + m'*(1/l+K/l),by positivity,fun u g hg hu hm hi => ?_⟩
  have hga := hg.admissible hA ha
  obtain ⟨w₁,w₂⟩ := hg.weight hA ha
  have hd : Integrable (fun v => |u v - g v|) := (hu.2.2.1.sub hga.2.2.1).abs
  have hdw : Integrable (fun v => (1+‖v‖^2) * |u v - g v|) := by
    refine ((Tail.moment_int hu).sub (Tail.moment_int hga)).abs.congr (ae_of_all _ fun v => ?_)
    simp only [Pi.sub_apply]
    rw [← mul_sub,abs_mul,abs_of_nonneg (by positivity)]
  set h := gap u g with hh
  have hh0 : 0 ≤ h := integral_nonneg (gap_point hg hu)
  set b := ∫ v, (1+‖v‖^2) * |u v - g v|
  set c := ∫ v, |u v - g v|
  have hc0 : 0 ≤ c := integral_nonneg fun v => abs_nonneg _
  have hcb : c ≤ b := integral_mono hd hdw fun v =>
    le_mul_of_one_le_left (abs_nonneg _) (by linarith [sq_nonneg ‖v‖])
  have young (s : ℝ) (hs : 0 < s) (hsl : s ≤ l) : s*b ≤ h + s^2*K := by
    have hpt (v : Vel) : s*((1+‖v‖^2) * |u v - g v|) ≤ g v * klFun (u v/g v) +
        s^2*((1+‖v‖^2)^2 * Real.exp (a/2*(1+‖v‖^2)) * g v) := by
      have hgv := hg.pos v
      have hy : 0 ≤ s*(1+‖v‖^2) := by positivity
      have h₁ := kl_young (div_nonneg (hu.2.1 v) hgv.le) hy
      have h₂ := exp_second hy
      have h₃ : Real.exp (s*(1+‖v‖^2)) ≤ Real.exp (a/2*(1+‖v‖^2)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hsl (by positivity))
      have h₄ : |u v - g v| = g v * |u v/g v - 1| := by
        rw [← abs_of_pos hgv,← abs_mul,abs_of_pos hgv]
        congr 1
        field_simp
      have h₅ := mul_le_mul_of_nonneg_left h₃ (sq_nonneg (s*(1+‖v‖^2)))
      have h₆ := mul_le_mul_of_nonneg_left (h₁.trans (add_le_add le_rfl (h₂.trans h₅))) hgv.le
      rw [h₄]
      refine (le_of_eq ?_).trans (h₆.trans (le_of_eq ?_)) <;> ring
    have h₁ := integral_mono (hdw.const_mul s) (hi.add (w₁.const_mul (s^2))) hpt
    have h₂ : (∫ v, (g v * klFun (u v/g v) + s^2*((1+‖v‖^2)^2 * Real.exp (a/2*(1+‖v‖^2)) * g v))) =
        h + s^2 * ∫ v, (1+‖v‖^2)^2 * Real.exp (a/2*(1+‖v‖^2)) * g v := by
      rw [integral_add hi (w₁.const_mul (s^2)),integral_const_mul]
      rfl
    rw [integral_const_mul] at h₁
    have h₃ := mul_le_mul_of_nonneg_left w₂ (sq_nonneg s)
    exact h₁.trans (h₂.le.trans (by linarith))
  rcases hh0.eq_or_lt with h0|h0
  · -- no relative entropy
    have hb0 : b ≤ 0 := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      let s := min l (ε/(1+K))
      have hs : 0 < s := lt_min hl (by positivity)
      have h₁ := young s hs (min_le_left _ _)
      rw [← h0,zero_add,sq,mul_assoc] at h₁
      have h₂ := le_of_mul_le_mul_left h₁ hs
      have h₃ : s*K ≤ ε/(1+K)*K := mul_le_mul_of_nonneg_right (min_le_right _ _) hK
      have h₄ : ε/(1+K)*K ≤ ε := by
        rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
        nlinarith
      linarith
    have : c*b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc0 hb0
    rw [← h0,mul_zero]
    exact this
  rcases le_total (Real.sqrt h) l with hs|hs
  · have hr := Real.sqrt_pos.mpr h0
    have h₁ := young _ hr hs
    have h₂ := Real.sq_sqrt h0.le
    set r := Real.sqrt h
    have h₃ : b ≤ r*(1+K) := by
      refine le_of_mul_le_mul_left (h₁.trans (le_of_eq ?_)) hr
      rw [← h₂]
      ring
    have h₄ := mul_le_mul (hcb.trans h₃) h₃ (hc0.trans hcb) (by positivity)
    have h₅ : 0 ≤ m'*(1/l+K/l)*h := by positivity
    calc c*b ≤ r*(1+K)*(r*(1+K)) := h₄
      _ = (1+K)^2*h := by rw [← h₂]; ring
      _ ≤ _ := by linarith
  · have h₁ := young l hl le_rfl
    have hhl : l^2 ≤ h := by
      have := pow_le_pow_left₀ hl.le hs 2
      rwa [Real.sq_sqrt h0.le] at this
    have h₂ : b ≤ (1/l+K/l)*h := by
      have h₃ : l^2*K ≤ h*K := mul_le_mul_of_nonneg_right hhl hK
      have h₄ : l*b ≤ h + h*K := h₁.trans (by linarith)
      have h₅ : l*((1/l+K/l)*h) = h+h*K := by field_simp
      exact le_of_mul_le_mul_left (h₄.trans h₅.ge) hl
    have h₃ : c ≤ m' := by
      have i₁ : c ≤ ∫ v, (u v + g v) := integral_mono hd (hu.2.2.1.add hga.2.2.1) fun v =>
        abs_le.mpr ⟨by linarith [hu.2.1 v,hg.pos v],by linarith [hu.2.1 v,hg.pos v]⟩
      rw [integral_add hu.2.2.1 hga.2.2.1] at i₁
      have i₂ : (∫ v, g v) ≤ K := by
        refine (integral_mono hga.2.2.1 w₁ fun v => ?_).trans w₂
        have h₁ : 1 ≤ Real.exp (a/2*(1+‖v‖^2)) := Real.one_le_exp (by positivity)
        have h₂ : 1 ≤ (1+‖v‖^2)^2 := by nlinarith [sq_nonneg ‖v‖]
        exact le_mul_of_one_le_left (hg.pos v).le (one_le_mul_of_one_le_of_one_le h₂ h₁)
      have i₃ : (∫ v, u v) ≤ |m| := hm.trans (le_abs_self m)
      linarith
    have h₄ := mul_le_mul h₃ h₂ (hc0.trans hcb) (by positivity)
    have h₅ : 0 ≤ (1+K)^2*h := by positivity
    linarith

/-- The part of a state that is much larger than the comparison state. -/
def large (u g : Density) (v : Vel) : ℝ := if 2*g v < u v then u v else 0
/-- The difference where the state is not much larger. -/
def small (u g : Density) (v : Vel) : ℝ := if 2*g v < u v then 0 else |u v - g v|

theorem large_meas (hu : Measurable u) (hg : Measurable g) : Measurable (large u g) :=
  Measurable.ite (measurableSet_lt (hg.const_mul 2) hu) hu measurable_const
theorem small_meas (hu : Measurable u) (hg : Measurable g) : Measurable (small u g) :=
  Measurable.ite (measurableSet_lt (hg.const_mul 2) hu) measurable_const (hu.sub hg).abs
theorem large_nn (hu : ∀ v, 0 ≤ u v) (v : Vel) : 0 ≤ large u g v := by
  unfold large; split_ifs <;> [exact hu v; exact le_rfl]
theorem small_nn (v : Vel) : 0 ≤ small u g v := by
  unfold small; split_ifs <;> [exact le_rfl; exact abs_nonneg _]

theorem gap_large (hg : Below A a g) (hu : Admissible u) (hi : Integrable (fun v => g v * klFun (u v/g v))) :
    Integrable (large u g) ∧ (∫ v, large u g v) ≤ 12 * gap u g := by
  have hpt (v : Vel) : large u g v ≤ 12 * (g v * klFun (u v/g v)) := by
    unfold large
    split_ifs with h
    · have h₁ : 2 ≤ u v/g v := by rw [le_div_iff₀ (hg.pos v)]; exact h.le
      have h₂ := mul_le_mul_of_nonneg_left (kl_large h₁) (hg.pos v).le
      have h₃ : g v * (u v/g v) = u v := by have := (hg.pos v).ne'; field_simp
      linarith
    · have := gap_point hg hu v
      linarith
  have h₁ : Integrable (large u g) := (hi.const_mul 12).mono' (large_meas hu.1 hg.meas).aestronglyMeasurable
    (ae_of_all _ fun v => by rw [Real.norm_of_nonneg (large_nn hu.2.1 v)]; exact hpt v)
  exact ⟨h₁,(integral_mono h₁ (hi.const_mul 12) hpt).trans (le_of_eq (integral_const_mul _ _))⟩

theorem gap_small (hA : 0 < A) (ha : 0 < a) (hg : Below A a g) (hu : Admissible u)
    (hi : Integrable (fun v => g v * klFun (u v/g v))) :
    Integrable (fun v => small u g v ^ 2) ∧ (∫ v, small u g v ^ 2) ≤ 6*A * gap u g := by
  have hpt : ∀ᵐ v, small u g v ^ 2 ≤ 6*A * (g v * klFun (u v/g v)) := by
    filter_upwards [hg.le] with v hv
    have hgv := hg.pos v
    have h0 := gap_point hg hu v
    have hgA : g v ≤ A := hv.trans (mul_le_of_le_one_right hA.le
      (Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg ha.le (sq_nonneg ‖v‖)])))
    unfold small
    split_ifs with h
    · rw [zero_pow two_ne_zero]
      positivity
    · push Not at h
      have h₁ : u v/g v ≤ 2 := by rwa [div_le_iff₀ hgv]
      have h₂ := kl_square (div_nonneg (hu.2.1 v) hgv.le) h₁
      have h₃ : |u v - g v|^2 = g v*(g v*(u v/g v - 1)^2) := by rw [sq_abs]; field_simp
      have h₄ := mul_le_mul_of_nonneg_left h₂ hgv.le
      have h₅ := mul_le_mul_of_nonneg_left h₄ hgv.le
      have h₆ := mul_le_mul_of_nonneg_right hgA h0
      rw [h₃]
      linarith
  have h₁ : Integrable (fun v => small u g v ^ 2) := (hi.const_mul (6*A)).mono'
    ((small_meas hu.1 hg.meas).pow_const 2).aestronglyMeasurable (hpt.mono fun v hv => by
      rwa [Real.norm_of_nonneg (sq_nonneg _)])
  exact ⟨h₁,(integral_mono_ae h₁ (hi.const_mul (6*A)) hpt).trans (le_of_eq (integral_const_mul _ _))⟩

end Unique

end Kinetic
end
