module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.GrowWeight

@[expose] public section
noncomputable section
open MeasureTheory Filter Set InformationTheory
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic

namespace Grow

open Unique Weak Graze Tail

variable {γ : ℝ} {q : ℕ} {A m : ℝ} {n : ℕ} {u g : Density}

/-- The states of the close pairs are cut, the other ones are kept. -/
def keptQ (q : ℕ) (u g : Density) (z : Pair) : ℝ :=
  if room q z < 1 then binaryDensity g z * cap (binaryDensity u z/binaryDensity g z) else binaryDensity u z

/-- The part of a dense close pair that the production has to pay for. -/
def denseQ (q : ℕ) (u g : Density) (z : Pair) : ℝ :=
  if room q z < 1 then max (binaryDensity u z - 8*binaryDensity g z) 0 else 0

theorem keptQ_meas (hu : Measurable u) (hg : Measurable g) : Measurable (keptQ q u g) := by
  have h₁ := binary_measurable hu
  have h₂ := binary_measurable hg
  exact Measurable.ite (measurableSet_lt (room_meas q) measurable_const)
    (h₂.mul (cap_smooth.continuous.measurable.comp (h₁.div h₂))) h₁

theorem denseQ_meas (hu : Measurable u) (hg : Measurable g) : Measurable (denseQ q u g) := by
  have h₁ := binary_measurable hu
  have h₂ := binary_measurable hg
  exact Measurable.ite (measurableSet_lt (room_meas q) measurable_const)
    ((h₁.sub (h₂.const_mul 8)).max measurable_const) measurable_const

theorem pair_nn (hu : ∀ v, 0 ≤ u v) (z : Pair) : 0 ≤ binaryDensity u z := mul_nonneg (hu _) (hu _)

theorem keptQ_bounds (hu : ∀ v, 0 ≤ u v) (hg : ∀ v, 0 < g v) (z : Pair) : 0 ≤ keptQ q u g z ∧
    keptQ q u g z ≤ binaryDensity u z ∧ (room q z < 1 → keptQ q u g z ≤ 32*binaryDensity g z) := by
  have h₁ := pair_nn hu z
  have h₂ := binary_pos hg z
  unfold keptQ
  split_ifs with h
  · obtain ⟨c₁,c₂,c₃⟩ := cap_bounds (div_nonneg h₁ h₂.le)
    refine ⟨mul_nonneg h₂.le c₁,?_,fun _ => ?_⟩
    · refine (mul_le_mul_of_nonneg_left c₂ h₂.le).trans (le_of_eq ?_)
      field_simp
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_right c₃ h₂.le
  · exact ⟨h₁,le_rfl,fun h' => absurd h' h⟩

theorem denseQ_bounds (hu : ∀ v, 0 ≤ u v) (hg : ∀ v, 0 < g v) (z : Pair) : 0 ≤ denseQ q u g z ∧
    denseQ q u g z ≤ binaryDensity u z := by
  have h₁ := pair_nn hu z
  have h₂ := binary_pos hg z
  unfold denseQ
  split_ifs
  · exact ⟨le_max_right _ _,max_le (by linarith) h₁⟩
  · exact ⟨le_rfl,h₁⟩

/-- A singular weight in the relative velocity against a function of one velocity. -/
theorem sing_one {f : Vel → ℝ} (hf : Integrable f) :
    (Integrable (fun z : Pair => sing z.2 * f (left z)) ∧ (∫ z : Pair, sing z.2 * f (left z)) = (∫ k, sing k) * ∫ v, f v) ∧
    (Integrable (fun z : Pair => sing z.2 * f (right z)) ∧ (∫ z : Pair, sing z.2 * f (right z)) = (∫ k, sing k) * ∫ v, f v) := by
  let S : Pair ≃ᵐ Pair :=
    { toFun := fun z => (z.1 + (1/2:ℝ) • z.2,z.2)
      invFun := fun z => (z.1 - (1/2:ℝ) • z.2,z.2)
      left_inv := fun z => by simp
      right_inv := fun z => by simp
      measurable_toFun := by dsimp; fun_prop
      measurable_invFun := by dsimp; fun_prop }
  have hS : MeasurePreserving S (volume : Measure Pair) volume := by
    have h₁ : MeasurePreserving (fun z : Vel × Vel => (z.1,z.2 + (1/2:ℝ) • z.1))
        ((volume : Measure Vel).prod volume) ((volume : Measure Vel).prod volume) :=
      (MeasurePreserving.id (volume : Measure Vel)).skew_product (g := fun k c => c + (1/2:ℝ) • k) (by fun_prop)
        (ae_of_all _ fun k => (measurePreserving_add_right (volume : Measure Vel) ((1/2:ℝ) • k)).map_eq)
    exact (Measure.measurePreserving_swap.comp h₁).comp Measure.measurePreserving_swap
  have hp : Integrable (fun z : Pair => f z.1 * sing z.2) := hf.mul_prod sing_int
  have e : (fun z : Pair => sing z.2 * f (left z)) = fun z => (fun z : Pair => f z.1 * sing z.2) (S z) := by
    ext z
    exact mul_comm _ _
  have first : Integrable (fun z : Pair => sing z.2 * f (left z)) ∧
      (∫ z : Pair, sing z.2 * f (left z)) = (∫ k, sing k) * ∫ v, f v := by
    rw [e]
    refine ⟨hS.integrable_comp_of_integrable hp,?_⟩
    rw [hS.integral_comp' (fun z : Pair => f z.1 * sing z.2)]
    have := integral_prod_mul (μ := (volume : Measure Vel)) (ν := (volume : Measure Vel)) f sing
    rw [show (∫ z : Pair, f z.1 * sing z.2) = _ from this,mul_comm]
  refine ⟨first,?_⟩
  have he (z : Pair) : sing z.2 * f (right z) = (fun z : Pair => sing z.2 * f (left z)) (z.1,-z.2) := by
    simp only [sing_neg,left,right]
    congr 2
    module
  simp_rw [he]
  exact ⟨flip_int first.1,(flip_pair _).trans first.2⟩

/-- Products of functions of the two velocities. -/
theorem two_one {f h : Vel → ℝ} (hf : Integrable f) (hh : Integrable h) :
    Integrable (fun z : Pair => f (left z) * h (right z)) ∧ (∫ z : Pair, f (left z) * h (right z)) = (∫ v, f v) * ∫ v, h v := by
  refine ⟨pair_product_int (hf.mul_prod hh),?_⟩
  have h₁ := pair_product (fun z : Pair => f z.1 * h z.2)
  have h₂ := integral_prod_mul (μ := (volume : Measure Vel)) (ν := (volume : Measure Vel)) f h
  exact h₁.trans h₂

/-- The majorant for all terms with the singular weight. -/
def major (q : ℕ) (a α β : Vel → ℝ) (z : Pair) : ℝ :=
  3^q*(sing z.2*a (left z) + sing z.2*a (right z)) +
    2*2^(9*q)*((lift (left z)^(9*q)*α (left z))*(lift (right z)^(9*q)*β (right z)))

theorem major_int {a α β : Vel → ℝ} (ha : Integrable a) (hα : Integrable fun v => lift v^(9*q)*α v)
    (hβ : Integrable fun v => lift v^(9*q)*β v) : Integrable (major q a α β) ∧
    (∫ z, major q a α β z) = 3^q*(2*((∫ k, sing k)*∫ v, a v)) + 2*2^(9*q)*((∫ v, lift v^(9*q)*α v)*∫ v, lift v^(9*q)*β v) := by
  obtain ⟨⟨i₁,e₁⟩,i₂,e₂⟩ := sing_one ha
  obtain ⟨i₃,e₃⟩ := two_one hα hβ
  have i₄ : Integrable fun z : Pair => sing z.2*a (left z) + sing z.2*a (right z) := i₁.add i₂
  refine ⟨(i₄.const_mul _).add (i₃.const_mul _),?_⟩
  unfold major
  rw [integral_add (i₄.const_mul _) (i₃.const_mul _),integral_const_mul,integral_const_mul,integral_add i₁ i₂,e₁,e₂,e₃]
  ring

/-- The weights at one pair. -/
theorem major_le (hl : -4 ≤ γ) (hg : γ < 0) (hq : 1 ≤ q) {a α β : Vel → ℝ} (ha : ∀ v, 0 ≤ a v) (hα : ∀ v, 0 ≤ α v)
    (hβ : ∀ v, 0 ≤ β v) {z : Pair} (hz : 0 < ‖z.2‖) {F : ℝ} (hF : 0 ≤ F) (h₁ : room q z < 1 → F ≤ a (left z) + a (right z))
    (h₂ : ¬ room q z < 1 → F ≤ α (left z)*β (right z)) : size z^q*‖z.2‖^(γ+2)*F ≤ major q a α β z := by
  have p₁ := ha (left z)
  have p₂ := ha (right z)
  have p₃ := hα (left z)
  have p₄ := hβ (right z)
  have p₅ := sing_nn z.2
  have p₆ := lift_pos (left z)
  have p₇ := lift_pos (right z)
  have hw : 0 ≤ size z^q*‖z.2‖^(γ+2) := by have := size_one z; positivity
  unfold major
  by_cases h : room q z < 1
  · have h₃ := mul_le_mul (close_weight hl h hz).1 (h₁ h) hF (by positivity)
    have : 0 ≤ 2*2^(9*q)*((lift (left z)^(9*q)*α (left z))*(lift (right z)^(9*q)*β (right z))) := by positivity
    linarith
  · have h₃ := mul_le_mul (open_weight hl hg hq h hz) (h₂ h) hF (by positivity)
    have : 0 ≤ (3:ℝ)^q*(sing z.2*a (left z) + sing z.2*a (right z)) := by positivity
    linarith

theorem binary_split (u : Density) (z : Pair) : binaryDensity u z = u (left z)*u (right z) := rfl

/-- Integrable products with the gain. -/
theorem gain_int (hl : -4 ≤ γ) (hg : γ < 0) (hq : 1 ≤ q) {a α β : Vel → ℝ} (ha : ∀ v, 0 ≤ a v) (hα : ∀ v, 0 ≤ α v)
    (hβ : ∀ v, 0 ≤ β v) (ia : Integrable a) (iα : Integrable fun v => lift v^(9*q)*α v)
    (iβ : Integrable fun v => lift v^(9*q)*β v) {F P : Pair → ℝ} {Q : ℝ} (hQ : 0 ≤ Q) (hFm : Measurable F)
    (hPm : AEStronglyMeasurable P volume)
    (hF : ∀ z, 0 ≤ F z) (h₁ : ∀ᵐ z, room q z < 1 → F z ≤ a (left z) + a (right z))
    (h₂ : ∀ᵐ z, ¬ room q z < 1 → F z ≤ α (left z)*β (right z)) (hP : ∀ᵐ z : Pair, |P z| ≤ Q*(size z^q*‖z.2‖^(γ+2))) :
    (∀ᵐ z, ‖F z*P z‖ ≤ Q*major q a α β z) ∧ Integrable (fun z => F z*P z) ∧ |∫ z, F z*P z| ≤ Q*∫ z, major q a α β z := by
  have hi := (major_int ia iα iβ (q := q)).1.const_mul Q
  have hb : ∀ᵐ z, ‖F z*P z‖ ≤ Q*major q a α β z := by
    filter_upwards [h₁,h₂,hP,pair_norm_pos] with z b₁ b₂ b₃ hz
    rw [norm_mul,Real.norm_of_nonneg (hF z),Real.norm_eq_abs]
    have h₃ := mul_le_mul_of_nonneg_left (major_le hl hg hq ha hα hβ hz (hF z) b₁ b₂) hQ
    have h₄ := mul_le_mul_of_nonneg_left b₃ (hF z)
    linarith
  refine ⟨hb,hi.mono' (hFm.aestronglyMeasurable.mul hPm) hb,?_⟩
  have := norm_integral_le_of_norm_le hi hb
  rwa [integral_const_mul,Real.norm_eq_abs] at this

/-- The estimate for the dense pairs. -/
theorem dense_weight (hq : 1 ≤ q) (hA : 0 < A) (hg : Held A m (18*q) g) (hu : Load m (18*q) u)
    (hi : Integrable (fun v => g v * klFun (u v/g v))) :
    Integrable (fun z => size z^q*denseQ q u g z) ∧
    (∫ z, size z^q*denseQ q u g z) ≤ (3^q*(4*A)*((∫ k, sing k)*12) + 2^q*(12*m))*gap u g := by
  have hqm : 2*q ≤ 18*q := by omega
  have hu₂ := hu.low hqm
  have hg₂ : Held A m (2*q) g := ⟨hg.meas,hg.pos,hg.le,(hg.load.low hqm).int,(hg.load.low hqm).mom⟩
  obtain ⟨hL₁,hL₂⟩ := large_gap hg hu hi
  obtain ⟨hW₁,hW₂⟩ := large_weight q hg₂ hu₂ hi
  have lnn := large_nn (g := g) hu.nn
  obtain ⟨⟨i₁,e₁⟩,i₂,e₂⟩ := sing_one hL₁
  obtain ⟨i₃,e₃⟩ := two_one hW₁ hW₁
  let Y (z : Pair) := 3^q*(2*A)*(sing z.2*large u g (left z) + sing z.2*large u g (right z)) +
    2^q*((lift (left z)^q*large u g (left z))*(lift (right z)^q*large u g (right z)))
  have i₄ : Integrable fun z : Pair => sing z.2*large u g (left z) + sing z.2*large u g (right z) := i₁.add i₂
  have hY : Integrable Y := (i₄.const_mul _).add (i₃.const_mul _)
  have hYe : (∫ z, Y z) = 3^q*(2*A)*(2*((∫ k, sing k)*∫ v, large u g v)) + 2^q*(∫ v, lift v^q*large u g v)^2 := by
    have : (∫ z, Y z) = _ := integral_add (i₄.const_mul _) (i₃.const_mul _)
    rw [this,integral_const_mul,integral_const_mul,integral_add i₁ i₂,e₁,e₂,e₃]
    ring
  have hle : ∀ᵐ z : Pair, size z^q*denseQ q u g z ≤ Y z := by
    filter_upwards [pair_ae hg.le,pair_norm_pos] with z hA' hz
    have gV : g (left z) ≤ A := hA'.1
    have gW : g (right z) ≤ A := hA'.2
    have pV := hg.pos (left z)
    have pW := hg.pos (right z)
    have uV := hu.nn (left z)
    have uW := hu.nn (right z)
    have lV := lnn (left z)
    have lW := lnn (right z)
    have s0 := sing_nn z.2
    have t₁ := lift_pos (left z)
    have t₂ := lift_pos (right z)
    have hs := size_one z
    have hY0 : 0 ≤ Y z := by simp only [Y]; positivity
    unfold denseQ
    split_ifs with h
    · have hc := (close_weight (γ := -1) (by norm_num) h hz).2
      have hw := size_power z q
      rw [binary_split,binary_split]
      have hd : max (u (left z)*u (right z) - 8*(g (left z)*g (right z))) 0 ≤
          2*A*(large u g (left z) + large u g (right z)) ∨
          max (u (left z)*u (right z) - 8*(g (left z)*g (right z))) 0 ≤ large u g (left z)*large u g (right z) := by
        by_cases cV : 2*g (left z) < u (left z) <;> by_cases cW : 2*g (right z) < u (right z)
        · right
          have a₁ : large u g (left z) = u (left z) := if_pos cV
          have a₂ : large u g (right z) = u (right z) := if_pos cW
          rw [a₁,a₂]
          exact max_le (by nlinarith [mul_pos pV pW]) (mul_nonneg uV uW)
        · left
          have a₁ : large u g (left z) = u (left z) := if_pos cV
          rw [a₁]
          refine max_le ?_ (by positivity)
          have := mul_le_mul_of_nonneg_left ((not_lt.mp cW).trans (by linarith : 2*g (right z) ≤ 2*A)) uV
          nlinarith [mul_pos pV pW]
        · left
          have a₂ : large u g (right z) = u (right z) := if_pos cW
          rw [a₂]
          refine max_le ?_ (by positivity)
          have := mul_le_mul_of_nonneg_right ((not_lt.mp cV).trans (by linarith : 2*g (left z) ≤ 2*A)) uW
          nlinarith [mul_pos pV pW]
        · left
          refine max_le ?_ (by positivity)
          have := mul_le_mul (not_lt.mp cV) (not_lt.mp cW) uW (by positivity)
          have : 0 ≤ 2*A*(large u g (left z) + large u g (right z)) := by positivity
          nlinarith [mul_pos pV pW]
      have hm0 := le_max_right (u (left z)*u (right z) - 8*(g (left z)*g (right z))) 0
      rcases hd with hd|hd
      · have h₁ := mul_le_mul hc hd hm0 (by positivity)
        have : 0 ≤ (2:ℝ)^q*((lift (left z)^q*large u g (left z))*(lift (right z)^q*large u g (right z))) := by positivity
        simp only [Y]
        linarith
      · have h₁ := mul_le_mul hw hd hm0 (by positivity)
        have : 0 ≤ (3:ℝ)^q*(2*A)*(sing z.2*large u g (left z) + sing z.2*large u g (right z)) := by positivity
        simp only [Y]
        linarith
    · rw [mul_zero]
      exact hY0
  have hsm : Measurable (fun z : Pair => size z^q) := by unfold size; fun_prop
  have hdi : Integrable (fun z => size z^q*denseQ q u g z) :=
    hY.mono' (hsm.mul (denseQ_meas hu.meas hg.meas)).aestronglyMeasurable (hle.mono fun z hz => by
      rwa [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (by linarith [size_one z]) _) (denseQ_bounds hu.nn hg.pos z).1)])
  refine ⟨hdi,(integral_mono_ae hdi hY hle).trans (hYe.le.trans ?_)⟩
  have hν : 0 ≤ ∫ k, sing k := integral_nonneg sing_nn
  have b₁ := mul_le_mul_of_nonneg_left hL₂ (by positivity : 0 ≤ 3^q*(4*A)*(∫ k, sing k))
  have b₂ := mul_le_mul_of_nonneg_left hW₂ (by positivity : (0:ℝ) ≤ 2^q)
  linarith

/-- The integral that remains after all cancellations is controlled by the relative entropy. -/
theorem bracketQ (hl : -4 ≤ γ) (hg0 : γ < 0) (hq : 1 ≤ q) (hA : 0 < A) (hm : 0 ≤ m) {Q C : ℝ} (hQ : 0 ≤ Q) (hC : 0 ≤ C) :
    ∃ C', 0 ≤ C' ∧ ∀ u g, Held A m (18*q) g → Load m (18*q) u → Integrable (fun v => g v * klFun (u v/g v)) →
      ∀ P : Pair → ℝ, Measurable P → (∀ᵐ z : Pair, |P z| ≤ Q*(size z^q*‖z.2‖^(γ+2))) → (∀ᵐ z : Pair, P (z.1,-z.2) = P z) →
      (∫ z, binaryDensity g z*P z) = 0 →
      (∫ z, keptQ q u g z*P z)/2 + C*(∫ z, size z^q*denseQ q u g z) - (∫ z, Unique.cross u g z*P z) ≤ C'*gap u g := by
  let ν := ∫ k, sing k
  have hν : 0 ≤ ν := integral_nonneg sing_nn
  refine ⟨Q/2*(3^q*(ν*(6*A)) + 3^q*(20*A)*(2*(ν*12)) + 2*2^(9*q)*(24*m)) + C*(3^q*(4*A)*(ν*12) + 2^q*(12*m)),
    by positivity,fun u g hg hu hi P hPm hP hPe hP0 => ?_⟩
  have hgl := hg.load
  have hgap := gap_nn (u := u) hg.pos hu.nn
  have h9 : 9*q ≤ 18*q := by omega
  have hu₉ := (hu.low h9).int
  have hg₉ := (hgl.low h9).int
  have iu := hu.zero.1
  have ig := hgl.zero.1
  obtain ⟨hL₁,hL₂⟩ := large_gap hg hu hi
  obtain ⟨hs₁,hs₂⟩ := small_gap hg hu hi
  have hg' : Held A m (2*(9*q)) g := by rw [show 2*(9*q) = 18*q by ring]; exact hg
  have hu' : Load m (2*(9*q)) u := by rw [show 2*(9*q) = 18*q by ring]; exact hu
  obtain ⟨hd₁,hd₂⟩ := gap_weight (9*q) hg' hu' hi
  have gAE := pair_ae hg.le
  have gn (v : Vel) : 0 ≤ g v := (hg.pos v).le
  -- the terms with the gain
  have t₁ := (gain_int hl hg0 hq (a := fun v => 32*A*g v) (α := u) (β := u) (F := keptQ q u g)
    (fun v => by have := gn v; positivity) hu.nn hu.nn (ig.const_mul _) hu₉ hu₉ hQ (keptQ_meas hu.meas hg.meas)
    hPm.aestronglyMeasurable (fun z => (keptQ_bounds hu.nn hg.pos z).1) (by
      filter_upwards [gAE] with z hz h
      have h₁ := (keptQ_bounds hu.nn hg.pos z).2.2 h
      rw [binary_split] at h₁
      have h₂ := mul_le_mul_of_nonneg_left (show g (right z) ≤ A from hz.2) (gn (left z))
      have := gn (right z)
      have : 0 ≤ 32*A*g (right z) := by positivity
      linarith) (ae_of_all _ fun z _ => (keptQ_bounds hu.nn hg.pos z).2.1) hP).2.1
  have hcm := cross_meas hu.meas hg.meas
  have t₂ := (gain_int hl hg0 hq (a := fun v => A*u v) (α := u) (β := g) (F := Unique.cross u g)
    (fun v => by have := hu.nn v; positivity) hu.nn gn (iu.const_mul _) hu₉ hg₉ hQ hcm
    hPm.aestronglyMeasurable (fun z => mul_nonneg (hu.nn _) (gn _)) (by
      filter_upwards [gAE] with z hz h
      have h₂ := mul_le_mul_of_nonneg_left (show g (right z) ≤ A from hz.2) (hu.nn (left z))
      have := hu.nn (right z)
      have : 0 ≤ A*u (right z) := by positivity
      change u (left z)*g (right z) ≤ _
      linarith) (ae_of_all _ fun z _ => le_rfl) hP).2.1
  have t₃ := (gain_int hl hg0 hq (a := fun v => A*g v) (α := g) (β := g) (F := binaryDensity g)
    (fun v => by have := gn v; positivity) gn gn (ig.const_mul _) hg₉ hg₉ hQ (binary_measurable hg.meas)
    hPm.aestronglyMeasurable (pair_nn gn) (by
      filter_upwards [gAE] with z hz h
      have h₂ := mul_le_mul_of_nonneg_left (show g (right z) ≤ A from hz.2) (gn (left z))
      have := gn (right z)
      have : 0 ≤ A*g (right z) := by positivity
      change g (left z)*g (right z) ≤ _
      linarith) (ae_of_all _ fun z _ => le_rfl) hP).2.1
  -- the exchange of the two particles
  have hflip (z : Pair) : Unique.cross u g (z.1,-z.2) = u (right z) * g (left z) := by
    unfold Unique.cross left right
    congr 2 <;> module
  have t₂' : Integrable (fun z => u (right z) * g (left z) * P z) := by
    refine (flip_int t₂).congr (hPe.mono fun z hz => ?_)
    simp only [hz,hflip]
  have e₂ : (∫ z, u (right z) * g (left z) * P z) = ∫ z, Unique.cross u g z * P z := by
    rw [← flip_pair (fun z => Unique.cross u g z * P z)]
    refine integral_congr_ae (hPe.mono fun z hz => ?_)
    simp only [hz,hflip]
  let E (z : Pair) := keptQ q u g z - Unique.cross u g z - u (right z) * g (left z) + binaryDensity g z
  have iE : Integrable (fun z => E z * P z) := by
    refine (((t₁.sub t₂).sub t₂').add t₃).congr (ae_of_all _ fun z => ?_)
    simp only [E,Pi.add_apply,Pi.sub_apply]
    ring
  have hE : (∫ z, E z * P z) = (∫ z, keptQ q u g z * P z) - 2*(∫ z, Unique.cross u g z * P z) := by
    have h₁ : (∫ z, E z * P z) = ∫ z, (((keptQ q u g z * P z - Unique.cross u g z * P z) - u (right z) * g (left z) * P z) +
        binaryDensity g z * P z) := integral_congr_ae (ae_of_all _ fun z => by simp only [E]; ring)
    have j₁ : Integrable (fun z => keptQ q u g z * P z - Unique.cross u g z * P z) := t₁.sub t₂
    have j₂ : Integrable (fun z => (keptQ q u g z * P z - Unique.cross u g z * P z) - u (right z) * g (left z) * P z) := j₁.sub t₂'
    rw [h₁,integral_add j₂ t₃,integral_sub j₁ t₂',integral_sub t₁ t₂,e₂,hP0]
    ring
  -- the pointwise estimate
  let d (v : Vel) := lift v^(9*q)*|u v - g v|
  let near (z : Pair) := (sing z.2*small u g (left z)^2 + sing z.2*small u g (right z)^2)/2 +
    20*A*(sing z.2*large u g (left z) + sing z.2*large u g (right z))
  have hpt : ∀ᵐ z : Pair, E z * P z ≤ Q*(3^q*near z + 2*2^(9*q)*(d (left z)*d (right z))) := by
    filter_upwards [hP,gAE,pair_norm_pos] with z hz hzA hk
    have gV := hg.pos (left z)
    have gW := hg.pos (right z)
    have uV := hu.nn (left z)
    have uW := hu.nn (right z)
    have lV := large_nn (g := g) hu.nn (left z)
    have lW := large_nn (g := g) hu.nn (right z)
    have s0 := sing_nn z.2
    have p₁ := lift_pos (left z)
    have p₂ := lift_pos (right z)
    have hd0 : 0 ≤ d (left z)*d (right z) := by simp only [d]; positivity
    have hnear : 0 ≤ near z := by simp only [near]; positivity
    have h₁ : E z * P z ≤ |E z| * (Q*(size z^q*‖z.2‖^(γ+2))) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hz (abs_nonneg _)
    refine h₁.trans ?_
    by_cases h : room q z < 1
    · have hw := (close_weight hl h hk).1
      have h₂ : |E z| ≤ (small u g (left z)^2 + small u g (right z)^2)/2 +
          20*(A*large u g (left z) + A*large u g (right z)) := by
        have k3 := (keptQ_bounds hu.nn hg.pos z).2.2 h
        rw [binary_split] at k3
        have hke (cV : u (left z) ≤ 2*g (left z)) (cW : u (right z) ≤ 2*g (right z)) :
            keptQ q u g z = u (left z) * u (right z) := by
          have hG := binary_pos hg.pos z
          have hp4 : binaryDensity u z/binaryDensity g z ≤ 16 := by
            rw [div_le_iff₀ hG,binary_split,binary_split]
            have := mul_le_mul cV cW uW (by positivity)
            nlinarith [mul_pos gV gW]
          unfold keptQ
          rw [if_pos h,cap_eq hp4,← binary_split]
          have := hG.ne'
          field_simp
        exact near_scalar uV uW gV gW hzA.1 hzA.2 (keptQ_bounds hu.nn hg.pos z).1 k3 hke
      have h₃ := mul_le_mul h₂ (mul_le_mul_of_nonneg_left hw hQ) (by have := size_one z; positivity) (by positivity)
      have h₄ : 0 ≤ Q*(2*2^(9*q)*(d (left z)*d (right z))) := by positivity
      simp only [near]
      linarith
    · have hw := open_weight hl hg0 hq h hk
      have he : |E z| = |u (left z) - g (left z)| * |u (right z) - g (right z)| := by
        have hke : keptQ q u g z = u (left z) * u (right z) := if_neg h
        rw [← abs_mul]
        congr 1
        simp only [E]
        rw [hke,binary_split,show Unique.cross u g z = u (left z)*g (right z) from rfl]
        ring
      have h₃ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw hQ) (abs_nonneg (E z))
      have h₄ : 0 ≤ Q*(3^q*near z) := by positivity
      refine h₃.trans ?_
      rw [he]
      simp only [d]
      linarith
  -- the integrals of the majorants
  obtain ⟨⟨n₁,n₁'⟩,n₂,n₂'⟩ := sing_one hs₁
  obtain ⟨⟨n₃,n₃'⟩,n₄,n₄'⟩ := sing_one hL₁
  obtain ⟨f₁,f₁'⟩ := two_one hd₁ hd₁
  have n₅ : Integrable (fun z => sing z.2*large u g (left z) + sing z.2*large u g (right z)) := n₃.add n₄
  have n₆ : Integrable (fun z => sing z.2*small u g (left z)^2 + sing z.2*small u g (right z)^2) := n₁.add n₂
  have hni : Integrable near := (n₆.div_const 2).add (n₅.const_mul (20*A))
  have hne : (∫ z, near z) = ν*(∫ v, small u g v^2) + 20*A*(2*(ν*∫ v, large u g v)) := by
    have h₁ : (∫ z, near z) = _ := integral_add (n₆.div_const 2) (n₅.const_mul (20*A))
    rw [h₁,integral_div,integral_const_mul,integral_add n₁ n₂,integral_add n₃ n₄,n₁',n₂',n₃',n₄']
    ring
  have hfinal := integral_mono_ae iE (((hni.const_mul (3^q)).add (f₁.const_mul (2*2^(9*q)))).const_mul Q) hpt
  have hsum : (∫ z, Q*(3^q*near z + 2*2^(9*q)*(d (left z)*d (right z)))) =
      Q*(3^q*(∫ z, near z) + 2*2^(9*q)*(∫ v, d v)^2) := by
    rw [integral_const_mul,integral_add (hni.const_mul (3^q)) (f₁.const_mul (2*2^(9*q))),integral_const_mul,integral_const_mul,f₁']
    ring
  have hfinal' := hfinal.trans_eq hsum
  rw [hE,hne] at hfinal'
  have b₁ := mul_le_mul_of_nonneg_left hd₂ (by positivity : 0 ≤ Q/2*(2*2^(9*q)))
  have b₂ := mul_le_mul_of_nonneg_left hs₂ (by positivity : 0 ≤ Q/2*(3^q*ν))
  have b₃ := mul_le_mul_of_nonneg_left hL₂ (by positivity : 0 ≤ Q/2*(3^q*(20*A)*(2*ν)))
  have b₄ := mul_le_mul_of_nonneg_left (dense_weight hq hA hg hu hi).2 hC
  simp only [d] at hfinal'
  linarith

end Grow

end Kinetic
end
