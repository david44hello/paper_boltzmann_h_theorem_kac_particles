module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacFreeFlow
public import Kinetic.KacHardLarge

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Printed.Build
open Kac Kac.Flow

/-! Kac's master equation for rates that are not bounded: the gain of the particles, for functions with values
in the extended half line. -/

variable {n : ℕ} {B : Kernel}

/-- A rate that a collision shares with its reverse and with the collision of the exchanged particles, and whose
mean grows at most like the square of the relative velocity. -/
structure Rate (B : Kernel) (A : ℝ) : Prop where
  meas : Measurable (Function.uncurry B)
  nn : ∀ k σ, 0 ≤ B k σ
  reverse : ∀ z, rateAt B (reverseCollision z) = rateAt B z
  flip : ∀ k σ, B (-k) σ = B k (dirMap (LinearIsometryEquiv.neg ℝ) σ)
  pos : 0 ≤ A
  total : ∀ k, (∫⁻ σ, ENNReal.ofReal (B k σ) ∂sphereLaw) ≤ ENNReal.ofReal (A * (1 + ‖k‖^2))

/-- Twice the energy of a state. -/
def heat (V : State (n+2)) : ℝ := ∑ i, ‖V i‖^2

theorem heat_nn (V : State (n+2)) : 0 ≤ heat V := Finset.sum_nonneg fun _ _ => sq_nonneg _
theorem heat_meas : Measurable (heat : State (n+2) → ℝ) := by unfold heat; fun_prop
theorem heat_jump {i j : Fin (n+2)} (h : i ≠ j) (V : State (n+2)) (σ : Direction) : heat (jumpState i j V σ) = heat V :=
  (particle_jump_inv i j h V σ).2
theorem heat_perm (π : Equiv.Perm (Fin (n+2))) (V : State (n+2)) : heat (V ∘ π) = heat V := Equiv.sum_comp π fun i => ‖V i‖^2

/-- The gain of one pair. -/
def pairGain (B : Kernel) (g : State (n+2) → ℝ≥0∞) (i j : Fin (n+2)) (V : State (n+2)) : ℝ≥0∞ :=
  ∫⁻ σ, ENNReal.ofReal (B (V i - V j) σ) * g (jumpState i j V σ) ∂sphereLaw

/-- The gain of all pairs, each counted twice. -/
def gainE (B : Kernel) (g : State (n+2) → ℝ≥0∞) (V : State (n+2)) : ℝ≥0∞ :=
  (∑ i, ∑ j, if i ≠ j then pairGain B g i j V else 0) * ENNReal.ofReal (1/(2*(n+1)))

theorem pair_integrand {A : ℝ} (hB : Rate B A) {g : State (n+2) → ℝ≥0∞} (hg : Measurable g) (i j : Fin (n+2)) :
    Measurable fun x : State (n+2) × Direction => ENNReal.ofReal (B (x.1 i - x.1 j) x.2) * g (jumpState i j x.1 x.2) :=
  (hB.meas.comp (by fun_prop : Measurable fun x : State (n+2) × Direction => (x.1 i - x.1 j,x.2))).ennreal_ofReal.mul
    (hg.comp (jump_meas i j))

theorem pairGain_meas {A : ℝ} (hB : Rate B A) {g : State (n+2) → ℝ≥0∞} (hg : Measurable g) (i j : Fin (n+2)) :
    Measurable (pairGain B g i j) := by
  let := Weak.sphere_prob
  exact (pair_integrand hB hg i j).lintegral_prod_right'

theorem gainE_meas {A : ℝ} (hB : Rate B A) {g : State (n+2) → ℝ≥0∞} (hg : Measurable g) : Measurable (gainE B g) := by
  unfold gainE
  refine Measurable.mul_const (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_) _
  by_cases h : i ≠ j
  · simp only [if_pos h]; exact pairGain_meas hB hg i j
  · simp only [if_neg h]; exact measurable_const

/-- A function of the energy is a constant for the gain. -/
theorem gainE_pull {h : ℝ → ℝ≥0∞} (hh : ∀ x, h x ≠ ⊤) (g : State (n+2) → ℝ≥0∞) (V : State (n+2)) :
    gainE B (fun W => h (heat W) * g W) V = h (heat V) * gainE B g V := by
  unfold gainE
  rw [← mul_assoc,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i ≠ j
  · simp only [if_pos hij,pairGain]
    rw [← lintegral_const_mul' _ _ (hh _)]
    refine lintegral_congr fun σ => ?_
    rw [heat_jump hij]
    ring
  · simp only [if_neg hij,mul_zero]

theorem gainE_tsum {A : ℝ} (hB : Rate B A) {g : ℕ → State (n+2) → ℝ≥0∞} (hg : ∀ k, Measurable (g k)) (V : State (n+2)) :
    gainE B (fun W => ∑' k, g k W) V = ∑' k, gainE B (g k) V := by
  have h₁ (i j : Fin (n+2)) : pairGain B (fun W => ∑' k, g k W) i j V = ∑' k, pairGain B (g k) i j V := by
    have hm (k) : Measurable fun σ : Direction => ENNReal.ofReal (B (V i - V j) σ) * g k (jumpState i j V σ) :=
      (pair_integrand hB (hg k) i j).comp measurable_prodMk_left
    change (∫⁻ σ, ENNReal.ofReal (B (V i - V j) σ) * (∑' k, g k (jumpState i j V σ)) ∂sphereLaw) =
      ∑' k, ∫⁻ σ, ENNReal.ofReal (B (V i - V j) σ) * g k (jumpState i j V σ) ∂sphereLaw
    rw [← lintegral_tsum fun k => (hm k).aemeasurable]
    exact lintegral_congr fun σ => ENNReal.tsum_mul_left.symm
  unfold gainE
  rw [ENNReal.tsum_mul_right]
  congr 1
  have h₂ (i j : Fin (n+2)) : (if i ≠ j then pairGain B (fun W => ∑' k, g k W) i j V else 0) =
      ∑' k, if i ≠ j then pairGain B (g k) i j V else 0 := by
    by_cases hij : i ≠ j
    · simp only [if_pos hij]; exact h₁ i j
    · simp only [if_neg hij,tsum_zero]
  simp_rw [h₂]
  rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  exact Finset.sum_congr rfl fun i _ => (Summable.tsum_finsetSum fun _ _ => ENNReal.summable).symm

/-- The exchange for the first pair. -/
theorem exchange_first {A : ℝ} (hB : Rate B A) {h : ℝ → ℝ≥0∞} (hh : Measurable h) {g : State (n+2) → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ V, h (heat V) * pairGain B g 0 1 V) = ∫⁻ V, h (heat V) * (pairGain B (fun _ => 1) 0 1 V * g V) := by
  let := Weak.sphere_prob
  let := collision_sigma_finite
  let H (x : State (n+2) × Direction) : ℝ≥0∞ := h (heat x.1) * (ENNReal.ofReal (B (x.1 0 - x.1 1) x.2) * g (jumpState 0 1 x.1 x.2))
  let G (x : State (n+2) × Direction) : ℝ≥0∞ := h (heat x.1) * (ENNReal.ofReal (B (x.1 0 - x.1 1) x.2) * g x.1)
  have hhm : Measurable fun x : State (n+2) × Direction => h (heat x.1) := hh.comp (heat_meas.comp measurable_fst)
  have hr : Measurable fun x : State (n+2) × Direction => ENNReal.ofReal (B (x.1 0 - x.1 1) x.2) :=
    (hB.meas.comp (by fun_prop : Measurable fun x : State (n+2) × Direction => (x.1 0 - x.1 1,x.2))).ennreal_ofReal
  have hH : Measurable H := hhm.mul (pair_integrand hB hg 0 1)
  have hG : Measurable G := hhm.mul (hr.mul (hg.comp measurable_fst))
  have e₁ : (∫⁻ V, h (heat V) * pairGain B g 0 1 V) = ∫⁻ x, H x ∂(volume : Measure (State (n+2))).prod sphereLaw := by
    rw [lintegral_prod _ hH.aemeasurable]
    exact lintegral_congr fun V => (lintegral_const_mul _ ((pair_integrand hB hg 0 1).comp measurable_prodMk_left)).symm
  have e₂ : (∫⁻ V, h (heat V) * (pairGain B (fun _ => 1) 0 1 V * g V)) = ∫⁻ x, G x ∂(volume : Measure (State (n+2))).prod sphereLaw := by
    rw [lintegral_prod _ hG.aemeasurable]
    refine lintegral_congr fun V => ?_
    change _ = ∫⁻ σ, h (heat V) * (ENNReal.ofReal (B (V 0 - V 1) σ) * g V) ∂sphereLaw
    have hm : Measurable fun σ => ENNReal.ofReal (B (V 0 - V 1) σ) := hr.comp measurable_prodMk_left
    rw [lintegral_const_mul _ (hm.mul_const _),lintegral_mul_const _ hm]
    simp only [pairGain,mul_one]
  rw [e₁,e₂,← state_preserving.lintegral_comp hH,← state_preserving.lintegral_comp hG]
  refine Eq.trans ?_ ((exchange_preserving (n := n)).lintegral_comp (hG.comp state_preserving.measurable))
  refine lintegral_congr fun q => ?_
  have hd (p : Pair) (W : State n) : join p W 0 - join p W 1 = p.2 := by
    change (p.1 + (1/2:ℝ) • p.2) - (p.1 - (1/2:ℝ) • p.2) = p.2
    module
  have hj : join (reverseCollision q.1).1 q.2 = jumpState 0 1 (join q.1.1 q.2) q.1.2 := (jump_join q.1.1 q.2 q.1.2).symm
  simp only [H,G,hd]
  rw [hj,heat_jump (by simp)]
  congr 2
  exact congrArg ENNReal.ofReal (hB.reverse q.1).symm

/-- The exchange for any pair. -/
theorem exchange_pair {A : ℝ} (hB : Rate B A) {h : ℝ → ℝ≥0∞} (hh : Measurable h) {g : State (n+2) → ℝ≥0∞} (hg : Measurable g)
    {i j : Fin (n+2)} (hij : i ≠ j) :
    (∫⁻ V, h (heat V) * pairGain B g i j V) = ∫⁻ V, h (heat V) * (pairGain B (fun _ => 1) i j V * g V) := by
  obtain ⟨π,rfl,rfl⟩ := pair_perm hij
  have hp := perm_preserving π
  have hflat (V : State (n+2)) (σ : Direction) : jumpState (π 0) (π 1) V σ = jumpState 0 1 (V ∘ π) σ ∘ π.symm := by
    rw [← jump_perm]
    funext l
    simp
  let g' : State (n+2) → ℝ≥0∞ := fun V => g (V ∘ π.symm)
  have hg' : Measurable g' := hg.comp (perm_preserving π.symm).measurable
  have hst (V) : pairGain B g (π 0) (π 1) V = pairGain B g' 0 1 (V ∘ π) := by
    unfold pairGain
    exact lintegral_congr fun σ => by simp only [g',hflat]; rfl
  have hone (V) : pairGain B (fun _ => 1) (π 0) (π 1) V = pairGain B (fun _ => 1) 0 1 (V ∘ π) := rfl
  have hback (V) : g V = g' (V ∘ π) := by
    simp only [g']
    congr 1
    funext l
    simp
  have m₁ : Measurable fun W : State (n+2) => h (heat W) * pairGain B g' 0 1 W := (hh.comp heat_meas).mul (pairGain_meas hB hg' 0 1)
  have m₂ : Measurable fun W : State (n+2) => h (heat W) * (pairGain B (fun _ => 1) 0 1 W * g' W) :=
    (hh.comp heat_meas).mul ((pairGain_meas hB measurable_const 0 1).mul hg')
  calc _ = ∫⁻ V, h (heat (V ∘ π)) * pairGain B g' 0 1 (V ∘ π) := lintegral_congr fun V => by rw [hst,heat_perm]
    _ = ∫⁻ W, h (heat W) * pairGain B g' 0 1 W := hp.lintegral_comp m₁
    _ = ∫⁻ W, h (heat W) * (pairGain B (fun _ => 1) 0 1 W * g' W) := exchange_first hB hh hg'
    _ = ∫⁻ V, h (heat (V ∘ π)) * (pairGain B (fun _ => 1) 0 1 (V ∘ π) * g' (V ∘ π)) := (hp.lintegral_comp m₂).symm
    _ = _ := lintegral_congr fun V => by rw [hone,heat_perm,← hback]

/-- The gain and the loss have the same integral against a function of the energy. -/
theorem exchange_all {A : ℝ} (hB : Rate B A) {h : ℝ → ℝ≥0∞} (hh : Measurable h) {g : State (n+2) → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ V, h (heat V) * gainE B g V) = ∫⁻ V, h (heat V) * (gainE B (fun _ => 1) V * g V) := by
  let c := ENNReal.ofReal (1/(2*((n:ℝ)+1)))
  have hhm : Measurable fun V : State (n+2) => h (heat V) := hh.comp heat_meas
  have e₁ (V) : h (heat V) * gainE B g V = (∑ i, ∑ j, if i ≠ j then h (heat V) * pairGain B g i j V else 0) * c := by
    unfold gainE
    rw [← mul_assoc,Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
  have e₂ (V) : h (heat V) * (gainE B (fun _ => 1) V * g V) =
      (∑ i, ∑ j, if i ≠ j then h (heat V) * (pairGain B (fun _ => 1) i j V * g V) else 0) * c := by
    unfold gainE
    rw [show h (heat V) * ((∑ i, ∑ j, if i ≠ j then pairGain B (fun _ => 1) i j V else 0) * ENNReal.ofReal (1/(2*((n:ℝ)+1))) * g V) =
      (h (heat V) * (∑ i, ∑ j, if i ≠ j then pairGain B (fun _ => 1) i j V else 0) * g V) * c by simp only [c]; ring,
      Finset.mul_sum,Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · ring
    · simp
  have m₁ (i j : Fin (n+2)) : Measurable fun V => if i ≠ j then h (heat V) * pairGain B g i j V else 0 := by
    by_cases hij : i ≠ j
    · simp only [if_pos hij]; exact hhm.mul (pairGain_meas hB hg i j)
    · simp only [if_neg hij]; exact measurable_const
  have m₂ (i j : Fin (n+2)) : Measurable fun V => if i ≠ j then h (heat V) * (pairGain B (fun _ => 1) i j V * g V) else 0 := by
    by_cases hij : i ≠ j
    · simp only [if_pos hij]; exact hhm.mul ((pairGain_meas hB measurable_const i j).mul hg)
    · simp only [if_neg hij]; exact measurable_const
  simp_rw [e₁,e₂]
  rw [lintegral_mul_const _ (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => m₁ i j),
    lintegral_mul_const _ (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => m₂ i j),
    lintegral_finsetSum _ fun i _ => Finset.measurable_sum _ fun j _ => m₁ i j,
    lintegral_finsetSum _ fun i _ => Finset.measurable_sum _ fun j _ => m₂ i j]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lintegral_finsetSum _ fun j _ => m₁ i j,lintegral_finsetSum _ fun j _ => m₂ i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i ≠ j
  · simp only [if_pos hij]; exact exchange_pair hB hh hg hij
  · simp only [if_neg hij]

/-- The gain of a symmetric function is symmetric. -/
theorem gainE_perm {g : State (n+2) → ℝ≥0∞} (hs : ∀ (π : Equiv.Perm (Fin (n+2))) V, g (V ∘ π) = g V)
    (π : Equiv.Perm (Fin (n+2))) (V : State (n+2)) : gainE B g (V ∘ π) = gainE B g V := by
  have key (i j : Fin (n+2)) (hij : i ≠ j) : pairGain B g i j (V ∘ π) = pairGain B g (π i) (π j) V := by
    unfold pairGain
    refine lintegral_congr fun σ => ?_
    have h₁ : jumpState i j (V ∘ π) σ = jumpState (π i) (π j) V σ ∘ π := by
      funext l
      unfold jumpState
      simp only [Function.comp_apply]
      by_cases h1 : l = j
      · subst h1
        rw [Function.update_self,Function.update_self]
      · by_cases h0 : l = i
        · subst h0
          rw [Function.update_of_ne h1,Function.update_self,Function.update_of_ne (fun h => h1 (π.injective h)),Function.update_self]
        · rw [Function.update_of_ne h1,Function.update_of_ne h0,Function.update_of_ne (fun h => h1 (π.injective h)),
            Function.update_of_ne (fun h => h0 (π.injective h))]
          rfl
    rw [h₁,hs]
    rfl
  unfold gainE
  congr 1
  have e₁ : (∑ i, ∑ j, if i ≠ j then pairGain B g i j (V ∘ π) else 0) = ∑ i, ∑ j, if π i ≠ π j then pairGain B g (π i) (π j) V else 0 := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i ≠ j
    · rw [if_pos hij,if_pos (fun h => hij (π.injective h)),key i j hij]
    · rw [if_neg hij,if_neg (by rw [not_not.mp hij]; simp)]
  rw [e₁]
  have e₂ (i : Fin (n+2)) : (∑ j, if π i ≠ π j then pairGain B g (π i) (π j) V else 0) = ∑ j, if π i ≠ j then pairGain B g (π i) j V else 0 :=
    Equiv.sum_comp π fun j => if π i ≠ j then pairGain B g (π i) j V else 0
  simp_rw [e₂]
  exact Equiv.sum_comp π fun i => ∑ j, if i ≠ j then pairGain B g i j V else 0

/-- The two orders of a pair have the same gain. -/
theorem pairGain_flip {A : ℝ} (hB : Rate B A) {g : State (n+2) → ℝ≥0∞} (hg : Measurable g) {i j : Fin (n+2)} (hij : i ≠ j) (V : State (n+2)) :
    pairGain B g j i V = pairGain B g i j V := by
  have hm : Measurable fun σ : Direction => ENNReal.ofReal (B (V i - V j) σ) * g (jumpState i j V σ) :=
    (pair_integrand hB hg i j).comp measurable_prodMk_left
  unfold pairGain
  rw [← Hard.opposite_law.lintegral_comp hm]
  refine lintegral_congr fun σ => ?_
  have h₁ : B (V j - V i) σ = B (V i - V j) (dirMap (LinearIsometryEquiv.neg ℝ) σ) := by rw [← hB.flip,neg_sub]
  have h₂ : jumpState j i V σ = jumpState i j V (dirMap (LinearIsometryEquiv.neg ℝ) σ) := by
    have hs : (dirMap (LinearIsometryEquiv.neg ℝ) σ).val = -σ.val := rfl
    unfold jumpState
    simp only [hs]
    rw [Function.update_comm hij]
    congr 1
    · congr 1
      rw [add_comm (V j),norm_sub_rev,smul_neg,sub_neg_eq_add]
    · rw [add_comm (V j),norm_sub_rev,smul_neg,sub_eq_add_neg]
  rw [h₁,h₂]

/-- The gain as a sum over the pairs. -/
theorem gainE_pairs {A : ℝ} (hB : Rate B A) {g : State (n+2) → ℝ≥0∞} (hg : Measurable g) (V : State (n+2)) :
    gainE B g V = (∑ i, ∑ j, if i < j then pairGain B g i j V else 0) * ENNReal.ofReal (1/((n:ℝ)+1)) := by
  let S := ∑ i : Fin (n+2), ∑ j : Fin (n+2), if i < j then pairGain B g i j V else 0
  have h₁ : (∑ i : Fin (n+2), ∑ j : Fin (n+2), if i ≠ j then pairGain B g i j V else 0) = S + S := by
    have h₂ : (∑ i : Fin (n+2), ∑ j : Fin (n+2), if j < i then pairGain B g i j V else 0) = S := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      by_cases h : j < i
      · rw [if_pos h,if_pos h,pairGain_flip hB hg h.ne]
      · rw [if_neg h,if_neg h]
    refine Eq.trans ?_ (congrArg (S + ·) h₂)
    change _ = (∑ i : Fin (n+2), ∑ j : Fin (n+2), if i < j then pairGain B g i j V else 0) +
      ∑ i : Fin (n+2), ∑ j : Fin (n+2), if j < i then pairGain B g i j V else 0
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with h|h|h
    · simp [h,h.ne,h.le.not_gt]
    · simp [h]
    · simp [h,h.ne',h.le.not_gt]
  unfold gainE
  rw [h₁,← two_mul]
  have hn : (0:ℝ) < (n:ℝ)+1 := by positivity
  rw [mul_comm 2 S,mul_assoc]
  congr 1
  rw [show (2:ℝ≥0∞) = ENNReal.ofReal 2 from (ENNReal.ofReal_ofNat 2).symm,← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  field_simp

/-- The total rate of the collisions of a state. -/
theorem total_bound {A : ℝ} (hB : Rate B A) (V : State (n+2)) :
    gainE B (fun _ => 1) V ≤ ENNReal.ofReal ((2*A*((n:ℝ)+2)^2+1) * (1 + heat V)) := by
  have hA := hB.pos
  have hh := heat_nn V
  have h₁ (i j : Fin (n+2)) : (if i ≠ j then pairGain B (fun _ => 1) i j V else 0) ≤ ENNReal.ofReal (2*A*(1+heat V)) := by
    by_cases hij : i ≠ j
    · rw [if_pos hij]
      unfold pairGain
      simp only [mul_one]
      refine (hB.total _).trans (ENNReal.ofReal_le_ofReal ?_)
      have a₁ : ‖V i‖^2 + ‖V j‖^2 ≤ heat V := by
        have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {i,j}) (f := fun l => ‖V l‖^2) fun _ _ _ => sq_nonneg _
        rwa [Finset.sum_pair hij] at this
      have a₂ : ‖V i - V j‖^2 ≤ 2*(‖V i‖^2+‖V j‖^2) := by
        have := norm_sub_le (V i) (V j)
        nlinarith [sq_nonneg (‖V i‖-‖V j‖),norm_nonneg (V i - V j)]
      nlinarith
    · rw [if_neg hij]; exact bot_le
  have h₂ : ENNReal.ofReal (1/(2*((n:ℝ)+1))) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  calc gainE B (fun _ => 1) V ≤ (∑ _i : Fin (n+2), ∑ _j : Fin (n+2), ENNReal.ofReal (2*A*(1+heat V))) * 1 :=
        mul_le_mul (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h₁ i j) h₂ bot_le bot_le
    _ = ENNReal.ofReal ((((n:ℝ)+2)*((n:ℝ)+2)) * (2*A*(1+heat V))) := by
        have e : ((n:ℝ)+2)*((n:ℝ)+2) * (2*A*(1+heat V)) = ((n+2 : ℕ) : ℝ) * (((n+2 : ℕ) : ℝ) * (2*A*(1+heat V))) := by
          push_cast; ring
        rw [mul_one,e,ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith [mul_nonneg hA hh])

end Kinetic.Printed.Build
end
