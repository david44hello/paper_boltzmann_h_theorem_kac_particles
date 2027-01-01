module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.NoCutMoment
public import Kinetic.NoCutMomentA
public import Kinetic.CollisionSymmetry
public import Kinetic.KacGibbs

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.NoCut
open Kac Kac.Flow Kac.Hard

variable {n m : ℕ} {γ R E : ℝ} {Q : Law (n+2)}

/-! ### Means over the states with bounded energy -/

theorem perm_mean (hQ : SymmetricProb Q) (π : Equiv.Perm (Fin (n+2))) {F : State (n+2) → ℝ} (hF : Measurable F) :
    (∫ V, Q V * F (V ∘ π)) = ∫ V, Q V * F V := by
  have hp := perm_volume (N := n+2) π
  have h := integral_map (μ := (volume : Measure (State (n+2)))) hp.measurable.aemeasurable (f := fun V => Q V * F V)
    (by rw [hp.map_eq]; exact (hQ.1.mul hF).aestronglyMeasurable)
  rw [hp.map_eq] at h
  rw [h]
  refine integral_congr_ae ?_
  filter_upwards [hQ.2.2.2.2 π] with V hV
  simp only [hV]

theorem calm_sum {V : State (n+2)} (h : cool R V ≠ 0) : (∑ i, ‖V i‖^2) ≤ R := by
  by_contra h'
  exact h (if_neg h')

theorem calm_one {V : State (n+2)} (h : cool R V ≠ 0) (i : Fin (n+2)) : ‖V i‖^2 ≤ R :=
  (Finset.single_le_sum (f := fun i => ‖V i‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans (calm_sum h)

theorem calm_speed (h0 : 0 ≤ γ) (h1 : γ ≤ 1) {V : State (n+2)} (h : cool R V ≠ 0) (i : Fin (n+2)) : ‖V i‖^γ ≤ 1+R :=
  (power_square h0 h1 (norm_nonneg _)).trans (by linarith [calm_one h i])

theorem speed_sub (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (v w : Vel) : ‖v-w‖^γ ≤ ‖v‖^γ + ‖w‖^γ :=
  (Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le v w) h0).trans
    (Real.rpow_add_le_add_rpow (norm_nonneg _) (norm_nonneg _) h0 h1)

theorem calm_gap (h0 : 0 ≤ γ) (h1 : γ ≤ 1) {V : State (n+2)} (h : cool R V ≠ 0) (i j : Fin (n+2)) :
    ‖V i - V j‖^γ ≤ 2*(1+R) :=
  (speed_sub h0 h1 _ _).trans (by linarith [calm_speed h0 h1 h i,calm_speed h0 h1 h j])

theorem calm_pow {V : State (n+2)} (h : cool R V ≠ 0) (i : Fin (n+2)) (l : ℕ) : (‖V i‖^2)^l ≤ R^l :=
  pow_le_pow_left₀ (sq_nonneg _) (calm_one h i) l

theorem calm_int (hQ : SymmetricProb Q) {f : State (n+2) → ℝ} (hf : Measurable f) (C : ℝ)
    (hC : ∀ V, cool R V ≠ 0 → |f V| ≤ C) : Integrable (fun V => Q V * (cool R V * f V)) := by
  have h : Integrable (fun V => (cool R V * f V) * Q V) := by
    refine hQ.2.2.1.bdd_mul (c := max C 0) ((cool_meas R).mul hf).aestronglyMeasurable (ae_of_all _ fun V => ?_)
    rw [norm_mul]
    by_cases hV : cool R V = 0
    · rw [hV,norm_zero,zero_mul]; exact le_max_right _ _
    · have h₁ : ‖cool R V‖ ≤ 1 := cool_abs R V
      exact (mul_le_mul h₁ (hC V hV) (abs_nonneg _) zero_le_one).trans (by rw [one_mul]; exact le_max_left _ _)
  exact h.congr (ae_of_all _ fun V => mul_comm _ _)

/-- Comparison of two means over these states. -/
theorem calm_mono (hQ : SymmetricProb Q) {f g : State (n+2) → ℝ} (hf : Measurable f) (hg : Measurable g) (C : ℝ)
    (hC : ∀ V, cool R V ≠ 0 → |f V| ≤ C ∧ |g V| ≤ C) (h : ∀ V, cool R V ≠ 0 → f V ≤ g V) :
    (∫ V, Q V * (cool R V * f V)) ≤ ∫ V, Q V * (cool R V * g V) := by
  refine integral_mono (calm_int hQ hf C fun V hV => (hC V hV).1) (calm_int hQ hg C fun V hV => (hC V hV).2) fun V => ?_
  by_cases hV : cool R V = 0
  · simp only [hV,zero_mul,mul_zero,le_refl]
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h V hV) (cool_nn R V)) (hQ.2.1 V)

theorem two_meas {f : Vel → Vel → ℝ} (hf : Measurable (Function.uncurry f)) (i j : Fin (n+2)) :
    Measurable (fun V : State (n+2) => f (V i) (V j)) := by
  have h : Measurable (fun V : State (n+2) => (V i,V j)) := by fun_prop
  exact hf.comp h

theorem calm_swap (hQ : SymmetricProb Q) {f : Vel → Vel → ℝ} (hf : Measurable (Function.uncurry f)) :
    (∫ V, Q V * (cool R V * f (V 1) (V 0))) = ∫ V, Q V * (cool R V * f (V 0) (V 1)) := by
  have hm : Measurable (fun V : State (n+2) => cool R V * f (V 0) (V 1)) :=
    (cool_meas R).mul (two_meas hf 0 1)
  rw [← perm_mean hQ (Equiv.swap 0 1) hm]
  refine integral_congr_ae (ae_of_all _ fun V => ?_)
  simp only [Function.comp_apply,Equiv.swap_apply_left,Equiv.swap_apply_right,cool_inv R (inv_perm (Equiv.swap 0 1) V)]

/-- The second particle is replaced by the mean over all partners of the first one. -/
theorem partner_sum (hQ : SymmetricProb Q) {f : Vel → Vel → ℝ} (hf : Measurable (Function.uncurry f)) (C : ℝ)
    (hC : ∀ V : State (n+2), cool R V ≠ 0 → ∀ i j, |f (V i) (V j)| ≤ C) :
    ((n+1 : ℕ) : ℝ) * (∫ V, Q V * (cool R V * f (V 0) (V 1))) =
      ∫ V, Q V * (cool R V * ∑ j : Fin (n+1), f (V 0) (V j.succ)) := by
  have hm (i j : Fin (n+2)) := two_meas (n := n) hf i j
  have h₁ (j : Fin (n+1)) : (∫ V, Q V * (cool R V * f (V 0) (V j.succ))) = ∫ V, Q V * (cool R V * f (V 0) (V 1)) := by
    have hm₀ : Measurable (fun V : State (n+2) => cool R V * f (V 0) (V 1)) := (cool_meas R).mul (hm 0 1)
    rw [← perm_mean hQ (Equiv.swap 1 j.succ) hm₀]
    refine integral_congr_ae (ae_of_all _ fun V => ?_)
    have e : Equiv.swap (1 : Fin (n+2)) j.succ 0 = 0 :=
      Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (Fin.succ_ne_zero j).symm
    simp only [Function.comp_apply,Equiv.swap_apply_left,e,cool_inv R (inv_perm (Equiv.swap 1 j.succ) V)]
  have h₂ (V : State (n+2)) : Q V * (cool R V * ∑ j : Fin (n+1), f (V 0) (V j.succ)) =
      ∑ j : Fin (n+1), Q V * (cool R V * f (V 0) (V j.succ)) := by rw [Finset.mul_sum,Finset.mul_sum]
  simp_rw [h₂]
  rw [integral_finsetSum _ fun j _ => calm_int hQ (hm 0 j.succ) C fun V hV => hC V hV _ _]
  simp only [h₁,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

/-- The partners have a bounded energy for each of these states. -/
theorem partner_energy (hE : 0 ≤ E) {V : State (n+2)} (h : cool (((n+2 : ℕ) : ℝ) * E) V ≠ 0) :
    (∑ j : Fin (n+1), ‖V j.succ‖^2) ≤ ((n+1 : ℕ) : ℝ) * (2*E) := by
  have h₁ := calm_sum h
  rw [Fin.sum_univ_succ] at h₁
  have h₂ := sq_nonneg ‖V 0‖
  push_cast at h₁ ⊢
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

theorem partner_speed (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (hE : 0 ≤ E) {V : State (n+2)} (h : cool (((n+2 : ℕ) : ℝ) * E) V ≠ 0) :
    ((n+1 : ℕ) : ℝ) * (‖V 0‖^γ - (1+2*E)) ≤ ∑ j : Fin (n+1), ‖V 0 - V j.succ‖^γ := by
  have h₁ (j : Fin (n+1)) : ‖V 0‖^γ - 1 - ‖V j.succ‖^2 ≤ ‖V 0 - V j.succ‖^γ := by
    have h₂ := speed_sub h0 h1 (V 0 - V j.succ) (-V j.succ)
    rw [sub_neg_eq_add,sub_add_cancel,norm_neg] at h₂
    linarith [power_square h0 h1 (norm_nonneg (V j.succ))]
  have h₃ := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h₁ j
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h₃
  have h₄ := partner_energy hE h
  nlinarith

/-! ### One collision -/

/-- The sum of the powers of all energies on the states with bounded energy. -/
def pile (m : ℕ) (R : ℝ) (V : State (n+2)) : ℝ := cool R V * ∑ i, (‖V i‖^2)^(m+2)

theorem pile_meas : Measurable (pile m R : State (n+2) → ℝ) := by
  have : Measurable (fun V : State (n+2) => ∑ i, (‖V i‖^2)^(m+2)) := by fun_prop
  exact (cool_meas R).mul this

theorem pile_bound (hR : 0 ≤ R) (V : State (n+2)) : |pile m R V| ≤ ((n+2 : ℕ) : ℝ) * R^(m+2) := by
  unfold pile
  by_cases hV : cool R V = 0
  · rw [hV,zero_mul,abs_zero]; positivity
  · have h₁ : 0 ≤ ∑ i, (‖V i‖^2)^(m+2) := Finset.sum_nonneg fun _ _ => by positivity
    have h₂ := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => calm_pow hV i (m+2)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h₂
    rw [abs_mul,abs_of_nonneg h₁]
    exact (mul_le_of_le_one_left h₁ (cool_abs R V)).trans h₂

theorem pile_perm (π : Equiv.Perm (Fin (n+2))) (V : State (n+2)) : pile m R (V ∘ π) = pile m R V := by
  unfold pile
  rw [cool_inv R (inv_perm π V)]
  congr 1
  exact Equiv.sum_comp π fun i => (‖V i‖^2)^(m+2)

theorem pile_leap (q : Collision × State n) : after (pile m R) q - before (pile m R) q =
    before (cool R) q * leapPow m q.1.1.1 q.1.1.2 q.1.2 := by
  have h₁ : after (pile m R) q = after (cool R) q * ∑ i, (‖join (q.1.1.1, ‖q.1.1.2‖ • q.1.2.val) q.2 i‖^2)^(m+2) := rfl
  have h₂ : before (pile m R) q = before (cool R) q * ∑ i, (‖join q.1.1 q.2 i‖^2)^(m+2) := rfl
  rw [h₁,h₂,cool_after,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ (n := n+1),Fin.sum_univ_succ (n := n)]
  have e₁ (i : Fin n) : join (q.1.1.1, ‖q.1.1.2‖ • q.1.2.val) q.2 i.succ.succ = join q.1.1 q.2 i.succ.succ := rfl
  have e₂ : join (q.1.1.1, ‖q.1.1.2‖ • q.1.2.val) q.2 0 = q.1.1.1 + (1/2:ℝ) • (‖q.1.1.2‖ • q.1.2.val) := rfl
  have e₃ : join (q.1.1.1, ‖q.1.1.2‖ • q.1.2.val) q.2 (Fin.succ 0) = q.1.1.1 - (1/2:ℝ) • (‖q.1.1.2‖ • q.1.2.val) := rfl
  have e₄ : join q.1.1 q.2 0 = q.1.1.1 + (1/2:ℝ) • q.1.1.2 := rfl
  have e₅ : join q.1.1 q.2 (Fin.succ 0) = q.1.1.1 - (1/2:ℝ) • q.1.1.2 := rfl
  simp only [e₁,e₂,e₃,e₄,e₅]
  unfold leapPow
  ring

/-- The mirror image of a collision of the first two particles. -/
def mirrored (q : Collision × State n) : Collision × State n := (axialFlip q.1,q.2)

theorem mirrored_preserving : MeasurePreserving (mirrored : Collision × State n → _) (fullLaw n) (fullLaw n) := by
  let := collision_sigma_finite
  exact axialFlip_preserving.prod (MeasurePreserving.id _)

theorem full_mean {S : Collision × State n → Collision × State n} (hS : MeasurePreserving S (fullLaw n) (fullLaw n))
    {F : Collision × State n → ℝ} (hF : Integrable F (fullLaw n)) :
    Integrable (fun q => F (S q)) (fullLaw n) ∧ (∫ q, F (S q) ∂fullLaw n) = ∫ q, F q ∂fullLaw n := by
  refine ⟨hS.integrable_comp_of_integrable hF,?_⟩
  have := integral_map hS.measurable.aemeasurable (f := F) (by rw [hS.map_eq]; exact hF.aestronglyMeasurable)
  rw [hS.map_eq] at this
  exact this.symm

/-- The weight of the collisions in one direction. -/
def spinRate (γ : ℝ) (a : ℝ → ℝ) (p : Vel × Direction) : ℝ := ‖p.1‖^γ * (a (angle p.1 p.2) * turnover p.1 p.2)

theorem angle_meas_pair : Measurable (fun p : Vel × Direction => angle p.1 p.2) := by
  unfold angle
  exact Real.measurable_arccos.comp (by fun_prop)

theorem turnover_meas : Measurable (fun p : Vel × Direction => turnover p.1 p.2) := by
  have h := angle_meas_pair
  unfold turnover Tail.half
  exact ((((measurable_const.sub (Real.measurable_cos.comp h)).div_const _).const_mul _)).mul
    (measurable_const.sub ((measurable_const.sub (Real.measurable_cos.comp h)).div_const _))

theorem spinRate_meas {a : ℝ → ℝ} (ha : Measurable a) : Measurable (spinRate γ a) := by
  have h₁ : Measurable (fun p : Vel × Direction => ‖p.1‖^γ) := by fun_prop
  have h₂ : Measurable (fun p : Vel × Direction => a (angle p.1 p.2)) := ha.comp angle_meas_pair
  exact h₁.mul (h₂.mul turnover_meas)

theorem turnover_unit (k : Vel) (σ : Direction) : 0 ≤ turnover k σ ∧ turnover k σ ≤ 1 := by
  have h₁ := Tail.half_nn k σ
  have h₂ := Tail.half_le k σ
  unfold turnover
  constructor
  · nlinarith
  · nlinarith [sq_nonneg (2*Tail.half k σ-1)]

theorem spinRate_bound {a : ℝ → ℝ} {A : ℝ} (haA : ∀ θ, 0 ≤ a θ ∧ a θ ≤ A) (p : Vel × Direction) :
    0 ≤ spinRate γ a p ∧ spinRate γ a p ≤ ‖p.1‖^γ * A := by
  have h₃ := Real.rpow_nonneg (norm_nonneg p.1) γ
  have h₄ := haA (angle p.1 p.2)
  have h₅ := turnover_unit p.1 p.2
  have h₆ : a (angle p.1 p.2) * turnover p.1 p.2 ≤ A :=
    (mul_le_mul h₄.2 h₅.2 h₅.1 (h₄.1.trans h₄.2)).trans (le_of_eq (mul_one A))
  exact ⟨mul_nonneg h₃ (mul_nonneg h₄.1 h₅.1),mul_le_mul_of_nonneg_left h₆ h₃⟩

/-- The collisions of the first two particles in the coordinates state and direction. -/
def spinForce (γ : ℝ) (a : ℝ → ℝ) (L : State (n+2) → ℝ) (x : State (n+2) × Direction) : ℝ :=
  spinRate γ a (x.1 0 - x.1 1,x.2) * L x.1

theorem spinForce_meas {a : ℝ → ℝ} (ha : Measurable a) {L : State (n+2) → ℝ} (hL : Measurable L) :
    Measurable (spinForce γ a L) := by
  have h₁ : Measurable (fun x : State (n+2) × Direction => (x.1 0 - x.1 1,x.2)) := by fun_prop
  have h₂ : Measurable (fun x : State (n+2) × Direction => spinRate γ a (x.1 0 - x.1 1,x.2)) := (spinRate_meas ha).comp h₁
  exact h₂.mul (hL.comp measurable_fst)

theorem spinForce_int (h0 : 0 ≤ γ) (h1 : γ ≤ 1) {a : ℝ → ℝ} (ha : Measurable a) {A : ℝ}
    (haA : ∀ θ, 0 ≤ a θ ∧ a θ ≤ A) {L : State (n+2) → ℝ} (hL : Measurable L) (hi : Integrable L)
    (h0L : ∀ V, cool R V = 0 → L V = 0) :
    Integrable (spinForce γ a L) ((volume : Measure (State (n+2))).prod sphereLaw) := by
  haveI : IsProbabilityMeasure sphereLaw := ⟨sphere_univ⟩
  have hA : 0 ≤ A := (haA 0).1.trans (haA 0).2
  have h₁ : Integrable (fun x : State (n+2) × Direction => (2*(1+R)*A) * L x.1)
      ((volume : Measure (State (n+2))).prod sphereLaw) := (hi.comp_fst sphereLaw).const_mul _
  refine h₁.mono (spinForce_meas ha hL).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  by_cases hV : cool R x.1 = 0
  · simp only [spinForce,h0L _ hV,mul_zero,norm_zero,le_refl]
  · have hb := spinRate_bound (γ := γ) haA (x.1 0 - x.1 1,x.2)
    have hg := calm_gap h0 h1 hV 0 1
    have hc : spinRate γ a (x.1 0 - x.1 1,x.2) ≤ 2*(1+R)*A := hb.2.trans (mul_le_mul_of_nonneg_right hg hA)
    rw [spinForce,norm_mul,norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [Real.norm_of_nonneg hb.1,Real.norm_of_nonneg (hb.1.trans hc)]
    exact hc

theorem spin_join (a : ℝ → ℝ) (L : State (n+2) → ℝ) (q : Collision × State n) :
    spinForce γ a L (join q.1.1 q.2,q.1.2) = spinRate γ a (q.1.1.2,q.1.2) * before L q := by
  have e : join q.1.1 q.2 0 - join q.1.1 q.2 1 = q.1.1.2 := by
    change (q.1.1.1 + (1/2:ℝ) • q.1.1.2) - (q.1.1.1 - (1/2:ℝ) • q.1.1.2) = _
    module
  rw [spinForce]
  simp only [e]
  rfl

/-- The angular mean of the collisions of a pair. -/
theorem spin_mean (h0 : 0 ≤ γ) (h1 : γ ≤ 1) {a : ℝ → ℝ} (ha : Measurable a) {A : ℝ}
    (haA : ∀ θ, 0 ≤ a θ ∧ a θ ≤ A) {L : State (n+2) → ℝ} (hL : Measurable L) (hi : Integrable L)
    (h0L : ∀ V, cool R V = 0 → L V = 0) :
    Integrable (fun q : Collision × State n => spinRate γ a (q.1.1.2,q.1.2) * before L q) (fullLaw n) ∧
    Integrable (fun V : State (n+2) => (∫ σ, spinRate γ a (V 0 - V 1,σ) ∂sphereLaw) * L V) ∧
    (∫ q : Collision × State n, spinRate γ a (q.1.1.2,q.1.2) * before L q ∂fullLaw n) =
      ∫ V : State (n+2), (∫ σ, spinRate γ a (V 0 - V 1,σ) ∂sphereLaw) * L V := by
  haveI : IsProbabilityMeasure sphereLaw := ⟨sphere_univ⟩
  have hp := state_preserving (n := n)
  have hF := spinForce_int h0 h1 ha haA hL hi h0L
  have hin (V : State (n+2)) : (∫ σ, spinForce γ a L (V,σ) ∂sphereLaw) = (∫ σ, spinRate γ a (V 0 - V 1,σ) ∂sphereLaw) * L V := by
    simp only [spinForce]
    rw [integral_mul_const]
  refine ⟨(hp.integrable_comp_of_integrable hF).congr (ae_of_all _ (spin_join a L)),
    hF.integral_prod_left.congr (ae_of_all _ hin),?_⟩
  have h₁ := integral_map hp.measurable.aemeasurable (f := spinForce γ a L)
    (by rw [hp.map_eq]; exact (spinForce_meas ha hL).aestronglyMeasurable)
  rw [hp.map_eq] at h₁
  rw [← integral_congr_ae (ae_of_all _ (spin_join a L)),← h₁,integral_prod _ hF]
  exact integral_congr_ae (ae_of_all _ hin)

theorem spin_total (a : ℝ → ℝ) (k : Vel) : (∫ σ, spinRate γ a (k,σ) ∂sphereLaw) =
    ‖k‖^γ * ∫ σ, a (angle k σ) * turnover k σ ∂sphereLaw := by
  simp only [spinRate]
  rw [integral_const_mul]

/-! ### The drift of the powers -/

/-- The loss and the gain of one particle, after the mean over its partners. -/
def driftPow (γ c₀ c₁ E : ℝ) (m : ℕ) (v : Vel) : ℝ :=
  -((2*c₀)*(‖v‖^γ*(‖v‖^2)^(m+2))) + (2*c₀*(1+2*E))*(‖v‖^2)^(m+2) +
    (12*c₁*mixConst m*E)*(‖v‖^γ*(‖v‖^2)^(m+1))

/-- The drift of the powers of the energies for all states that live where the energy is bounded. -/
def Drifts (γ : ℝ) (b : ℝ → ℝ) : Prop :=
  ∃ r₀ : ℝ, 0 < r₀ ∧ ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ c₁ : ℝ, 0 ≤ c₁ ∧ ∀ (n m : ℕ) (E r : ℝ), 0 ≤ E → r₀ ≤ r →
    ∀ K : Kernel, Kac.Mild K → ∀ Q : Law (n+2), SymmetricProb Q → (∀ V, cool (((n+2 : ℕ) : ℝ)*E) V = 0 → Q V = 0) →
      (∀ q : Collision × State n, before (cool (((n+2 : ℕ) : ℝ)*E)) q ≠ 0 →
        rateAt K q.1 = rateAt (hardCut γ b (ENNReal.ofReal r)) q.1) →
      (∫ q, rateAt K q.1 * (before Q q - after Q q) * (after (pile m (((n+2 : ℕ) : ℝ)*E)) q -
        before (pile m (((n+2 : ℕ) : ℝ)*E)) q) ∂fullLaw n) ≤
        ∫ V, Q V * (cool (((n+2 : ℕ) : ℝ)*E) V * driftPow γ c₀ c₁ E m (V 0))

theorem mixConst_nn (m : ℕ) : 0 ≤ mixConst m := by unfold mixConst; positivity

/-- The loss of the first particle against one partner. -/
def pairLoss (γ : ℝ) (m : ℕ) (v w : Vel) : ℝ := ‖v-w‖^γ*(‖v‖^2)^(m+2)
/-- The gain of the first particle against one partner. -/
def pairGain (γ : ℝ) (m : ℕ) (v w : Vel) : ℝ := ‖v‖^γ*(‖v‖^2)^(m+1)*‖w‖^2
/-- The loss after the mean over the partners. -/
def oneLoss (γ E : ℝ) (m : ℕ) (v : Vel) : ℝ := (‖v‖^γ-(1+2*E))*(‖v‖^2)^(m+2)
/-- The gain after the mean over the partners. -/
def oneGain (γ : ℝ) (m : ℕ) (v : Vel) : ℝ := ‖v‖^γ*(‖v‖^2)^(m+1)

theorem pairLoss_meas : Measurable (Function.uncurry (pairLoss γ m)) := by
  change Measurable fun p : Vel × Vel => ‖p.1-p.2‖^γ*(‖p.1‖^2)^(m+2)
  fun_prop
theorem pairGain_meas : Measurable (Function.uncurry (pairGain γ m)) := by
  change Measurable fun p : Vel × Vel => ‖p.1‖^γ*(‖p.1‖^2)^(m+1)*‖p.2‖^2
  fun_prop
theorem oneLoss_meas : Measurable (fun V : State (n+2) => oneLoss γ E m (V 0)) := by unfold oneLoss; fun_prop
theorem oneGain_meas : Measurable (fun V : State (n+2) => oneGain γ m (V 0)) := by unfold oneGain; fun_prop

theorem pairLoss_bound (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (hR : 0 ≤ R) (V : State (n+2)) (hV : cool R V ≠ 0) (i j : Fin (n+2)) :
    |pairLoss γ m (V i) (V j)| ≤ 2*(1+R)*R^(m+2) := by
  rw [abs_of_nonneg (by unfold pairLoss; positivity)]
  exact mul_le_mul (calm_gap h0 h1 hV i j) (calm_pow hV i _) (by positivity) (by positivity)

theorem pairGain_bound (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (hR : 0 ≤ R) (V : State (n+2)) (hV : cool R V ≠ 0) (i j : Fin (n+2)) :
    |pairGain γ m (V i) (V j)| ≤ (1+R)*R^(m+1)*R := by
  rw [abs_of_nonneg (by unfold pairGain; positivity)]
  exact mul_le_mul (mul_le_mul (calm_speed h0 h1 hV i) (calm_pow hV i _) (by positivity) (by positivity))
    (calm_one hV j) (by positivity) (by positivity)

theorem oneLoss_bound (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (hE : 0 ≤ E) (hR : 0 ≤ R) (V : State (n+2)) (hV : cool R V ≠ 0) :
    |oneLoss γ E m (V 0)| ≤ (1+R+(1+2*E))*R^(m+2) := by
  unfold oneLoss
  rw [abs_mul,abs_of_nonneg (show 0 ≤ (‖V 0‖^2)^(m+2) by positivity)]
  refine mul_le_mul ?_ (calm_pow hV 0 _) (by positivity) (by positivity)
  have h₁ := calm_speed h0 h1 hV 0
  have h₂ := Real.rpow_nonneg (norm_nonneg (V 0)) γ
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem oneGain_bound (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (hR : 0 ≤ R) (V : State (n+2)) (hV : cool R V ≠ 0) :
    |oneGain γ m (V 0)| ≤ (1+R)*R^(m+1) := by
  unfold oneGain
  rw [abs_of_nonneg (by positivity)]
  exact mul_le_mul (calm_speed h0 h1 hV 0) (calm_pow hV 0 _) (by positivity) (by positivity)

theorem mul_left_comm_three (q c a x : ℝ) : q * (c * (a * x)) = a * (q * (c * x)) := by ring

theorem sum_bound {f : Fin (n+1) → ℝ} {C : ℝ} (h : ∀ j, |f j| ≤ C) : |∑ j, f j| ≤ ((n+1 : ℕ) : ℝ) * C := by
  have h₂ := (Finset.abs_sum_le_sum_abs f Finset.univ).trans (Finset.sum_le_sum fun j _ => h j)
  rwa [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h₂

theorem loss_mean (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (hE : 0 ≤ E) (hQ : SymmetricProb Q) (m : ℕ) :
    (∫ V, Q V * (cool (((n+2 : ℕ) : ℝ)*E) V * oneLoss γ E m (V 0))) ≤
      ∫ V, Q V * (cool (((n+2 : ℕ) : ℝ)*E) V * pairLoss γ m (V 0) (V 1)) := by
  have hR : 0 ≤ ((n+2 : ℕ) : ℝ)*E := by positivity
  have hN : (0:ℝ) < ((n+1 : ℕ) : ℝ) := by positivity
  have hps := partner_sum (R := ((n+2 : ℕ) : ℝ)*E) hQ (pairLoss_meas (γ := γ) (m := m)) _ (pairLoss_bound h0 h1 hR)
  generalize hRdef : ((n+2 : ℕ) : ℝ)*E = R at *
  have h₁ : (∫ V, Q V * (cool R V * (((n+1 : ℕ) : ℝ) * oneLoss γ E m (V 0)))) ≤
      ∫ V, Q V * (cool R V * ∑ j : Fin (n+1), pairLoss γ m (V 0) (V j.succ)) := by
    refine calm_mono hQ (oneLoss_meas.const_mul _) (Finset.measurable_sum _ fun j _ => two_meas pairLoss_meas 0 j.succ)
      (((n+1 : ℕ) : ℝ) * ((1+R+(1+2*E))*R^(m+2)) + ((n+1 : ℕ) : ℝ) * (2*(1+R)*R^(m+2))) (fun V hV => ⟨?_,?_⟩) fun V hV => ?_
    · rw [abs_mul,abs_of_pos hN]
      have := mul_le_mul_of_nonneg_left (oneLoss_bound (m := m) h0 h1 hE hR V hV) hN.le
      have h₃ : 0 ≤ ((n+1 : ℕ) : ℝ) * (2*(1+R)*R^(m+2)) := by positivity
      linarith
    · have h₂ := sum_bound fun j : Fin (n+1) => pairLoss_bound (m := m) h0 h1 hR V hV 0 j.succ
      have h₃ : 0 ≤ ((n+1 : ℕ) : ℝ) * ((1+R+(1+2*E))*R^(m+2)) := by positivity
      linarith
    · have h₂ := mul_le_mul_of_nonneg_right (partner_speed h0 h1 hE (by rw [hRdef]; exact hV))
        (show 0 ≤ (‖V 0‖^2)^(m+2) by positivity)
      rw [Finset.sum_mul] at h₂
      unfold oneLoss pairLoss
      rw [← mul_assoc]
      exact h₂
  rw [← hps] at h₁
  have e : (∫ V, Q V * (cool R V * (((n+1 : ℕ) : ℝ) * oneLoss γ E m (V 0)))) =
      ((n+1 : ℕ) : ℝ) * ∫ V, Q V * (cool R V * oneLoss γ E m (V 0)) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun V => mul_left_comm_three _ _ _ _)
  rw [e] at h₁
  exact le_of_mul_le_mul_left h₁ hN

theorem gain_mean (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (hE : 0 ≤ E) (hQ : SymmetricProb Q) (m : ℕ) :
    (∫ V, Q V * (cool (((n+2 : ℕ) : ℝ)*E) V * pairGain γ m (V 0) (V 1))) ≤
      2*E*(∫ V, Q V * (cool (((n+2 : ℕ) : ℝ)*E) V * oneGain γ m (V 0))) := by
  have hR : 0 ≤ ((n+2 : ℕ) : ℝ)*E := by positivity
  have hN : (0:ℝ) < ((n+1 : ℕ) : ℝ) := by positivity
  have hps := partner_sum (R := ((n+2 : ℕ) : ℝ)*E) hQ (pairGain_meas (γ := γ) (m := m)) _ (pairGain_bound h0 h1 hR)
  generalize hRdef : ((n+2 : ℕ) : ℝ)*E = R at *
  have h₁ : (∫ V, Q V * (cool R V * ∑ j : Fin (n+1), pairGain γ m (V 0) (V j.succ))) ≤
      ∫ V, Q V * (cool R V * ((((n+1 : ℕ) : ℝ) * (2*E)) * oneGain γ m (V 0))) := by
    refine calm_mono hQ (Finset.measurable_sum _ fun j _ => two_meas pairGain_meas 0 j.succ) (oneGain_meas.const_mul _)
      ((((n+1 : ℕ) : ℝ) * (2*E)) * ((1+R)*R^(m+1)) + ((n+1 : ℕ) : ℝ) * ((1+R)*R^(m+1)*R)) (fun V hV => ⟨?_,?_⟩) fun V hV => ?_
    · have h₂ := sum_bound fun j : Fin (n+1) => pairGain_bound (m := m) h0 h1 hR V hV 0 j.succ
      have h₃ : 0 ≤ (((n+1 : ℕ) : ℝ) * (2*E)) * ((1+R)*R^(m+1)) := by positivity
      linarith
    · rw [abs_mul,abs_of_nonneg (show 0 ≤ ((n+1 : ℕ) : ℝ) * (2*E) by positivity)]
      have := mul_le_mul_of_nonneg_left (oneGain_bound (m := m) h0 h1 hR V hV) (show 0 ≤ ((n+1 : ℕ) : ℝ) * (2*E) by positivity)
      have h₃ : 0 ≤ ((n+1 : ℕ) : ℝ) * ((1+R)*R^(m+1)*R) := by positivity
      linarith
    · have h₂ := mul_le_mul_of_nonneg_left (partner_energy hE (by rw [hRdef]; exact hV))
        (show 0 ≤ ‖V 0‖^γ*(‖V 0‖^2)^(m+1) by positivity)
      rw [Finset.mul_sum] at h₂
      unfold pairGain oneGain
      linarith
  rw [← hps] at h₁
  have e : (∫ V, Q V * (cool R V * ((((n+1 : ℕ) : ℝ) * (2*E)) * oneGain γ m (V 0)))) =
      ((n+1 : ℕ) : ℝ) * (2*E*∫ V, Q V * (cool R V * oneGain γ m (V 0))) := by
    have e₀ : ((n+1 : ℕ) : ℝ) * (2*E*∫ V, Q V * (cool R V * oneGain γ m (V 0))) =
        (((n+1 : ℕ) : ℝ)*(2*E)) * ∫ V, Q V * (cool R V * oneGain γ m (V 0)) := (mul_assoc _ _ _).symm
    rw [e₀,← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun V => mul_left_comm_three _ _ _ _)
  rw [e] at h₁
  exact le_of_mul_le_mul_left h₁ hN

theorem pair_split (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (hR : 0 ≤ R) (c₀ d : ℝ) (hQ : SymmetricProb Q) (m : ℕ) :
    (∫ V, Q V * (cool R V * (-(c₀*(‖V 0 - V 1‖^γ*((‖V 0‖^2)^(m+2) + (‖V 1‖^2)^(m+2)))) +
      d*(3*(‖V 0‖^γ*(‖V 0‖^2)^(m+1)*‖V 1‖^2 + ‖V 1‖^γ*(‖V 1‖^2)^(m+1)*‖V 0‖^2))))) =
      -(2*c₀)*(∫ V, Q V * (cool R V * pairLoss γ m (V 0) (V 1))) + (6*d)*(∫ V, Q V * (cool R V * pairGain γ m (V 0) (V 1))) := by
  have i₁ (i j : Fin (n+2)) := calm_int (R := R) hQ (two_meas (pairLoss_meas (γ := γ) (m := m)) i j) _
    fun V hV => pairLoss_bound h0 h1 hR V hV i j
  have i₂ (i j : Fin (n+2)) := calm_int (R := R) hQ (two_meas (pairGain_meas (γ := γ) (m := m)) i j) _
    fun V hV => pairGain_bound h0 h1 hR V hV i j
  have e (V : State (n+2)) : Q V * (cool R V * (-(c₀*(‖V 0 - V 1‖^γ*((‖V 0‖^2)^(m+2) + (‖V 1‖^2)^(m+2)))) +
      d*(3*(‖V 0‖^γ*(‖V 0‖^2)^(m+1)*‖V 1‖^2 + ‖V 1‖^γ*(‖V 1‖^2)^(m+1)*‖V 0‖^2)))) =
      (-c₀*(Q V * (cool R V * pairLoss γ m (V 0) (V 1))) + -c₀*(Q V * (cool R V * pairLoss γ m (V 1) (V 0)))) +
      ((3*d)*(Q V * (cool R V * pairGain γ m (V 0) (V 1))) + (3*d)*(Q V * (cool R V * pairGain γ m (V 1) (V 0)))) := by
    unfold pairLoss pairGain
    rw [norm_sub_rev (V 1) (V 0)]
    ring
  simp_rw [e]
  have j₁ : Integrable (fun V => -c₀*(Q V * (cool R V * pairLoss γ m (V 0) (V 1))) + -c₀*(Q V * (cool R V * pairLoss γ m (V 1) (V 0)))) :=
    ((i₁ 0 1).const_mul (-c₀)).add ((i₁ 1 0).const_mul (-c₀))
  have j₂ : Integrable (fun V => (3*d)*(Q V * (cool R V * pairGain γ m (V 0) (V 1))) + (3*d)*(Q V * (cool R V * pairGain γ m (V 1) (V 0)))) :=
    ((i₂ 0 1).const_mul (3*d)).add ((i₂ 1 0).const_mul (3*d))
  rw [integral_add j₁ j₂,integral_add ((i₁ 0 1).const_mul (-c₀)) ((i₁ 1 0).const_mul (-c₀)),
    integral_add ((i₂ 0 1).const_mul (3*d)) ((i₂ 1 0).const_mul (3*d)),
    integral_const_mul,integral_const_mul,integral_const_mul,integral_const_mul,
    calm_swap hQ pairLoss_meas,calm_swap hQ pairGain_meas]
  ring

theorem one_split (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (hE : 0 ≤ E) (hR : 0 ≤ R) (c₀ c₁ : ℝ) (hQ : SymmetricProb Q) (m : ℕ) :
    (∫ V, Q V * (cool R V * driftPow γ c₀ c₁ E m (V 0))) =
      -(2*c₀)*(∫ V, Q V * (cool R V * oneLoss γ E m (V 0))) +
        (6*(c₁*mixConst m))*(2*E*∫ V, Q V * (cool R V * oneGain γ m (V 0))) := by
  have k₁ := calm_int (R := R) hQ (oneLoss_meas (γ := γ) (E := E) (m := m)) _ fun V hV => oneLoss_bound h0 h1 hE hR V hV
  have k₂ := calm_int (R := R) hQ (oneGain_meas (γ := γ) (m := m)) _ fun V hV => oneGain_bound h0 h1 hR V hV
  have e (V : State (n+2)) : Q V * (cool R V * driftPow γ c₀ c₁ E m (V 0)) =
      -(2*c₀)*(Q V * (cool R V * oneLoss γ E m (V 0))) + (6*(c₁*mixConst m)*(2*E))*(Q V * (cool R V * oneGain γ m (V 0))) := by
    unfold driftPow oneLoss oneGain
    ring
  simp_rw [e]
  rw [integral_add (k₁.const_mul _) (k₂.const_mul _),integral_const_mul,integral_const_mul]
  ring

/-- All partners together. -/
theorem partner_drift (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (hE : 0 ≤ E) {c₀ c₁ : ℝ} (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁)
    (hQ : SymmetricProb Q) (m : ℕ) :
    (∫ V, Q V * (cool (((n+2 : ℕ) : ℝ)*E) V * (-(c₀*(‖V 0 - V 1‖^γ*((‖V 0‖^2)^(m+2) + (‖V 1‖^2)^(m+2)))) +
      c₁*mixConst m*(3*(‖V 0‖^γ*(‖V 0‖^2)^(m+1)*‖V 1‖^2 + ‖V 1‖^γ*(‖V 1‖^2)^(m+1)*‖V 0‖^2))))) ≤
    ∫ V, Q V * (cool (((n+2 : ℕ) : ℝ)*E) V * driftPow γ c₀ c₁ E m (V 0)) := by
  have hR : 0 ≤ ((n+2 : ℕ) : ℝ)*E := by positivity
  have hD := mixConst_nn m
  rw [pair_split h0 h1 hR c₀ (c₁*mixConst m) hQ m,one_split h0 h1 hE hR c₀ c₁ hQ m]
  have h₁ := mul_le_mul_of_nonneg_left (loss_mean h0 h1 hE hQ m) (show 0 ≤ 2*c₀ by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (gain_mean h0 h1 hE hQ m) (show 0 ≤ 6*(c₁*mixConst m) by positivity)
  linarith

end Kinetic.NoCut
end
