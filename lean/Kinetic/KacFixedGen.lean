module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacFixedJump
public import Kinetic.KacFixedPair

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac.Fixed
open Flow

/-! The generator as an operator on `L¹`, and the contraction. -/

variable {n : ℕ} {B : Kernel}

theorem pair_integral (hB : Mild B) (i j : Fin (n+2)) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : State (n+2) × State (n+2) → E}
    (hG : AEStronglyMeasurable G (pairLaw B i j)) : (∫ z, G z ∂pairLaw B i j) = ∫ x, pace B i j x • G (x.1,hop i j x) ∂mixed n := by
  unfold pairLaw at hG ⊢
  rw [integral_map (move_meas i j).aemeasurable hG,
    integral_withDensity_eq_integral_toReal_smul (pace_meas hB i j).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  beta_reduce
  have : 0 ≤ pace B i j x := hB.nonneg _ _
  rw [ENNReal.toReal_ofReal this]

/-- The collisions of one pair. -/
def hit (B : Kernel) (i j : Fin (n+2)) (F : State (n+2) → ℂ) (V : State (n+2)) : ℂ :=
  ∫ σ, (pace B i j (V,σ) : ℂ) * (F (hop i j (V,σ)) - F V) ∂sphereLaw

def kick (B : Kernel) (i j : Fin (n+2)) (F : State (n+2) → ℂ) (x : State (n+2) × Direction) : ℂ :=
  (pace B i j x : ℂ) * (F (hop i j x) - F x.1)

theorem first_int {E : Type*} [NormedAddCommGroup E] {F : State (n+2) → E} (hF : Integrable F) : Integrable (fun x : State (n+2) × Direction => F x.1) (mixed n) := by
  haveI := sphere_one
  exact (measurePreserving_fst (μ := (volume : Measure (State (n+2)))) (ν := sphereLaw)).integrable_comp_of_integrable hF

theorem first_integral {F : State (n+2) → ℝ} (hF : Integrable F) : (∫ x : State (n+2) × Direction, F x.1 ∂mixed n) = ∫ V, F V := by
  haveI := sphere_one
  have h := measurePreserving_fst (μ := (volume : Measure (State (n+2)))) (ν := sphereLaw)
  have := integral_map h.measurable.aemeasurable (f := F) (by rw [h.map_eq]; exact hF.aestronglyMeasurable)
  rw [h.map_eq] at this
  exact this.symm

theorem kick_int (hB : Mild B) {i j : Fin (n+2)} (h : i ≠ j) {F : State (n+2) → ℂ} (hF : Integrable F) : Integrable (kick B i j F) (mixed n) := by
  obtain ⟨C,hC⟩ := hB.bdd
  have a := (hop_preserving h).integrable_comp_of_integrable hF
  refine (a.sub (first_int hF)).bdd_mul (c := C) (Complex.measurable_ofReal.comp (pace_meas hB i j)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  simp only [Function.comp_apply,Complex.norm_real]
  exact (Real.norm_of_nonneg (hB.nonneg _ _)).le.trans (hC _ _)

theorem hit_int (hB : Mild B) {i j : Fin (n+2)} (h : i ≠ j) {F : State (n+2) → ℂ} (hF : Integrable F) : Integrable (hit B i j F) := by
  haveI := sphere_one
  exact (kick_int hB h hF).integral_prod_left

theorem kick_fiber (hB : Mild B) {i j : Fin (n+2)} (h : i ≠ j) {F : State (n+2) → ℂ} (hF : Integrable F) :
    ∀ᵐ V, Integrable (fun σ => kick B i j F (V,σ)) sphereLaw := by
  haveI := sphere_one
  exact (kick_int hB h hF).prod_right_ae

theorem hit_congr {i j : Fin (n+2)} (h : i ≠ j) {F F' : State (n+2) → ℂ} (hF : F =ᵐ[volume] F') : hit B i j F =ᵐ[volume] hit B i j F' := by
  haveI := sphere_one
  have h₁ : ∀ᵐ x ∂mixed n, F (hop i j x) = F' (hop i j x) := (hop_preserving h).quasiMeasurePreserving.ae_eq_comp hF
  filter_upwards [hF,Measure.ae_ae_of_ae_prod h₁] with V a b
  refine integral_congr_ae ?_
  filter_upwards [b] with σ c
  rw [a,c]

theorem hit_add (hB : Mild B) {i j : Fin (n+2)} (h : i ≠ j) {F F' : State (n+2) → ℂ} (hF : Integrable F) (hF' : Integrable F') :
    hit B i j (F+F') =ᵐ[volume] hit B i j F + hit B i j F' := by
  filter_upwards [kick_fiber hB h hF,kick_fiber hB h hF'] with V a b
  change _ = (∫ σ, kick B i j F (V,σ) ∂sphereLaw) + ∫ σ, kick B i j F' (V,σ) ∂sphereLaw
  rw [← integral_add a b]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  simp only [kick,Pi.add_apply]; ring

theorem hit_smul (i j : Fin (n+2)) (c : ℂ) (F : State (n+2) → ℂ) : hit B i j (c•F) = c • hit B i j F := by
  funext V
  simp only [hit,Pi.smul_apply,smul_eq_mul]
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  ring

theorem exchange_norm (hB : Mild B) {i j : Fin (n+2)} (h : i ≠ j) {F : State (n+2) → ℂ} (hF : StronglyMeasurable F) :
    (∫ x, pace B i j x * ‖F (hop i j x)‖ ∂mixed n) = ∫ x, pace B i j x * ‖F x.1‖ ∂mixed n := by
  have h₁ := pair_integral hB i j (G := fun z => ‖F z.2‖) (hF.measurable.norm.comp measurable_snd).aestronglyMeasurable
  have h₂ := pair_integral hB i j (G := fun z => ‖F z.1‖) (hF.measurable.norm.comp measurable_fst).aestronglyMeasurable
  simp only [smul_eq_mul] at h₁ h₂
  rw [← h₁,← h₂]
  have := integral_map (μ := pairLaw B i j) measurable_swap.aemeasurable (f := fun z => ‖F z.1‖) (hF.measurable.norm.comp measurable_fst).aestronglyMeasurable
  rw [pair_sym hB h] at this
  exact this.symm

/-- The bound behind the contraction. -/
theorem hit_plus (hB : Mild B) {i j : Fin (n+2)} (h : i ≠ j) {β : ℝ} (hβ : ∀ k σ, B k σ ≤ β) {F : State (n+2) → ℂ} (hm : StronglyMeasurable F) (hF : Integrable F) :
    (∫ V, ‖hit B i j F V + (β:ℂ) * F V‖) ≤ β * ∫ V, ‖F V‖ := by
  haveI := sphere_one
  let k (x : State (n+2) × Direction) : ℂ := kick B i j F x + (β:ℂ) * F x.1
  have hk : Integrable k (mixed n) := (kick_int hB h hF).add ((first_int hF).const_mul _)
  have e₁ : ∀ᵐ V, hit B i j F V + (β:ℂ) * F V = ∫ σ, k (V,σ) ∂sphereLaw := by
    filter_upwards [kick_fiber hB h hF] with V a
    simp only [k]
    rw [integral_add a (integrable_const _),integral_const,probReal_univ,one_smul]; rfl
  have hp0 (x : State (n+2) × Direction) : 0 ≤ pace B i j x := hB.nonneg _ _
  have hp1 (x : State (n+2) × Direction) : pace B i j x ≤ β := hβ _ _
  have hpm := (pace_meas (n := n) hB i j)
  have i₁ : Integrable (fun x => pace B i j x * ‖F (hop i j x)‖) (mixed n) :=
    (((hop_preserving h).integrable_comp_of_integrable hF).norm).bdd_mul (c := β) hpm.aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (hp0 x)]; exact hp1 x)
  have i₂ : Integrable (fun x : State (n+2) × Direction => pace B i j x * ‖F x.1‖) (mixed n) :=
    (first_int hF).norm.bdd_mul (c := β) hpm.aestronglyMeasurable (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (hp0 x)]; exact hp1 x)
  have i₃ : Integrable (fun x : State (n+2) × Direction => β * ‖F x.1‖) (mixed n) := (first_int hF).norm.const_mul _
  calc (∫ V, ‖hit B i j F V + (β:ℂ) * F V‖) = ∫ V, ‖∫ σ, k (V,σ) ∂sphereLaw‖ := integral_congr_ae (e₁.mono fun V hV => by beta_reduce; rw [hV])
    _ ≤ ∫ V, ∫ σ, ‖k (V,σ)‖ ∂sphereLaw := integral_mono hk.integral_prod_left.norm hk.norm.integral_prod_left fun V => norm_integral_le_integral_norm _
    _ = ∫ x, ‖k x‖ ∂mixed n := (integral_prod _ hk.norm).symm
    _ ≤ ∫ x, (pace B i j x * ‖F (hop i j x)‖ + (β * ‖F x.1‖ - pace B i j x * ‖F x.1‖)) ∂mixed n := by
      refine integral_mono hk.norm (i₁.add (i₃.sub i₂)) fun x => ?_
      have e : k x = (pace B i j x : ℂ) * F (hop i j x) + ((β - pace B i j x : ℝ) : ℂ) * F x.1 := by
        simp only [k,kick]; push_cast; ring
      beta_reduce
      rw [e]
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg (hp0 x),Real.norm_of_nonneg (sub_nonneg.mpr (hp1 x))]
      ring
    _ = β * ∫ V, ‖F V‖ := by
      have h₄ := integral_add i₁ (i₃.sub i₂)
      simp only [Pi.sub_apply] at h₄
      rw [h₄,integral_sub i₃ i₂,exchange_norm hB h hm,integral_const_mul,first_integral hF.norm]
      ring

/-- The collisions of one pair as an operator. -/
def hitOp (hB : Mild B) {i j : Fin (n+2)} (h : i ≠ j) : Lp ℂ 1 (volume : Measure (State (n+2))) →L[ℂ] Lp ℂ 1 (volume : Measure (State (n+2))) :=
  LinearMap.mkContinuous
    { toFun := fun F => (hit_int hB h (L1.integrable_coeFn F)).toL1 _
      map_add' := fun F F' => by
        ext1
        filter_upwards [Integrable.coeFn_toL1 (hit_int hB h (L1.integrable_coeFn (F+F'))),Lp.coeFn_add ((hit_int hB h (L1.integrable_coeFn F)).toL1 _) ((hit_int hB h (L1.integrable_coeFn F')).toL1 _),
          Integrable.coeFn_toL1 (hit_int hB h (L1.integrable_coeFn F)),Integrable.coeFn_toL1 (hit_int hB h (L1.integrable_coeFn F')),
          hit_congr (B := B) h (Lp.coeFn_add F F'),hit_add hB h (L1.integrable_coeFn F) (L1.integrable_coeFn F')] with V a b c d e f
        rw [a,b,Pi.add_apply,c,d,e,f]; rfl
      map_smul' := fun c F => by
        ext1
        filter_upwards [Integrable.coeFn_toL1 (hit_int hB h (L1.integrable_coeFn (c•F))),Lp.coeFn_smul c ((hit_int hB h (L1.integrable_coeFn F)).toL1 _),
          Integrable.coeFn_toL1 (hit_int hB h (L1.integrable_coeFn F)),hit_congr (B := B) h (Lp.coeFn_smul c F)] with V a b d e
        rw [a,RingHom.id_apply,b,Pi.smul_apply,d,e,hit_smul]; rfl } (2 * hB.bdd.choose) fun F => by
    have hC := hB.bdd.choose_spec
    set C := hB.bdd.choose
    have hC0 : 0 ≤ C := (hB.nonneg 0 ⟨EuclideanSpace.single 0 1,by simp⟩).trans (hC 0 _)
    change ‖(hit_int hB h (L1.integrable_coeFn F)).toL1 _‖ ≤ _
    rw [L1.norm_eq_integral_norm,L1.norm_eq_integral_norm]
    have hF := L1.integrable_coeFn F
    have hH := hit_int hB h hF
    have h₁ := hit_plus hB h hC (Lp.stronglyMeasurable F) hF
    calc (∫ V, ‖(hH.toL1 _) V‖) = ∫ V, ‖hit B i j F V‖ := integral_congr_ae (hH.coeFn_toL1.mono fun V hV => by beta_reduce; rw [hV])
      _ ≤ ∫ V, (‖hit B i j F V + (C:ℂ) * F V‖ + C * ‖F V‖) := by
        refine integral_mono hH.norm ((hH.add (hF.const_mul _)).norm.add (hF.norm.const_mul _)) fun V => ?_
        have := norm_sub_le (hit B i j F V + (C:ℂ) * F V) ((C:ℂ) * F V)
        rw [add_sub_cancel_right,norm_mul (C:ℂ),Complex.norm_real,Real.norm_of_nonneg hC0] at this
        exact this
      _ ≤ 2*C*∫ V, ‖F V‖ := by
        have h₄ := integral_add (hH.add (hF.const_mul (C:ℂ))).norm (hF.norm.const_mul C)
        simp only [Pi.add_apply] at h₄
        rw [h₄,integral_const_mul]
        linarith

theorem hitOp_coe (hB : Mild B) {i j : Fin (n+2)} (h : i ≠ j) (F : Lp ℂ 1 (volume : Measure (State (n+2)))) : hitOp hB h F =ᵐ[volume] hit B i j F :=
  Integrable.coeFn_toL1 (hit_int hB h (L1.integrable_coeFn F))

theorem hitOp_plus (hB : Mild B) {i j : Fin (n+2)} (h : i ≠ j) {β : ℝ} (hβ : ∀ k σ, B k σ ≤ β) (F : Lp ℂ 1 (volume : Measure (State (n+2)))) :
    ‖hitOp hB h F + (β:ℂ) • F‖ ≤ β * ‖F‖ := by
  rw [L1.norm_eq_integral_norm,L1.norm_eq_integral_norm]
  refine le_trans (le_of_eq (integral_congr_ae ?_)) (hit_plus hB h hβ (Lp.stronglyMeasurable F) (L1.integrable_coeFn F))
  filter_upwards [Lp.coeFn_add (hitOp hB h F) ((β:ℂ) • F),Lp.coeFn_smul (β:ℂ) F,hitOp_coe hB h F] with V a b c
  rw [a,Pi.add_apply,b,c]; rfl

theorem run_sum {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (s : Finset ι) (f : ι → E →L[ℂ] E) (u : E) :
    (∑ i ∈ s, f i) u = ∑ i ∈ s, f i u := map_sum (ContinuousLinearMap.apply ℂ E u) f s

/-- The generator. -/
def total (hB : Mild B) : Lp ℂ 1 (volume : Measure (State (n+2))) →L[ℂ] Lp ℂ 1 (volume : Measure (State (n+2))) :=
  ((front n : ℝ) : ℂ) • ∑ i, ∑ j, if h : i < j then hitOp hB h.ne else 0

/-- An operator with `‖Q + a‖ ≤ a` generates contractions. -/
theorem exp_contract {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {Q : E →L[ℂ] E} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ u, ‖Q u + (a:ℂ) • u‖ ≤ a * ‖u‖) {t : ℝ} (ht : 0 ≤ t) : ‖NormedSpace.exp (t • Q)‖ ≤ 1 := by
  let P : E →L[ℂ] E := t • (Q + (a:ℂ) • 1)
  have hP : ‖P‖ ≤ t*a := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
    change ‖t • (Q u + (a:ℂ) • u)‖ ≤ _
    rw [norm_smul,Real.norm_of_nonneg ht,mul_assoc]
    exact mul_le_mul_of_nonneg_left (h u) ht
  have hexp : ‖NormedSpace.exp P‖ ≤ Real.exp (t*a) := by
    rw [← (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) P).tsum_eq]
    have hs : HasSum (fun k : ℕ => (t*a)^k/k.factorial) (Real.exp (t*a)) := by
      rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (t*a)
    refine tsum_of_norm_bounded hs fun k => ?_
    have h₁ : ‖P^k‖ ≤ (t*a)^k := by
      induction k with
      | zero => rw [pow_zero,pow_zero]; exact ContinuousLinearMap.norm_id_le
      | succ k ih =>
        rw [pow_succ,pow_succ]
        exact (norm_mul_le _ _).trans (mul_le_mul ih hP (norm_nonneg _) (by positivity))
    rw [norm_smul,norm_inv,Complex.norm_natCast,inv_mul_eq_div]
    exact div_le_div_of_nonneg_right h₁ (by positivity)
  have e : t • Q = P + (-(t*a) : ℝ) • (1 : E →L[ℂ] E) := by
    ext u
    change t • Q u = t • (Q u + (a:ℂ) • u) + (-(t*a)) • u
    rw [Complex.coe_smul,smul_add,smul_smul]; module
  have hc : Commute P ((-(t*a) : ℝ) • (1 : E →L[ℂ] E)) := (Commute.one_right P).smul_right _
  have h1 : NormedSpace.exp ((-(t*a) : ℝ) • (1 : E →L[ℂ] E)) = Real.exp (-(t*a)) • (1 : E →L[ℂ] E) := by
    have := NormedSpace.algebraMap_exp_comm (𝕂 := ℝ) (𝔸 := E →L[ℂ] E) (-(t*a))
    rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one] at this
    rw [← this,Real.exp_eq_exp_ℝ]
  let : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ _
  rw [e,NormedSpace.exp_add_of_commute hc,h1,mul_smul_comm,mul_one,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
  calc Real.exp (-(t*a)) * ‖NormedSpace.exp P‖ ≤ Real.exp (-(t*a)) * Real.exp (t*a) := mul_le_mul_of_nonneg_left hexp (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]

theorem total_contract (hB : Mild B) {t : ℝ} (ht : 0 ≤ t) : ‖NormedSpace.exp (t • total (n := n) hB)‖ ≤ 1 := by
  obtain ⟨C,hC⟩ := hB.bdd
  have hC0 : 0 ≤ C := (hB.nonneg 0 ⟨EuclideanSpace.single 0 1,by simp⟩).trans (hC 0 _)
  let w (i j : Fin (n+2)) : ℝ := if i < j then C else 0
  have hw (i j) : 0 ≤ w i j := by simp only [w]; split_ifs <;> [exact hC0; exact le_rfl]
  refine exp_contract (a := front n * ∑ i, ∑ j, w i j) (mul_nonneg (front n).coe_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hw i j)) (fun F => ?_) ht
  have e : total hB F + (((front n : ℝ) * ∑ i, ∑ j, w i j : ℝ) : ℂ) • F =
      ((front n : ℝ) : ℂ) • ∑ i, ∑ j, ((if h : i < j then hitOp hB h.ne else 0 : Lp ℂ 1 (volume : Measure (State (n+2))) →L[ℂ] _) F + (w i j : ℂ) • F) := by
    have h₁ : total hB F = ((front n : ℝ) : ℂ) • ∑ i, ∑ j, (if h : i < j then hitOp hB h.ne else 0 : Lp ℂ 1 (volume : Measure (State (n+2))) →L[ℂ] _) F := by
      unfold total
      change ((front n : ℝ) : ℂ) • ((∑ i, ∑ j, if h : i < j then hitOp hB h.ne else 0 : Lp ℂ 1 (volume : Measure (State (n+2))) →L[ℂ] Lp ℂ 1 (volume : Measure (State (n+2)))) F) = _
      rw [run_sum]; simp_rw [run_sum]
    rw [h₁]
    simp_rw [Finset.sum_add_distrib,← Finset.sum_smul]
    rw [smul_add,smul_smul]
    push_cast; rfl
  rw [e,norm_smul,Complex.norm_real,Real.norm_of_nonneg (front n).coe_nonneg,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (front n).coe_nonneg
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  by_cases h : i < j
  · simp only [dif_pos h,w,if_pos h]
    exact hitOp_plus hB h.ne hC F
  · simp only [dif_neg h,w,if_neg h]
    simp

end Kinetic.Kac.Fixed
end
