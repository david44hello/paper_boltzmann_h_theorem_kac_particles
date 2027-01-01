module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacPair
public import Kinetic.KacDens

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac
variable {n N : ℕ}

theorem young_kl {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (t : ℝ) :
    x * t ≤ y * InformationTheory.klFun (x/y) + y * (Real.exp t - 1) := by
  have h : (x/y) * t ≤ InformationTheory.klFun (x/y) + (Real.exp t - 1) := by
    have hr : 0 ≤ x/y := div_nonneg hx hy.le
    unfold InformationTheory.klFun
    rcases hr.eq_or_lt with h0 | h0
    · rw [← h0]
      simp [Real.exp_nonneg]
    · have h₁ := Real.add_one_le_exp (t - Real.log (x/y))
      rw [Real.exp_sub,Real.exp_log h0,le_div_iff₀ h0] at h₁
      nlinarith
  have := mul_le_mul_of_nonneg_left h hy.le
  calc x * t = y * (x/y*t) := by field_simp
    _ ≤ _ := this
    _ = _ := by ring

/-- The entropy inequality for bounded functions. -/
theorem gibbs {X : Type*} [MeasurableSpace X] {μ : Measure X} {Q G : X → ℝ} (hQ : Integrable Q μ)
    (hG : Integrable G μ) (hmQ : Measurable Q) (hmG : Measurable G) (hQ0 : ∀ x, 0 ≤ Q x) (hG0 : ∀ x, 0 < G x) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : (∫⁻ x, relativePoint (Q x) (G x) ∂μ) ≤ ENNReal.ofReal R) {Φ : X → ℝ} (hΦ : Measurable Φ) {c : ℝ}
    (hc : ∀ x, |Φ x| ≤ c) : (∫ x, Φ x * Q x ∂μ) ≤ R + ∫ x, (Real.exp (Φ x) - 1) * G x ∂μ := by
  let K (x : X) := G x * InformationTheory.klFun (Q x / G x)
  have hK0 (x) : 0 ≤ K x := mul_nonneg (hG0 x).le (InformationTheory.klFun_nonneg (div_nonneg (hQ0 x) (hG0 x).le))
  have hKm : Measurable K := hmG.mul (InformationTheory.continuous_klFun.measurable.comp (hmQ.div hmG))
  have he (x) : relativePoint (Q x) (G x) = ENNReal.ofReal (K x) := by rw [relativePoint,if_neg (hG0 x).ne']
  simp_rw [he] at hR
  have hKi : Integrable K μ := ⟨hKm.aestronglyMeasurable,by
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hK0)]; exact hR.trans_lt ENNReal.ofReal_lt_top⟩
  have hKR : (∫ x, K x ∂μ) ≤ R := by
    rw [← ofReal_integral_eq_lintegral_ofReal hKi (ae_of_all _ hK0)] at hR
    exact (ENNReal.ofReal_le_ofReal_iff hR0).mp hR
  have h₁ : Integrable (fun x => Φ x * Q x) μ :=
    hQ.bdd_mul (c := c) hΦ.aestronglyMeasurable (ae_of_all _ hc)
  have h₂ : Integrable (fun x => (Real.exp (Φ x) - 1) * G x) μ :=
    hG.bdd_mul (c := Real.exp c + 1) ((hΦ.exp.sub_const 1).aestronglyMeasurable) (ae_of_all _ fun x => by
      have := Real.exp_le_exp.mpr (abs_le.mp (hc x)).2
      have := Real.exp_pos (Φ x)
      exact abs_le.mpr ⟨by linarith [Real.exp_pos c],by linarith⟩)
  refine (integral_mono h₁ (hKi.add h₂) fun x => ?_).trans ?_
  · have := young_kl (hQ0 x) (hG0 x) (Φ x)
    simp only [Pi.add_apply,K]
    linarith
  · have e : (∫ x, (K + fun x => (Real.exp (Φ x) - 1) * G x) x ∂μ) =
        (∫ x, K x ∂μ) + ∫ x, (Real.exp (Φ x) - 1) * G x ∂μ := integral_add hKi h₂
    rw [e]
    linarith

/-! ### Permutations of the particles -/

theorem perm_volume (π : Equiv.Perm (Fin N)) : MeasurePreserving (fun V : State N => V ∘ π) volume volume := by
  have h := (volume_measurePreserving_piCongrLeft (fun _ : Fin N => Vel) π).symm
  have e : ((MeasurableEquiv.piCongrLeft (fun _ : Fin N => Vel) π).symm : State N → State N) = fun V => V ∘ π := by
    funext V i
    rfl
  rwa [e] at h

theorem perm_law {Q : Law N} (hQ : SymmetricProb Q) (π : Equiv.Perm (Fin N)) {F : State N → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ V, F (V ∘ π) ∂lawOf Q) = ∫⁻ V, F V ∂lawOf Q := by
  have hm := hQ.1.ennreal_ofReal
  have hp := perm_volume (N := N) π
  unfold lawOf
  have h₁ := lintegral_withDensity_eq_lintegral_mul (volume : Measure (State N)) hm (hF.comp hp.measurable)
  refine h₁.trans ?_
  rw [lintegral_withDensity_eq_lintegral_mul _ hm hF,← hp.lintegral_comp (hm.mul hF)]
  refine lintegral_congr_ae ?_
  filter_upwards [hQ.2.2.2.2 π] with V hV
  change ENNReal.ofReal (Q V) * F (V ∘ π) = ENNReal.ofReal (Q (V ∘ π)) * F (V ∘ π)
  rw [hV]

theorem perm_two {i j : Fin (n+2)} (h : i ≠ j) : ∃ π : Equiv.Perm (Fin (n+2)), π 0 = i ∧ π 1 = j := by
  let σ := Equiv.swap (0 : Fin (n+2)) i
  have h0 : σ 0 = i := Equiv.swap_apply_left _ _
  have h1 : i ≠ σ 1 := fun e => by
    have := σ.injective (h0.trans e)
    exact absurd this (by simp [Fin.ext_iff])
  refine ⟨σ.trans (Equiv.swap (σ 1) j),?_,?_⟩
  · rw [Equiv.trans_apply,h0,Equiv.swap_apply_of_ne_of_ne h1 h]
  · rw [Equiv.trans_apply,Equiv.swap_apply_left]

/-- Center and relative velocity of two particles. -/
def duo (v w : Vel) : Pair := ((1/2:ℝ) • (v+w), v-w)

theorem duo_meas : Measurable (fun p : Vel × Vel => duo p.1 p.2) := by unfold duo; fun_prop
theorem duo_cont : Continuous (fun p : Vel × Vel => duo p.1 p.2) := by unfold duo; fun_prop
theorem duo_join (p : Pair) (W : State n) : duo (join p W 0) (join p W 1) = p := by
  have h0 : join p W 0 = p.1 + (1/2:ℝ) • p.2 := rfl
  have h1 : join p W 1 = p.1 - (1/2:ℝ) • p.2 := rfl
  rw [h0,h1,duo]
  exact Prod.ext (by module) (by module)

theorem duo_place (i j : Fin N) : Measurable (fun V : State N => duo (V i) (V j)) := by
  unfold duo
  fun_prop

/-- All pairs have the same law. -/
theorem pair_law {Q : Law (n+2)} (hQ : SymmetricProb Q) {i j : Fin (n+2)} (h : i ≠ j) {F : Pair → ℝ≥0∞}
    (hF : Measurable F) : (∫⁻ V, F (duo (V i) (V j)) ∂lawOf Q) = ∫⁻ V, F (duo (V 0) (V 1)) ∂lawOf Q := by
  obtain ⟨π,h0,h1⟩ := perm_two h
  have h := perm_law hQ π (F := fun V => F (duo (V 0) (V 1))) (hF.comp (duo_place 0 1))
  simp only [Function.comp_apply,h0,h1] at h
  exact h

theorem one_law {Q : Law (n+2)} (hQ : SymmetricProb Q) (i : Fin (n+2)) {F : Vel → ℝ≥0∞}
    (hF : Measurable F) : (∫⁻ V, F (V i) ∂lawOf Q) = ∫⁻ V, F (V 0) ∂lawOf Q := by
  rw [← perm_law hQ (Equiv.swap 0 i) (F := fun V => F (V 0)) (hF.comp (measurable_pi_apply 0))]
  simp only [Function.comp_apply,Equiv.swap_apply_left]

/-- Integrals over the state in the pair coordinates. -/
theorem law_join {Q : Law (n+2)} (hQ : Measurable Q) {F : State (n+2) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ V, F V ∂lawOf Q) = ∫⁻ q : Pair × State n, F (join q.1 q.2) * ENNReal.ofReal (Q (join q.1 q.2))
      ∂(volume : Measure Pair).prod volume := by
  unfold lawOf
  rw [lintegral_withDensity_eq_lintegral_mul _ hQ.ennreal_ofReal hF,
    ← join_preserving.lintegral_comp (hQ.ennreal_ofReal.mul hF)]
  exact lintegral_congr fun q => mul_comm _ _

theorem pair_join {Q : Law (n+2)} (hQ : Measurable Q) {F : Pair → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ V, F (duo (V 0) (V 1)) ∂lawOf Q) = ∫⁻ q : Pair × State n, F q.1 * ENNReal.ofReal (Q (join q.1 q.2))
      ∂(volume : Measure Pair).prod volume := by
  rw [law_join hQ (F := fun V => F (duo (V 0) (V 1))) (hF.comp (duo_place 0 1))]
  simp only [duo_join]

/-! ### Disjoint pairs under a product -/

def spotAt (V : State N) (k : ℕ) : Vel := if h : k < N then V ⟨k,h⟩ else 0
/-- The pair number `i` in the state. -/
def spot (V : State N) (i : ℕ) : Pair := duo (spotAt V (2*i)) (spotAt V (2*i+1))

theorem spotAt_meas (k : ℕ) : Measurable (fun V : State N => spotAt V k) := by
  unfold spotAt
  by_cases h : k < N
  · simp only [h,dif_pos]; exact measurable_pi_apply _
  · simp only [h,dif_neg,not_false_eq_true]; exact measurable_const

theorem spot_meas (i : ℕ) : Measurable (fun V : State N => spot V i) :=
  duo_meas.comp ((spotAt_meas _).prodMk (spotAt_meas _))

theorem spotAt_join (p : Pair) (W : State n) (k : ℕ) : spotAt (join p W) (k+2) = spotAt W k := by
  unfold spotAt
  by_cases h : k < n
  · rw [dif_pos h,dif_pos (by omega)]
    rfl
  · rw [dif_neg h,dif_neg (by omega)]

theorem spot_succ (p : Pair) (W : State n) (i : ℕ) : spot (join p W) (i+1) = spot W i := by
  unfold spot
  rw [show 2*(i+1) = 2*i+2 by ring,show 2*i+2+1 = (2*i+1)+2 by ring,spotAt_join,spotAt_join]

theorem spot_zero (V : State (n+2)) : spot V 0 = duo (V 0) (V 1) := by
  unfold spot spotAt
  rw [dif_pos (by omega),dif_pos (by omega)]
  rfl

theorem spot_law {Q : Law (n+2)} (hQ : SymmetricProb Q) {i : ℕ} (hi : i < (n+2)/2) {F : Pair → ℝ≥0∞}
    (hF : Measurable F) : (∫⁻ V, F (spot V i) ∂lawOf Q) = ∫⁻ V, F (duo (V 0) (V 1)) ∂lawOf Q := by
  have h₁ : 2*i < n+2 := by omega
  have h₂ : 2*i+1 < n+2 := by omega
  rw [← pair_law hQ (i := ⟨2*i,h₁⟩) (j := ⟨2*i+1,h₂⟩) (by simp [Fin.ext_iff]) hF]
  refine lintegral_congr fun V => ?_
  rw [spot,spotAt,spotAt,dif_pos h₁,dif_pos h₂]

theorem tensor_join (g : Density) (p : Pair) (W : State n) :
    tensor g (n+2) (join p W) = binaryDensity g p * tensor g n W := by
  unfold tensor
  rw [Fin.prod_univ_succ,Fin.prod_univ_succ,← mul_assoc]
  rfl

theorem tensor_measurable {g : Density} (hg : Measurable g) : Measurable (tensor g N) := by
  unfold tensor
  exact Finset.measurable_prod _ fun i _ => hg.comp (measurable_pi_apply i)

theorem spot_product {g : Density} (hg : Measurable g) (h0 : ∀ v, 0 ≤ g v) (h1 : (∫⁻ v, ENNReal.ofReal (g v)) = 1)
    {h : Pair → ℝ≥0∞} (hh : Measurable h) : ∀ N : ℕ,
    (∫⁻ V : State N, (∏ i ∈ Finset.range (N/2), h (spot V i)) * ENNReal.ofReal (tensor g N V)) =
      (∫⁻ p, h p * ENNReal.ofReal (binaryDensity g p)) ^ (N/2)
  | 0 => by
    simp only [Nat.zero_div,Finset.range_zero,Finset.prod_empty,pow_zero,one_mul,tensor,Finset.univ_eq_empty,
      ENNReal.ofReal_one,lintegral_const,mul_one]
    rw [volume_pi,Measure.pi_of_empty (α := Fin 0)]
    simp
  | 1 => by
    simp only [show 1/2 = 0 by norm_num,Finset.range_zero,Finset.prod_empty,pow_zero,one_mul,tensor,
      Fin.prod_univ_one]
    rw [← h1]
    exact (volume_preserving_funUnique (Fin 1) Vel).lintegral_comp hg.ennreal_ofReal
  | (N+2) => by
    have hd : (N+2)/2 = N/2+1 := by omega
    have hF : Measurable (fun V : State (N+2) => (∏ i ∈ Finset.range ((N+2)/2), h (spot V i)) * ENNReal.ofReal (tensor g (N+2) V)) :=
      (Finset.measurable_prod _ fun i _ => hh.comp (spot_meas i)).mul (tensor_measurable hg).ennreal_ofReal
    rw [← join_preserving.lintegral_comp hF]
    have e (q : Pair × State N) : (∏ i ∈ Finset.range ((N+2)/2), h (spot (join q.1 q.2) i)) *
        ENNReal.ofReal (tensor g (N+2) (join q.1 q.2)) = (h q.1 * ENNReal.ofReal (binaryDensity g q.1)) *
        ((∏ i ∈ Finset.range (N/2), h (spot q.2 i)) * ENNReal.ofReal (tensor g N q.2)) := by
      have hb0 : 0 ≤ binaryDensity g q.1 := mul_nonneg (h0 _) (h0 _)
      rw [hd,Finset.prod_range_succ',tensor_join,ENNReal.ofReal_mul hb0]
      simp only [spot_succ,spot_zero,duo_join]
      ring
    simp_rw [e]
    have hb : Measurable (fun p => h p * ENNReal.ofReal (binaryDensity g p)) := hh.mul (binary_measurable hg).ennreal_ofReal
    have hW : Measurable (fun W : State N => (∏ i ∈ Finset.range (N/2), h (spot W i)) * ENNReal.ofReal (tensor g N W)) :=
      (Finset.measurable_prod _ fun i _ => hh.comp (spot_meas i)).mul (tensor_measurable hg).ennreal_ofReal
    rw [lintegral_prod_mul hb.aemeasurable hW.aemeasurable,spot_product hg h0 h1 hh N,hd,pow_succ,mul_comm]

end Kinetic.Kac
end
