module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.NoCutMoment
public import Kinetic.NoCutMomentA
public import Kinetic.KacGibbs

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Kinetic.Kac
open scoped ENNReal Topology NNReal
namespace Kinetic.NoCut

variable {γ : ℝ} {b : ℝ → ℝ} {n : ℕ}

/-- The even moments of systems with a cut-off. -/
def EvenGains (γ : ℝ) (b : ℝ → ℝ) : Prop :=
  ∀ E : ℝ, 0 ≤ E → ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (r : ℝ) (P : ℝ → Law (n+2)), r₀ ≤ r →
    MasterAt (hardCut γ b (ENNReal.ofReal r)) P → ∀ t > 0,
      (∫⁻ V in calmSet n E, ENNReal.ofReal ((‖V 0‖^2)^(m+2)) ∂lawOf (P t)) ≤ ENNReal.ofReal (C * (1 + t ^ (-((2*m+2)/γ))))

theorem calm_meas' (n : ℕ) (E : ℝ) : MeasurableSet (calmSet n E) :=
  measurableSet_le (by fun_prop) measurable_const

theorem calm_perm (E : ℝ) (π : Equiv.Perm (Fin (n+2))) (V : State (n+2)) : V ∘ π ∈ calmSet n E ↔ V ∈ calmSet n E := by
  unfold calmSet
  rw [mem_setOf_eq,mem_setOf_eq]
  have : (∑ i, ‖(V ∘ π) i‖^2) = ∑ i, ‖V i‖^2 := Equiv.sum_comp π fun i => ‖V i‖^2
  rw [this]

/-- On the calm states one particle has in the mean at most the mean energy. -/
theorem calm_energy {Q : Law (n+2)} (hQ : SymmetricProb Q) {E : ℝ} (hE : 0 ≤ E) :
    (∫⁻ V in calmSet n E, ENNReal.ofReal (‖V 0‖^2) ∂lawOf Q) ≤ ENNReal.ofReal E := by
  have hp := lawOf_prob hQ
  let F (i : Fin (n+2)) (V : State (n+2)) : ℝ≥0∞ := (calmSet n E).indicator (fun V => ENNReal.ofReal (‖V i‖^2)) V
  have hFm (i) : Measurable (F i) :=
    (by fun_prop : Measurable fun V : State (n+2) => ‖V i‖^2).ennreal_ofReal.indicator (calm_meas' n E)
  have hsame (i) : (∫⁻ V, F i V ∂lawOf Q) = ∫⁻ V, F 0 V ∂lawOf Q := by
    rw [← perm_law hQ (Equiv.swap 0 i) (hFm 0)]
    refine lintegral_congr fun V => ?_
    simp only [F]
    by_cases hV : V ∈ calmSet n E
    · rw [indicator_of_mem hV,indicator_of_mem ((calm_perm E _ V).mpr hV)]
      simp
    · rw [indicator_of_notMem hV,indicator_of_notMem (fun h => hV ((calm_perm E _ V).mp h))]
  have hsum : (((n+2 : ℕ)) : ℝ≥0∞) * (∫⁻ V, F 0 V ∂lawOf Q) ≤ ((n+2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal E := by
    have h₁ : (∑ i, ∫⁻ V, F i V ∂lawOf Q) = ((n+2 : ℕ) : ℝ≥0∞) * ∫⁻ V, F 0 V ∂lawOf Q := by
      simp_rw [hsame]
      simp
    rw [← h₁,← lintegral_finsetSum _ fun i _ => hFm i]
    have h₂ (V : State (n+2)) : (∑ i, F i V) ≤ ((n+2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal E := by
      by_cases hV : V ∈ calmSet n E
      · simp only [F,indicator_of_mem hV]
        rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        exact ENNReal.ofReal_le_ofReal hV
      · simp [F,indicator_of_notMem hV]
    refine (lintegral_mono h₂).trans ?_
    rw [lintegral_const,measure_univ,mul_one]
  rw [← lintegral_indicator (calm_meas' n E)]
  exact (ENNReal.mul_le_mul_iff_right (by simp) (ENNReal.natCast_ne_top _)).mp hsum

/-- The moment of a real order between two and an even order. -/
theorem calm_between {Q : Law (n+2)} (hQ : SymmetricProb Q) {E : ℝ} (hE : 0 ≤ E) {q M : ℝ} (hq : 2 ≤ q) {m : ℕ} (hm : q ≤ 2*m+4)
    (hM : 0 < M) {A : ℝ} (hA : 0 ≤ A)
    (h : (∫⁻ V in calmSet n E, ENNReal.ofReal ((‖V 0‖^2)^(m+2)) ∂lawOf Q) ≤ ENNReal.ofReal A) :
    (∫⁻ V in calmSet n E, ENNReal.ofReal (‖V 0‖^q) ∂lawOf Q) ≤
      ENNReal.ofReal (M^(q-2)*E + M^(q-(2*m+4))*A) := by
  have h₀ : 0 ≤ M^(q-2) := Real.rpow_nonneg hM.le _
  have h₁ : 0 ≤ M^(q-(2*m+4)) := Real.rpow_nonneg hM.le _
  have hpt (V : State (n+2)) : ENNReal.ofReal (‖V 0‖^q) ≤ ENNReal.ofReal (M^(q-2)) * ENNReal.ofReal (‖V 0‖^2) +
      ENNReal.ofReal (M^(q-(2*m+4))) * ENNReal.ofReal ((‖V 0‖^2)^(m+2)) := by
    rw [← ENNReal.ofReal_mul h₀,← ENNReal.ofReal_mul h₁,← ENNReal.ofReal_add (mul_nonneg h₀ (sq_nonneg _)) (mul_nonneg h₁ (by positivity))]
    refine ENNReal.ofReal_le_ofReal ?_
    have h₂ := power_between hq hm (norm_nonneg (V 0)) hM
    have e : ‖V 0‖^((2:ℝ)*m+4) = (‖V 0‖^2)^(m+2) := by
      rw [← pow_mul,← Real.rpow_natCast]
      congr 1
      push_cast
      ring
    rwa [e] at h₂
  have m₁ : Measurable fun V : State (n+2) => ENNReal.ofReal (‖V 0‖^2) := by fun_prop
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left (m₁.const_mul _),lintegral_const_mul _ m₁,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ENNReal.ofReal_add (mul_nonneg h₀ hE) (mul_nonneg h₁ hA),ENNReal.ofReal_mul h₀,ENNReal.ofReal_mul h₁]
  exact add_le_add (mul_le_mul_right (calm_energy hQ hE) _) (mul_le_mul_right h _)

/-- The choice of the level in the interpolation. -/
theorem level_choice (hγ : 0 < γ) {E C q t : ℝ} (hE : 0 ≤ E) (hC : 0 ≤ C) {m : ℕ} (hm : q ≤ 2*m+4) (ht : 0 < t) :
    ∃ M > (0:ℝ), M^(q-2)*E + M^(q-(2*m+4))*(C * (1 + t ^ (-((2*m+2)/γ)))) ≤ (E+2*C) * (1 + t ^ (-(q-2)/γ)) := by
  have hT : 0 < t ^ (-(q-2)/γ) := Real.rpow_pos_of_pos ht _
  have hS : 0 < t ^ (-((2*(m:ℝ)+2)/γ)) := Real.rpow_pos_of_pos ht _
  rcases le_total t 1 with h | h
  · refine ⟨t ^ (-(1/γ)),Real.rpow_pos_of_pos ht _,?_⟩
    have e₁ : (t ^ (-(1/γ)))^(q-2) = t ^ (-(q-2)/γ) := by rw [← Real.rpow_mul ht.le]; congr 1; field_simp
    have hM1 : 1 ≤ t ^ (-(1/γ)) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht h (by have : 0 < 1/γ := by positivity
                                                                                        linarith)
    have h₁ : (t ^ (-(1/γ)))^(q-(2*m+4)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hM1 (by linarith)
    have e₂ : (t ^ (-(1/γ)))^(q-(2*m+4)) * t ^ (-((2*(m:ℝ)+2)/γ)) = t ^ (-(q-2)/γ) := by
      rw [← Real.rpow_mul ht.le,← Real.rpow_add ht]
      congr 1
      field_simp
      ring
    rw [e₁]
    have h₂ : (t ^ (-(1/γ)))^(q-(2*m+4))*(C * (1 + t ^ (-((2*(m:ℝ)+2)/γ)))) =
        C * ((t ^ (-(1/γ)))^(q-(2*m+4)) + t ^ (-(q-2)/γ)) := by rw [← e₂]; ring
    rw [h₂]
    have h₃ := mul_le_mul_of_nonneg_left (add_le_add_left h₁ (t ^ (-(q-2)/γ))) hC
    have h₄ : 0 ≤ C * t ^ (-(q-2)/γ) := mul_nonneg hC hT.le
    nlinarith
  · refine ⟨1,one_pos,?_⟩
    rw [Real.one_rpow,Real.one_rpow,one_mul,one_mul]
    have h₁ : t ^ (-((2*(m:ℝ)+2)/γ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h (by
      have : 0 ≤ (2*(m:ℝ)+2)/γ := by positivity
      linarith)
    have h₂ := mul_le_mul_of_nonneg_left (add_le_add_right h₁ 1) hC
    have h₃ : 0 ≤ (E+2*C) * t ^ (-(q-2)/γ) := mul_nonneg (by positivity) hT.le
    nlinarith

/-- The moment over the calm states as an integral of a bounded function. -/
theorem calm_real {Q : Law (n+2)} (hQ : SymmetricProb Q) {E q : ℝ} (hq : 0 ≤ q) :
    (∫⁻ V in calmSet n E, ENNReal.ofReal (‖V 0‖^q) ∂lawOf Q) =
      ENNReal.ofReal (∫ V, (calmSet n E).indicator (fun V => ‖V 0‖^q) V * Q V) ∧
    ∀ V, |(calmSet n E).indicator (fun V : State (n+2) => ‖V 0‖^q) V| ≤ (Real.sqrt |((n+2 : ℕ) : ℝ)*E|)^q := by
  have hS := calm_meas' n E
  have hm : Measurable fun V : State (n+2) => ‖V 0‖^q := by fun_prop
  have h0 (V : State (n+2)) : 0 ≤ (calmSet n E).indicator (fun V => ‖V 0‖^q) V :=
    indicator_nonneg (fun V _ => Real.rpow_nonneg (norm_nonneg _) _) V
  have hb (V : State (n+2)) : |(calmSet n E).indicator (fun V : State (n+2) => ‖V 0‖^q) V| ≤ (Real.sqrt |((n+2 : ℕ) : ℝ)*E|)^q := by
    rw [abs_of_nonneg (h0 V)]
    by_cases hV : V ∈ calmSet n E
    · rw [indicator_of_mem hV]
      refine Real.rpow_le_rpow (norm_nonneg _) (Real.le_sqrt_of_sq_le ?_) hq
      have h₁ : ‖V 0‖^2 ≤ ∑ i, ‖V i‖^2 := Finset.single_le_sum (f := fun i => ‖V i‖^2) (fun i _ => sq_nonneg _) (Finset.mem_univ 0)
      exact h₁.trans ((show (∑ i, ‖V i‖^2) ≤ _ from hV).trans (le_abs_self _))
    · rw [indicator_of_notMem hV]
      positivity
  refine ⟨?_,hb⟩
  have hi : Integrable fun V => (calmSet n E).indicator (fun V => ‖V 0‖^q) V * Q V :=
    hQ.2.2.1.bdd_mul (c := (Real.sqrt |((n+2 : ℕ) : ℝ)*E|)^q) (hm.indicator hS).aestronglyMeasurable (ae_of_all _ hb)
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun V => mul_nonneg (h0 V) (hQ.2.1 V)),← lintegral_indicator hS]
  unfold lawOf
  rw [lintegral_withDensity_eq_lintegral_mul _ hQ.1.ennreal_ofReal (hm.ennreal_ofReal.indicator hS)]
  refine lintegral_congr fun V => ?_
  rw [Pi.mul_apply,ENNReal.ofReal_mul (h0 V),mul_comm]
  congr 1
  by_cases hV : V ∈ calmSet n E
  · rw [indicator_of_mem hV,indicator_of_mem hV]
  · rw [indicator_of_notMem hV,indicator_of_notMem hV,ENNReal.ofReal_zero]

/-- A bound for the moment passes to a limit in the mean. -/
theorem calm_limit {Q : ℕ → Law (n+2)} {R : Law (n+2)} (hQ : ∀ k, SymmetricProb (Q k)) (hR : SymmetricProb R)
    (hl : Tendsto (fun k => ∫ V, |Q k V - R V|) atTop (𝓝 0)) {E q : ℝ} (hq : 0 ≤ q) {A : ℝ≥0∞}
    (h : ∀ᶠ k in atTop, (∫⁻ V in calmSet n E, ENNReal.ofReal (‖V 0‖^q) ∂lawOf (Q k)) ≤ A) :
    (∫⁻ V in calmSet n E, ENNReal.ofReal (‖V 0‖^q) ∂lawOf R) ≤ A := by
  let K := (Real.sqrt |((n+2 : ℕ) : ℝ)*E|)^q
  let F : State (n+2) → ℝ := (calmSet n E).indicator fun V => ‖V 0‖^q
  have hFb (V) : |F V| ≤ K := (calm_real hR hq).2 V
  have hFm : Measurable F := (by fun_prop : Measurable fun V : State (n+2) => ‖V 0‖^q).indicator (calm_meas' n E)
  have hi {S : Law (n+2)} (hS : SymmetricProb S) : Integrable fun V => F V * S V :=
    hS.2.2.1.bdd_mul (c := K) hFm.aestronglyMeasurable (ae_of_all _ hFb)
  have h₁ : Tendsto (fun k => ∫ V, F V * Q k V) atTop (𝓝 (∫ V, F V * R V)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) (by simpa using hl.const_mul K)
    have hd : Integrable fun V => |Q k V - R V| := ((hQ k).2.2.1.sub hR.2.2.1).abs
    rw [Real.dist_eq,← integral_sub (hi (hQ k)) (hi hR),← integral_const_mul]
    refine abs_integral_le_integral_abs.trans (integral_mono ((hi (hQ k)).sub (hi hR)).abs (hd.const_mul K) fun V => ?_)
    change |F V * Q k V - F V * R V| ≤ _
    rw [← mul_sub,abs_mul]
    exact mul_le_mul_of_nonneg_right (hFb V) (abs_nonneg _)
  rw [(calm_real hR hq).1]
  refine le_of_tendsto ((ENNReal.continuous_ofReal.tendsto _).comp h₁) (h.mono fun k hk => ?_)
  rw [(calm_real (hQ k) hq).1] at hk
  exact hk

/-- All moments from the even ones. -/
theorem gains_of_even (hγ : 0 < γ) (he : EvenGains γ b) : Gains γ b := by
  intro E
  obtain ⟨r₀,hr₀,hm⟩ := he (max E 0) (le_max_right _ _)
  choose C hC0 hC using hm
  have hE : 0 ≤ max E 0 := le_max_right _ _
  let D (q : ℝ) : ℝ := max E 0 + 2 * C ⌈q⌉₊
  have hsub (n : ℕ) : calmSet n E ⊆ calmSet n (max E 0) := fun V hV =>
    (show (∑ i, ‖V i‖^2) ≤ _ from hV).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg _))
  refine ⟨D,r₀,fun n r P hr hle hM q hq t ht => ?_⟩
  -- systems with a cut-off
  have cut (s : ℝ) (hs : r₀ ≤ s) (U : ℝ → Law (n+2)) (hU : MasterAt (hardCut γ b (ENNReal.ofReal s)) U) :
      (∫⁻ V in calmSet n (max E 0), ENNReal.ofReal (‖V 0‖^q) ∂lawOf (U t)) ≤ gainBound γ D q t := by
    have hQ : SymmetricProb (U t) := (hU.2 t ht.le).1
    have hmq : q ≤ 2*((⌈q⌉₊ : ℕ) : ℝ)+4 := by
      have h₁ := Nat.le_ceil q
      have h₂ : (0:ℝ) ≤ ((⌈q⌉₊ : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    obtain ⟨M,hM0,hMle⟩ := level_choice hγ hE (hC0 ⌈q⌉₊) hmq ht
    have hA : 0 ≤ C ⌈q⌉₊ * (1 + t ^ (-((2*((⌈q⌉₊ : ℕ) : ℝ)+2)/γ))) := by
      have := Real.rpow_nonneg ht.le (-((2*((⌈q⌉₊ : ℕ) : ℝ)+2)/γ))
      have := hC0 ⌈q⌉₊
      positivity
    refine (calm_between hQ hE hq.le hmq hM0 hA (hC ⌈q⌉₊ n s U hs hU t ht)).trans ?_
    exact ENNReal.ofReal_le_ofReal hMle
  refine (lintegral_mono_set (hsub n)).trans ?_
  unfold Moves at hM
  by_cases htop : r = ⊤
  · rw [if_pos htop] at hM
    obtain ⟨hP,U,hU,hl⟩ := hM
    have hs (k : ℕ) : r₀ ≤ r₀ + k := by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
    have hs0 (k : ℕ) : 0 < r₀ + k := hr₀.trans_le (hs k)
    have hst : Tendsto (fun k : ℕ => r₀ + (k:ℝ)) atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
    exact calm_limit (Q := fun k => U (r₀+k) t) (fun k => ((hU _ (hs0 k)).2.2 t ht.le).1) (hP t ht.le)
      ((hl t ht.le).comp hst) (by linarith) (Eventually.of_forall fun k => cut _ (hs k) _ (hU _ (hs0 k)).2)
  · rw [if_neg htop] at hM
    have e : ENNReal.ofReal r.toReal = r := ENNReal.ofReal_toReal htop
    refine cut r.toReal ?_ P (by rw [e]; exact hM)
    rw [← e] at hle
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hle

end Kinetic.NoCut
end
