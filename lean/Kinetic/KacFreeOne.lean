module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacMarg
public import Kinetic.KacStarts
public import Kinetic.WeakStrong

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac.Free
open Weak

variable {n : ℕ} {Q : Law (n+2)} {g : Density} {c C : ℝ}

/-- The density of one particle. -/
theorem one_density (hQ : SymmetricProb Q) : ∃ r : Density, Measurable r ∧ (∀ v, 0 ≤ r v) ∧ Integrable r ∧
    (∀ ψ : Vel → ℝ≥0∞, Measurable ψ → (∫⁻ V, ENNReal.ofReal (Q V) * ψ (V 0)) = ∫⁻ v, ENNReal.ofReal (r v) * ψ v) ∧
    ∀ g : Density, marginalDist 1 Q g = ∫ v, |r v - g v| := by
  have hj : 1 ≤ n+2 := by omega
  obtain ⟨q,hqm,hq0,hqi,-,hqe,-,hqd,-⟩ := marginal_state hQ hj
  let e : State 1 ≃ᵐ Vel := MeasurableEquiv.funUnique (Fin 1) Vel
  have he : MeasurePreserving e volume volume := volume_preserving_funUnique (Fin 1) Vel
  have hes : MeasurePreserving e.symm volume volume := he.symm e
  let r : Density := fun v => q (e.symm v)
  refine ⟨r,hqm.comp e.symm.measurable,fun v => hq0 _,hes.integrable_comp_of_integrable hqi,fun ψ hψ => ?_,fun g => ?_⟩
  · have hψ' : Measurable (fun W : State 1 => ψ (W 0)) := hψ.comp (measurable_pi_apply 0)
    have h₁ : (∫⁻ W, ψ (W 0) ∂marginal 1 Q) = ∫⁻ V, ENNReal.ofReal (Q V) * ψ (V 0) := by
      rw [marginal,dif_pos hj,lintegral_map hψ' (by fun_prop)]
      have hm : Measurable fun V : State (n+2) => ψ (V (Fin.castLE hj 0)) := hψ.comp (measurable_pi_apply _)
      rw [lintegral_withDensity_eq_lintegral_mul _ hQ.1.ennreal_ofReal hm]
      rfl
    rw [← h₁,hqe,lawOf,lintegral_withDensity_eq_lintegral_mul _ hqm.ennreal_ofReal hψ',
      ← he.lintegral_comp (f := fun v => ENNReal.ofReal (r v) * ψ v)
        ((hqm.comp e.symm.measurable).ennreal_ofReal.mul hψ)]
    refine lintegral_congr fun W => ?_
    simp only [Pi.mul_apply,r,MeasurableEquiv.symm_apply_apply]
    rfl
  · have h₁ : marginalDist 1 Q g = ∫ W : State 1, |q W - g (W 0)| := by
      refine integral_congr_ae (hqd.mono fun W hW => ?_)
      simp only [hW,tensor,Fin.prod_univ_one]
    rw [h₁,← he.integral_comp' (fun v => |r v - g v|)]
    refine integral_congr_ae (ae_of_all _ fun W => ?_)
    simp only [r,MeasurableEquiv.symm_apply_apply]
    rfl

/-- Sums over the particles, by the symmetry. -/
theorem sum_one (hQ : SymmetricProb Q) {ψ : Vel → ℝ≥0∞} (hψ : Measurable ψ) :
    (∫⁻ V, ENNReal.ofReal (Q V) * ∑ i, ψ (V i)) = ((n+2 : ℕ) : ℝ≥0∞) * ∫⁻ V, ENNReal.ofReal (Q V) * ψ (V 0) := by
  have hm (i : Fin (n+2)) : Measurable fun V : State (n+2) => ENNReal.ofReal (Q V) * ψ (V i) :=
    hQ.1.ennreal_ofReal.mul (hψ.comp (measurable_pi_apply i))
  have h₁ (i : Fin (n+2)) : (∫⁻ V, ENNReal.ofReal (Q V) * ψ (V i)) = ∫⁻ V, ENNReal.ofReal (Q V) * ψ (V 0) := by
    let σ : Equiv.Perm (Fin (n+2)) := Equiv.swap 0 i
    have hp : MeasurePreserving (fun V : State (n+2) => V ∘ σ) volume volume := by
      have h := (volume_measurePreserving_piCongrLeft (fun _ : Fin (n+2) => Vel) σ).symm
      have e : ((MeasurableEquiv.piCongrLeft (fun _ : Fin (n+2) => Vel) σ).symm : State (n+2) → State (n+2)) = fun V => V ∘ σ := by
        funext V i
        rfl
      rwa [e] at h
    rw [← hp.lintegral_comp (hm 0)]
    refine lintegral_congr_ae ((hQ.2.2.2.2 σ).mono fun V hV => ?_)
    simp only [hV]
    simp [σ]
  simp only [Finset.mul_sum]
  rw [lintegral_finsetSum _ fun i _ => hm i]
  simp only [h₁,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

/-- The logarithm of the density above a Gaussian. -/
def lift (c C : ℝ) (g : Density) (v : Vel) : ℝ := Real.log (g v) + C*‖v‖^2 - Real.log c

theorem lift_meas (c C : ℝ) (hg : Measurable g) : Measurable (lift c C g) := by
  have := Real.measurable_log.comp hg
  exact (this.add (by fun_prop)).sub measurable_const

theorem lift_nn (hc : 0 < c) {v : Vel} (h : c * Real.exp (-C*‖v‖^2) ≤ g v) : 0 ≤ lift c C g v ∧ 0 < g v := by
  have h₀ : 0 < c * Real.exp (-C*‖v‖^2) := by positivity
  have h₁ := Real.log_le_log h₀ h
  rw [Real.log_mul hc.ne' (Real.exp_pos _).ne',Real.log_exp] at h₁
  refine ⟨?_,h₀.trans_le h⟩
  unfold lift
  linarith

/-- The identity for the entropy relative to a product with a Gaussian lower bound. -/
theorem relative_split (hQ : SymmetricProb Q) (hF : FiniteN Q) (hg : Admissible g) (h1 : mass g = 1) (hc : 0 < c)
    (hlow : ∀ᵐ v, c * Real.exp (-C*‖v‖^2) ≤ g v) {r : Density}
    (hr : ∀ ψ : Vel → ℝ≥0∞, Measurable ψ → (∫⁻ V, ENNReal.ofReal (Q V) * ψ (V 0)) = ∫⁻ v, ENNReal.ofReal (r v) * ψ v) :
    relativeN Q g + ∫⁻ v, ENNReal.ofReal (r v) * ENNReal.ofReal (lift c C g v) =
      ENNReal.ofReal (entropyN Q + C * energyN Q - Real.log c) := by
  let N : ℝ := ((n+2 : ℕ) : ℝ)
  have hN : 0 < N := number_pos n
  let G := tensor g (n+2)
  obtain ⟨Gi,G1,-⟩ := Marg.tensor_one hg.1 hg.2.1 hg.2.2.1 h1 (n+2)
  have hall : ∀ᵐ V : State (n+2), ∀ i, c * Real.exp (-C*‖V i‖^2) ≤ g (V i) :=
    ae_all_iff.mpr fun i => (Measure.quasiMeasurePreserving_eval (fun _ : Fin (n+2) => (volume : Measure Vel)) i).ae hlow
  let Y (V : State (n+2)) : ℝ := Q V * Real.log (Q V) + C * ((∑ i, ‖V i‖^2) * Q V) - (N * Real.log c) * Q V + (G V - Q V)
  have i₁ := hF.2
  have i₂ := hF.1.const_mul C
  have i₃ := hQ.2.2.1.const_mul (N * Real.log c)
  have i₄ : Integrable (fun V => G V - Q V) := Gi.sub hQ.2.2.1
  have i₁₂ : Integrable (fun V => Q V * Real.log (Q V) + C * ((∑ i, ‖V i‖^2) * Q V)) := i₁.add i₂
  have i₁₂₃ : Integrable (fun V => Q V * Real.log (Q V) + C * ((∑ i, ‖V i‖^2) * Q V) - (N * Real.log c) * Q V) := i₁₂.sub i₃
  have hYi : Integrable Y := i₁₂₃.add i₄
  have hYt : (∫ V, Y V) = N * (entropyN Q + C * energyN Q - Real.log c) := by
    have h₁ : (∫ V, Y V) = (∫ V, Q V * Real.log (Q V)) + C * (∫ V, (∑ i, ‖V i‖^2) * Q V) - (N * Real.log c) * 1 + (1 - 1) := by
      change (∫ V, ((Q V * Real.log (Q V) + C * ((∑ i, ‖V i‖^2) * Q V) - (N * Real.log c) * Q V) + (G V - Q V))) = _
      rw [integral_add i₁₂₃ i₄,integral_sub i₁₂ i₃,integral_add i₁ i₂,integral_const_mul,integral_const_mul,
        integral_sub Gi hQ.2.2.1,hQ.2.2.2.1,G1]
    rw [h₁]
    change _ = N * ((∫ V, Q V * Real.log (Q V))/N + C * ((∫ V, (∑ i, ‖V i‖^2) * Q V)/N) - Real.log c)
    field_simp
    ring
  let ψ (v : Vel) : ℝ≥0∞ := ENNReal.ofReal (lift c C g v)
  have hψ : Measurable ψ := (lift_meas c C hg.1).ennreal_ofReal
  have hpt : ∀ᵐ V : State (n+2), relativePoint (Q V) (G V) + ENNReal.ofReal (Q V) * ∑ i, ψ (V i) = ENNReal.ofReal (Y V) ∧ 0 ≤ Y V := by
    filter_upwards [hall] with V hV
    have hl (i) := lift_nn hc (hV i)
    have hG : 0 < G V := Finset.prod_pos fun i _ => (hl i).2
    have hlog : Real.log (G V) = ∑ i, Real.log (g (V i)) := Real.log_prod fun i _ => (hl i).2.ne'
    have hs : (∑ i, ψ (V i)) = ENNReal.ofReal (∑ i, lift c C g (V i)) :=
      (ENNReal.ofReal_sum_of_nonneg fun i _ => (hl i).1).symm
    have hs0 : 0 ≤ ∑ i, lift c C g (V i) := Finset.sum_nonneg fun i _ => (hl i).1
    have hk : 0 ≤ G V * InformationTheory.klFun (Q V / G V) :=
      mul_nonneg hG.le (InformationTheory.klFun_nonneg (div_nonneg (hQ.2.1 V) hG.le))
    have e₁ : (∑ i, lift c C g (V i)) = Real.log (G V) + C * (∑ i, ‖V i‖^2) - N * Real.log c := by
      simp only [lift,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
        Fintype.card_fin,nsmul_eq_mul,hlog]
      rfl
    have e₂ : G V * InformationTheory.klFun (Q V / G V) + Q V * (∑ i, lift c C g (V i)) = Y V := by
      rw [Weak.scaled_kl hG (hQ.2.1 V),e₁]
      simp only [Y]
      ring
    have h₀ : 0 ≤ Q V * (∑ i, lift c C g (V i)) := mul_nonneg (hQ.2.1 V) hs0
    refine ⟨?_,by rw [← e₂]; exact add_nonneg hk h₀⟩
    rw [relativePoint,if_neg hG.ne',hs,← ENNReal.ofReal_mul (hQ.2.1 V),← ENNReal.ofReal_add hk h₀,e₂]
  have hm : Measurable fun V : State (n+2) => ENNReal.ofReal (Q V) * ∑ i, ψ (V i) :=
    hQ.1.ennreal_ofReal.mul (Finset.measurable_fun_sum _ fun i _ => hψ.comp (measurable_pi_apply i))
  have hsum : (∫⁻ V, relativePoint (Q V) (G V)) + ((n+2 : ℕ) : ℝ≥0∞) * (∫⁻ v, ENNReal.ofReal (r v) * ψ v) =
      ENNReal.ofReal (N * (entropyN Q + C * energyN Q - Real.log c)) := by
    rw [← hr ψ hψ,← sum_one hQ hψ,← lintegral_add_right _ hm,lintegral_congr_ae (hpt.mono fun V hV => hV.1),
      ← ofReal_integral_eq_lintegral_ofReal hYi (hpt.mono fun V hV => hV.2),hYt]
  have hN0 : ((n+2 : ℕ) : ℝ≥0∞) ≠ 0 := by simp
  have hN1 : ((n+2 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have h₂ := congrArg (· / ((n+2 : ℕ) : ℝ≥0∞)) hsum
  simp only [ENNReal.add_div] at h₂
  have hdiv (x : ℝ≥0∞) : ((n+2 : ℕ) : ℝ≥0∞) * x / ((n+2 : ℕ) : ℝ≥0∞) = x := by
    rw [mul_comm,mul_div_assoc,ENNReal.div_self hN0 hN1,mul_one]
  rw [hdiv,ENNReal.ofReal_mul hN.le,ENNReal.ofReal_natCast,hdiv] at h₂
  exact h₂

end Kinetic.Kac.Free
end
