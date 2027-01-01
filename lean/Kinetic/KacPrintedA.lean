module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacPrinted
public import Kinetic.KacTheorems
public import Kinetic.RadialCoordinates

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Kinetic.Weak Kinetic.Kac
open scoped ENNReal Topology NNReal
namespace Kinetic.Printed

variable {γ : ℝ} {b : ℝ → ℝ} {f₀ : Density}

/-! ### Passage to the notions of the proofs -/

theorem density_dens {μ : Cloud} (h : (μ : Measure Vel) ≪ volume) : density μ =ᵐ[volume] dens μ := by
  have h₁ := Measure.rnDeriv_withDensity (volume : Measure Vel) (dens_one μ).ennreal_ofReal
  have h₂ : (μ : Measure Vel).rnDeriv volume =ᵐ[volume] fun v => ENNReal.ofReal (dens μ v) := by
    have e : (μ : Measure Vel) = volume.withDensity fun v => ENNReal.ofReal (dens μ v) := dens_spec h
    rw [← e] at h₁
    exact h₁
  filter_upwards [h₂] with v hv
  rw [density,hv,ENNReal.toReal_ofReal (dens_nn μ v)]

theorem productionB_same (γ : ℝ) (b : ℝ → ℝ) {f g : Density} (h : f =ᵐ[volume] g) :
    productionB (power γ b) f = productionB (power γ b) g := by
  unfold productionB
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [Radial.collision_congr h] with z hz
  rw [hz.1,hz.2]

theorem pairingB_same (γ : ℝ) (b : ℝ → ℝ) (φ : Density) {f g : Density} (h : f =ᵐ[volume] g) :
    pairingB γ b φ f = pairingB γ b φ g := by
  unfold pairingB fluxDensity
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [Radial.collision_congr h] with z hz
  rw [hz.1,hz.2]

theorem LawLimit.tends {n : ℕ → ℕ} {Q : ∀ k, Law (n k + 2)} {P : ProbabilityMeasure Cloud} (hs : ∀ k, SymmetricProb (Q k))
    (h : LawLimit Q P) : Tendsto (fun k => cloudLaw (Q k)) atTop (𝓝 P) := by
  refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun χ => ?_
  have hb (μ) : |χ μ| ≤ ‖χ‖ := χ.norm_coe_le_norm μ
  have h₁ := h _ (asTest_test χ.continuous hb)
  have e₁ : (∫ μ : Cloud, asTest χ (μ : Measure Vel) ∂(P : Measure Cloud)) = ∫ μ, χ μ ∂(P : Measure Cloud) :=
    integral_congr_ae (ae_of_all _ fun μ => asTest_eq χ μ)
  rw [e₁] at h₁
  refine h₁.congr fun k => ?_
  rw [cloudLaw_integral (hs k) χ.continuous.measurable,microscopic]
  exact integral_congr_ae (ae_of_all _ fun V => congrArg (Q k V * ·) (asTest_eq χ (cloud V)))

/-! ### Lemma 8.1 -/

/-- Lemma 8.1. The proof gives equality. -/
theorem entropy_equality (hb : Measurable b) {n : ℕ} {r : ℝ≥0∞} (hr : r < ⊤) {F : ℝ → Law (n+2)}
    (h : MasterAt (cutoff γ b r) F) (h0 : FiniteN (F 0)) :
    (∀ t ≥ 0, FiniteN (F t)) ∧ ∀ s t, 0 ≤ s → s < t → total (fun τ => productionN (cutoff γ b r) (F τ)) s t < ⊤ ∧
      entropyN (F t) + (total (fun τ => productionN (cutoff γ b r) (F τ)) s t).toReal = entropyN (F s) := by
  have hm := mild_cutoff (γ := γ) hb hr
  have hH := (herd_of_master hm h (u := 0) one_pos).1
  have hfin (t : ℝ) (ht : t ≥ 0) : FiniteN (F t) := herd_finite one_pos hH h0 ht
  refine ⟨hfin,fun s t hs hst => ?_⟩
  have ht : 0 ≤ t := hs.trans hst.le
  have he := Flow.entropy_of_master hm h (u := 0) (θ := 1) one_pos hs hst.le
  obtain ⟨a₁,a₂⟩ := relative_formula (u := 0) (θ := 1) one_pos (hH.sym t ht) (hfin t ht)
  obtain ⟨a₃,a₄⟩ := relative_formula (u := 0) (θ := 1) one_pos (hH.sym s hs) (hfin s hs)
  have hT : tilt (maxwellian 1 0 1) (F t) = tilt (maxwellian 1 0 1) (F s) := (herd_tilt one_pos hH ht).trans (herd_tilt one_pos hH hs).symm
  rw [a₁,a₃] at he
  have hD : (∫⁻ τ in Ioc s t, productionN (cutoff γ b r) (F τ)) < ⊤ :=
    (le_add_self.trans he.le).trans_lt ENNReal.ofReal_lt_top
  refine ⟨hD,?_⟩
  have h₁ := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hD.ne,ENNReal.toReal_ofReal a₂,ENNReal.toReal_ofReal a₄,hT] at h₁
  change entropyN (F t) + (∫⁻ τ in Ioc s t, productionN (cutoff γ b r) (F τ)).toReal = _
  linarith

theorem entropy_lemma : lemEntropy := by
  intro γ b _ _ hb _ N hN r _ hr F hF h0
  obtain ⟨n,rfl⟩ : ∃ n, N = n+2 := ⟨N-2,by omega⟩
  obtain ⟨h₁,h₂⟩ := entropy_equality hb.1 hr hF h0
  exact ⟨h₁,fun s t hs hst => ⟨(h₂ s t hs hst).1,(h₂ s t hs hst).2.le⟩⟩

/-! ### Proposition 10.1 -/

theorem lower_proposition : propLsc := by
  intro γ b f₀ hS N n hN hNt _ hn Q hQ hC P hP
  obtain ⟨m,rfl⟩ : ∃ m : ℕ → ℕ, N = fun k => m k + 2 := ⟨fun k => N k - 2,funext fun k => by
    have := hN k
    change N k = N k - 2 + 2
    omega⟩
  have hm : Tendsto m atTop atTop := by
    rw [tendsto_atTop]
    intro c
    filter_upwards [hNt.eventually (eventually_ge_atTop (c+2))] with k hk
    omega
  obtain ⟨C,hC⟩ := hC
  obtain ⟨u,θ,hθ,eg,-⟩ := associated_state hS.2.2.2.2
  rw [eg] at hC ⊢
  have hl := LawLimit.tends (n := m) hQ hP
  have hd := limit_density hθ hm hQ (fun k => (hC k).2.2) hl
  have hac : ∀ᵐ μ : Cloud ∂(P : Measure Cloud), (μ : Measure Vel) ≪ volume := hd.mono fun μ hμ => hμ.2.1
  refine ⟨hac,?_,?_⟩
  · refine le_trans (lintegral_mono_ae ?_) (entropy_lower_dual hθ hm hQ hl)
    filter_upwards [hd] with μ hμ
    refine le_of_eq_of_le (lintegral_congr_ae ?_) hμ.2.2
    filter_upwards [density_dens hμ.2.1] with v hv
    rw [hv]
  · refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (production_lower hS.2.2.1.1 hθ hm hn hQ (fun k => (hC k).2.2) hl)
    filter_upwards [hac] with μ hμ
    exact productionB_same γ b (density_dens hμ)

end Kinetic.Printed
end
