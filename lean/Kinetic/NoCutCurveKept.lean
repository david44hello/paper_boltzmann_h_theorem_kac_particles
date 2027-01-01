module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.NoCutCurveTrail

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.NoCut
open Weak Kac Kac.Hard

variable {γ κ : ℝ} {b : ℝ → ℝ} {f₀ : Density} {X : ℝ → Cloud}

/-- The first moment of a cloud is the momentum of its density. -/
theorem curve_momentum_dens {μ : Cloud} (h : (μ : Measure Vel) ≪ volume) : (∫ v, v ∂(μ : Measure Vel)) = momentum (Kac.dens μ) := by
  conv_lhs => rw [dens_spec h]
  rw [densityLaw,integral_withDensity_eq_integral_toReal_smul (dens_one μ).ennreal_ofReal (ae_of_all _ fun V => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  simp only [ENNReal.toReal_ofReal (dens_nn μ v)]

namespace Trail

/-- The momentum and the energy are the ones of the initial state at all times. -/
theorem kept (T : Trail γ κ b f₀ X) (h : Steep γ b) (hκ : Soft b κ) (hc : HardChain γ b) (h0 : ProbState f₀) {t : ℝ} (ht : 0 ≤ t) :
    momentum (Kac.dens (X t)) = momentum f₀ ∧ energy (Kac.dens (X t)) = energy f₀ := by
  have hz : momentum (Kac.dens (X 0)) = momentum f₀ ∧ energy (Kac.dens (X 0)) = energy f₀ := by
    have e := T.dens_zero h0
    exact ⟨integral_congr_ae (e.mono fun v hv => by simp only [hv]),integral_congr_ae (e.mono fun v hv => by simp only [hv])⟩
  rcases ht.eq_or_lt with h'|h'
  · rw [← h']
    exact hz
  rcases h.lo.eq_or_lt with hg|hg
  · have := T.same h hκ hc le_rfl (Or.inr hg.symm) h'
    exact ⟨this.2.1.trans hz.1,this.2.2.trans hz.2⟩
  have h1 : momentum (Kac.dens (X 1)) = momentum f₀ ∧ energy (Kac.dens (X 1)) = energy f₀ := by
    have hac := T.all_ac h hκ hc zero_le_one
    refine ⟨(curve_momentum_dens hac).symm.trans (T.still hg),?_⟩
    rw [(T.state zero_le_one hac).2.2,T.warm hg,ENNReal.toReal_ofReal (energy_nn h0.1)]
  rcases lt_trichotomy t 1 with a|a|a
  · have := T.same h hκ hc h'.le (Or.inl h') a
    exact ⟨this.2.1.symm.trans h1.1,this.2.2.symm.trans h1.2⟩
  · rw [a]
    exact h1
  · have := T.same h hκ hc zero_le_one (Or.inl zero_lt_one) a
    exact ⟨this.2.1.trans h1.1,this.2.2.trans h1.2⟩

theorem curve_moment_dens {μ : Cloud} (h : (μ : Measure Vel) ≪ volume) (q : ℕ) :
    (∫⁻ v, ENNReal.ofReal (‖v‖^q * Kac.dens μ v)) = gauge q μ := by
  rw [curve_gauge_mom h]
  refine lintegral_congr fun v => ?_
  rw [ENNReal.ofReal_mul (by positivity),Real.rpow_natCast]

/-- Each random curve is a candidate. -/
theorem candidate (T : Trail γ κ b f₀ X) (h : Steep γ b) (hκ : Soft b κ) (hc : HardChain γ b) (h0 : ProbState f₀) :
    (∀ t ≥ 0, (X t : Measure Vel) ≪ volume) ∧ Candidate γ b f₀ (fun t => Kac.dens (X t)) := by
  have hac (t : ℝ) (ht : t ≥ 0) := T.all_ac h hκ hc ht
  refine ⟨hac,?_⟩
  refine ⟨⟨T.dens_zero h0,T.path_meas,fun t ht => ?_,fun φ hφ hb => ?_,fun S _ s t hs hst _ φ hφ => ?_⟩,T.prod,
    fun t ht => T.all_fine h hκ hc h0 ht,fun s t hs hst => ?_,fun t ht => T.start h hκ hc h0 ht,fun hg q s t hs hst => ?_,fun hg => ?_⟩
  · obtain ⟨a₁,a₂,_⟩ := T.state ht (hac t ht)
    obtain ⟨a₃,a₄⟩ := T.kept h hκ hc h0 ht
    exact ⟨a₁,a₂,a₃,a₄⟩
  · obtain ⟨C,hC⟩ := hb
    have h₁ : ContinuousOn (fun t => Kac.avg φ (X t)) (Ici 0) := (avg_continuous hφ hC).comp_continuousOn (T.continuous h hκ)
    exact h₁.congr fun t ht => (avg_dens (hac t ht) φ).symm
  · obtain ⟨a₁,_⟩ := curve_flux_joint h.ang hκ.lo hκ.hi.le hκ.fin h.lo T.path_meas (T.sound h.ang.1 hs hst) (T.budget h.ang.1 hs hst) hφ
    refine ⟨a₁,?_⟩
    have b₁ := (T.state (hs.trans hst.le) (hac t (hs.trans hst.le))).1
    have b₂ := (T.state hs (hac s hs)).1
    rw [test_difference hφ b₁.2.2.1 b₂.2.2.1,← avg_dens (hac t (hs.trans hst.le)),← avg_dens (hac s hs),T.eqn φ hφ s t hs hst,← integral_div]
    rfl
  · rcases hst.eq_or_lt with h'|h'
    · rw [← h']
      simp [total]
    · obtain ⟨a₁,a₂⟩ := T.all_times h hκ hc hs
      obtain ⟨a₃,a₄⟩ := T.all_times h hκ hc (hs.trans h')
      exact T.balance_good h hc hs h' a₁ a₂ a₃ a₄
  · refine lt_of_eq_of_lt (setLIntegral_congr_fun measurableSet_Ioc fun τ hτ => ?_) (T.mom hg q s t hs hst)
    exact curve_moment_dens (hac τ (hs.le.trans hτ.1.le)) q
  · obtain ⟨A,hA⟩ := T.often hg
    refine ⟨A,hA.mono fun i hi => ?_⟩
    refine le_of_eq_of_le (setLIntegral_congr_fun measurableSet_Ioc fun τ hτ => ?_) hi
    have h₁ := curve_moment_dens (hac τ ((Nat.cast_nonneg i).trans hτ.1.le)) 3
    push_cast at h₁
    exact h₁

end Trail

end Kinetic.NoCut
end
