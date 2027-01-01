module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacHardSolve
public import Kinetic.KacFuel

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac.Hard
open Weak

variable {γ A : ℝ} {b : ℝ → ℝ}

theorem pairing_flat (h : Cap γ b A) {g φ : Density} {M c : ℝ} (hg : Admissible g) (hM : mass g + energy g ≤ M)
    (hφ : Measurable φ) (hc : ∀ v, |φ v| ≤ c) : |pairingB γ b φ g| ≤ c * (12*A*M^2) := by
  obtain ⟨_,h₂,h₃⟩ := hard_facts h hg hM
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc 0)
  rw [hard_pairing h hg hφ hc,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (h₂.abs.const_mul c) (ae_of_all _ fun v => ?_)).trans ?_
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hc v) (abs_nonneg _)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left h₃ hc0

/-- The laws of the limit are the laws of random conservative solutions. -/
theorem random_hard (sp : Superposition) (h : Cap γ b A) {f₀ : Density} (h0 : ProbState f₀)
    (P : ℝ → ProbabilityMeasure Cloud) (hP : ContinuousOn P (Ici 0)) (μ₀ : Cloud)
    (hμ₀ : (μ₀ : Measure Vel) = densityLaw f₀) (hP0 : (P 0 : Measure Cloud) = Measure.dirac μ₀)
    (hE : ∀ t ≥ 0, ∀ᵐ μ : Cloud ∂(P t : Measure Cloud), (μ : Measure Vel) ≪ volume ∧ warmth μ ≤ ENNReal.ofReal (energy f₀))
    (heq : ∀ (m : ℕ) (ψ : (Fin m → ℝ) → ℝ) (φ : Fin m → Density), ContDiff ℝ 1 ψ → (∀ i, IsTest (φ i)) →
      ∀ s t, 0 ≤ s → s ≤ t → (∫ μ, cyl ψ φ μ ∂(P t : Measure Cloud)) - (∫ μ, cyl ψ φ μ ∂(P s : Measure Cloud)) =
        ∫ τ in Ioc s t, ∫ μ, fderiv ℝ ψ (fun i => avg (φ i) μ) (fun i => pairingB γ b (φ i) (dens μ)) ∂(P τ : Measure Cloud)) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ρ : Measure Ω) (X : Ω → ℝ → Cloud), IsProbabilityMeasure ρ ∧
      Measurable (Function.uncurry X) ∧ (∀ t ≥ 0, ρ.map (fun ω => X ω t) = P t) ∧
      ∀ᵐ ω ∂ρ, (∀ t ≥ 0, (X ω t : Measure Vel) ≪ volume ∧ warmth (X ω t) ≤ ENNReal.ofReal (energy f₀)) ∧
        conservative (power γ b) f₀ (fun t => dens (X ω t)) := by
  obtain ⟨χ,hχ⟩ := exists_rich
  let M := 1 + max (energy f₀) 0
  have hint (l : ℕ) : (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (Real.exp (-t)) *
      ∫⁻ μ, ENNReal.ofReal |pairingB γ b (χ l) (dens μ)| ∂(P t : Measure Cloud)) < ⊤ := by
    obtain ⟨c,hc⟩ := test_bound (hχ.test l)
    have hle : ∀ t ∈ Ioi (0:ℝ), ENNReal.ofReal (Real.exp (-t)) *
        (∫⁻ μ, ENNReal.ofReal |pairingB γ b (χ l) (dens μ)| ∂(P t : Measure Cloud)) ≤
        ENNReal.ofReal (Real.exp (-t)) * ENNReal.ofReal (c * (12*A*M^2)) := by
      intro t ht
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc _ ≤ ∫⁻ _, ENNReal.ofReal (c * (12*A*M^2)) ∂(P t : Measure Cloud) := by
            refine lintegral_mono_ae ?_
            filter_upwards [hE t (le_of_lt ht)] with μ hμ
            obtain ⟨a₁,a₂⟩ := dens_bound hμ.1 hμ.2
            exact ENNReal.ofReal_le_ofReal (pairing_flat h a₁ a₂ (test_measurable (hχ.test l)) hc)
        _ = _ := by simp
    refine (setLIntegral_mono' measurableSet_Ioi hle).trans_lt ?_
    rw [lintegral_mul_const _ exp_meas]
    exact ENNReal.mul_lt_top exp_mass ENNReal.ofReal_lt_top
  obtain ⟨Ω,mΩ,ρ,X,hρ,hXm,hXl,hcur⟩ := random_curves sp hP hP0 (fun t ht => (hE t ht).mono fun μ hμ => hμ.2)
    hχ.test hχ.near (q := fun l μ => pairingB γ b (χ l) (dens μ)) (fun l => pairing_cloud γ h.meas (hχ.test l)) hint
    (fun m ψ hψ s t hs hst => heq m ψ (fun i => χ i) hψ (fun i => hχ.test i) s t hs hst)
  refine ⟨Ω,mΩ,ρ,X,hρ,hXm,hXl,?_⟩
  have hXt (t : ℝ) : Measurable fun ω => X ω t := hXm.comp measurable_prodMk_right
  have hXo (ω : Ω) : Measurable (X ω) := hXm.comp measurable_prodMk_left
  have h₁ : ∀ᵐ ω ∂ρ, ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), (X ω t : Measure Vel) ≪ volume := by
    rw [Measure.ae_ae_comm (hXm smooth_set)]
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    have h₂ := (hE t ht).mono fun μ hμ => hμ.1
    rw [← hXl t ht] at h₂
    exact (ae_map_iff (p := fun μ : Cloud => (μ : Measure Vel) ≪ volume) (hXt t).aemeasurable smooth_set).mp h₂
  filter_upwards [h₁,hcur] with ω a₁ a₂
  obtain ⟨b₀,b₁,b₂⟩ := a₂
  have hgood (t : ℝ) : ∀ᵐ τ ∂volume.restrict (Ioc 0 t), Admissible (dens (X ω τ)) ∧
      mass (dens (X ω τ)) + energy (dens (X ω τ)) ≤ M := by
    have hs0 : Ioc 0 t ⊆ Ici (0:ℝ) := fun τ hτ => hτ.1.le
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hs0 a₁,ae_restrict_mem measurableSet_Ioc] with τ h₃ h₄
    exact dens_bound h₃ (b₁ τ h₄.1.le)
  have hall : ∀ φ, IsTest φ → ∀ t, 0 ≤ t → avg φ (X ω t) - avg φ (X ω 0) =
      ∫ τ in Ioc 0 t, pairingB γ b φ (dens (X ω τ)) := by
    intro φ hφ t ht
    obtain ⟨q,C,_,_,h₃,h₄⟩ := hχ.dense φ hφ
    have hqm (k) := test_measurable (hχ.test (q k))
    obtain ⟨C',hC'⟩ := test_bound hφ
    have hlim : ∀ᵐ τ ∂volume.restrict (Ioc 0 t), Tendsto (fun k => pairingB γ b (χ (q k)) (dens (X ω τ))) atTop
        (𝓝 (pairingB γ b φ (dens (X ω τ)))) := by
      filter_upwards [hgood t] with τ hτ
      obtain ⟨_,i₂,_⟩ := hard_facts h hτ.1 hτ.2
      rw [hard_pairing h hτ.1 (test_measurable hφ) hC']
      refine (tendsto_integral_of_dominated_convergence (fun v => C * |hardQ (power γ b) (dens (X ω τ)) v|)
        (fun k => (hqm k).aestronglyMeasurable.mul i₂.aestronglyMeasurable) (i₂.abs.const_mul C)
        (fun k => ae_of_all _ fun v => ?_) (ae_of_all _ fun v => (h₄ v).mul_const _)).congr
        fun k => (hard_pairing h hτ.1 (hqm k) (h₃ k)).symm
      change ‖χ (q k) v * hardQ (power γ b) (dens (X ω τ)) v‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (h₃ k v) (abs_nonneg _)
    have hR := tendsto_integral_of_dominated_convergence (fun _ => C * (12*A*M^2))
      (fun k => (b₂ (q k) 0 t le_rfl ht).1.aestronglyMeasurable) (integrable_const _) (fun k => by
        filter_upwards [hgood t] with τ hτ using pairing_flat h hτ.1 hτ.2 (hqm k) (h₃ k)) hlim
    have hL (r : ℝ) : Tendsto (fun k => avg (χ (q k)) (X ω r)) atTop (𝓝 (avg φ (X ω r))) :=
      tendsto_integral_of_dominated_convergence (fun _ => C) (fun k => (hqm k).aestronglyMeasurable)
        (integrable_const C) (fun k => ae_of_all _ (h₃ k)) (ae_of_all _ h₄)
    exact tendsto_nhds_unique ((hL t).sub (hL 0)) (hR.congr fun k => ((b₂ (q k) 0 t le_rfl ht).2).symm)
  obtain ⟨c₁,c₂⟩ := solve_hard h h0 (hXo ω) (by rw [b₀,hμ₀]) b₁ a₁ hall
  exact ⟨fun t ht => ⟨c₁ t ht,b₁ t ht⟩,c₂⟩

end Kinetic.Kac.Hard
end
