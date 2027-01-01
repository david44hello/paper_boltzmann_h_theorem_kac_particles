module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.ChainPrinted
public import Kinetic.NoCutWarmKept
public import Kinetic.KacFreeResult

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Printed
open NoCut NoCut.Link Weak

/-! Proposition 13.3: the entropy of the conservative solution at small scales, and its limit in time. -/

variable {γ : ℝ} {b : ℝ → ℝ} {f₀ : Density} {f : Path}

theorem smooth_congr {u v : Density} (h : u =ᵐ[volume] v) (δ : ℝ) : smooth δ u = smooth δ v := by
  funext x
  exact integral_congr_ae (h.mono fun w hw => by simp only [hw])

/-- A solution of the weak equation as a curve of probability measures. -/
theorem path_trace (h : conservativeWeak (power γ b) f₀ f) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t)
    (hD : (∫⁻ τ in Ioc s t, productionB (power γ b) (f τ)) < ⊤)
    (hm : (∫⁻ τ in Ioc s t, ∫⁻ v, ENNReal.ofReal (‖v‖ ^ (2+γ) * f τ v)) < ⊤) :
    ∃ X : ℝ → Kac.Cloud, Trace γ b X s t ∧ ∀ τ ≥ 0, (X τ : Measure Vel) ≪ volume ∧ Kac.dens (X τ) =ᵐ[volume] f τ := by
  obtain ⟨-,hfm,hst',-,hcont⟩ := h
  obtain ⟨X,hX,hXf⟩ := Kac.Hard.curve_of_path hfm fun t ht => ⟨(hst' t ht).1,(hst' t ht).2.1⟩
  have hac (τ : ℝ) (hτ : τ ≥ 0) : (X τ : Measure Vel) ≪ volume := by
    rw [(hXf τ hτ).1]
    exact withDensity_absolutelyContinuous _ _
  have hpos {τ : ℝ} (hτ : τ ∈ Ioc s t) : 0 ≤ τ := hs.trans hτ.1.le
  have hlaw (τ : ℝ) (hτ : τ ≥ 0) {g : Vel → ℝ} (hg : Measurable g) (hg0 : ∀ v, 0 ≤ g v) :
      (∫⁻ v, ENNReal.ofReal (g v) ∂(X τ : Measure Vel)) = ∫⁻ v, ENNReal.ofReal (g v * f τ v) := by
    rw [(hXf τ hτ).1,densityLaw,lintegral_withDensity_eq_lintegral_mul _ (hst' τ hτ).1.1.ennreal_ofReal hg.ennreal_ofReal]
    refine lintegral_congr fun v => ?_
    simp only [Pi.mul_apply]
    rw [mul_comm,← ENNReal.ofReal_mul (hg0 v)]
  have havg (φ : Density) (τ : ℝ) (hτ : τ ≥ 0) : Kac.avg φ (X τ) = ∫ v, φ v * f τ v := by
    rw [Kac.avg_dens (hac τ hτ)]
    exact integral_congr_ae ((hXf τ hτ).2.mono fun v hv => by simp only [hv])
  refine ⟨X,⟨hX,⟨energy f₀,fun τ hτ => ?_⟩,?_,?_,?_,fun φ hφ r hr hrt => ?_⟩,fun τ hτ => ⟨hac τ hτ,(hXf τ hτ).2⟩⟩
  · have hτ0 : 0 ≤ τ := hs.trans hτ.1
    have := hlaw τ hτ0 (g := fun v => ‖v‖^2) (by fun_prop) (fun v => sq_nonneg _)
    unfold Kac.warmth
    rw [this,Kac.Hard.energy_mass (hst' τ hτ0).1,(hst' τ hτ0).2.2.2]
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ using hac τ (hpos hτ)
  · rw [setLIntegral_congr_fun measurableSet_Ioc fun τ hτ => Kac.Hard.production_same (power γ b) (hXf τ (hpos hτ)).2]
    exact hD
  · rw [setLIntegral_congr_fun measurableSet_Ioc fun τ hτ => show gauge (2+γ) (X τ) = _ from
      hlaw τ (hpos hτ) (g := fun v => ‖v‖ ^ (2+γ)) (by fun_prop) (fun v => by positivity)]
    exact hm
  · have hr0 : 0 ≤ r := hs.trans hr.le
    obtain ⟨-,he⟩ := hcont r (hs.trans_lt hr) s r hs hr le_rfl φ hφ
    rw [havg φ r hr0,havg φ s hs,← test_difference hφ (hst' r hr0).1.2.2.1 (hst' s hs).1.2.2.1,he,← integral_div]
    refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ => ?_
    have := (hXf τ (hs.trans hτ.1.le)).2
    simp only [pairingB]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [Radial.collision_congr this] with z hz
    simp only [fluxDensity,hz.1,hz.2]
    rfl

/-- The scale bound for solutions of the weak equation. -/
def SolutionScale : Prop :=
  ∀ γ : ℝ, 0 ≤ γ → γ ≤ 1 → ∀ B : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ b, Steep γ b → Compared B b →
    ∀ f₀ f, conservativeWeak (power γ b) f₀ f → ∀ s t, 0 ≤ s → s < t → (∫⁻ τ in Ioc s t, productionB (power γ b) (f τ)) < ⊤ →
      (∫⁻ τ in Ioc s t, ∫⁻ v, ENNReal.ofReal (‖v‖ ^ (2+γ) * f τ v)) < ⊤ → ∀ δ, 0 < δ → δ ≤ 1 →
        |entropy (smooth δ (f t)) - entropy (smooth δ (f s))| ≤ C * (∫⁻ τ in Ioc s t, productionB (power γ b) (f τ)).toReal

theorem solution_scale : SolutionScale := by
  intro γ h0 h1 B
  obtain ⟨C,hC,h⟩ := scale_bound γ h0 h1 B
  refine ⟨C,hC,fun b hb hB f₀ f hf s t hs hst hD hm δ hd hd' => ?_⟩
  obtain ⟨X,hX,hXf⟩ := path_trace hf hs hst hD hm
  have ht := hs.trans hst.le
  have key := h b hb hB X s t hst hX (hXf s hs).1 (hXf t ht).1 δ hd hd'
  rw [smooth_congr (hXf s hs).2,smooth_congr (hXf t ht).2,
    setLIntegral_congr_fun measurableSet_Ioc fun τ hτ => Kac.Hard.production_same (power γ b) (hXf τ (hs.trans hτ.1.le)).2] at key
  exact key

/-- Proposition 13.3. The constant depends only on `γ` and on the constant `C_b` of the kernel. The limit is the
entropy of the Maxwellian with the mass, the momentum and the energy of the initial state. -/
def HardEquilibrium : Prop :=
  ∀ γ : ℝ, 0 ≤ γ → γ ≤ 1 → ∀ B : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ b, Kinetic.Hard γ b → Compared B b →
    ∀ f₀ f, ProbState f₀ → conservative (power γ b) f₀ f →
      (∀ s t, 1 ≤ s → s < t → total (productionB (power γ b) ∘ f) s t < ⊤ ∧ ∀ δ, 0 < δ → δ ≤ 1 →
        |entropy (smooth δ (f t)) - entropy (smooth δ (f s))| ≤ C * (total (productionB (power γ b) ∘ f) s t).toReal) ∧
      Tendsto (fun t => entropy (f t)) atTop (𝓝 (entropy (associated f₀)))

/-- Proposition 13.3, given the facts of Lemma 13.1(ii) and (iii) about the conservative solution. -/
theorem hard_equilibrium (hM : Kac.MomentsKept) (hE : Kac.EntropyKept) : HardEquilibrium := by
  intro γ h0 h1 B
  obtain ⟨C,hC,h⟩ := solution_scale γ h0 h1 B
  refine ⟨C,hC,fun b hh hB f₀ f hf₀ hf => ?_⟩
  obtain ⟨A,hA⟩ := Kac.Free.ample_of_hard hh
  have hK : Kac.Kept γ b f₀ f := ⟨hf,Kac.Free.energy_fixed hA hf₀ hf⟩
  have hbal := hE γ b hh f₀ hf₀ f hK
  have hmt : ∀ s t, 0 < s → s < t → (∫⁻ τ in Ioc s t, ∫⁻ v, ENNReal.ofReal (‖v‖ ^ (2+γ) * f τ v)) < ⊤ := by
    rcases h0.eq_or_lt with e | hγ
    · subst e
      exact Kac.Hard.moments_flat hK
    · exact Kac.Hard.moments_hard hM hh hγ hf₀ hK
  refine ⟨fun s t hs hst => ?_,Kac.Free.settle_free hM (fun e => by subst e; exact Kac.Free.warm_free hh) hh hf₀ ⟨hf,hbal⟩⟩
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hfin := ((hbal t (hs0.trans hst)).2 s t hs0.le hst.le le_rfl).1
  exact ⟨hfin,fun δ hd hd' => h b (Kac.Hard.steep_of_hard hh) hB f₀ f (weak_of_conservative hh hf₀ hf) s t hs0.le hst hfin (hmt s t hs0 hst) δ hd hd'⟩

end Kinetic.Printed
end
