module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.NoCutEndRandom

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Kinetic.Kac
open scoped ENNReal Topology NNReal
namespace Kinetic.NoCut
variable {γ : ℝ} {b : ℝ → ℝ} {f₀ : Density} {C : ℝ → ℝ}

/-- The entropy of a state above its minimum is bounded by its energy and its entropy. -/
theorem gap_bound {E H : ℝ} (h : BoundedData E H f₀) :
    entropy f₀ - entropy (associated f₀) ≤ H - Real.log (1 * (2 * Real.pi * 1) ^ (-3/2 : ℝ)) + E/2 := by
  obtain ⟨h0,hE,hH⟩ := h
  obtain ⟨u,θ,hθ,eg,ga,gm,gp⟩ := associated_state h0
  have hsg : SameMoments (associated f₀) f₀ := Tail.associated_same h0.1 (by rw [h0.2.1]; exact one_pos) ga
  have hfin : EntropyFinite (associated f₀) := by
    rw [eg] at ga gm ⊢
    exact (log_mean hθ ga gm).1
  obtain ⟨m1,m2,m3⟩ := maxwell_state (0 : Vel) one_pos
  have h₁ := (kl_real ga.2.1 m3 ga.2.2.1 m1.2.2.1 (gm.trans m2.symm) hfin (log_mean one_pos ga gm).1).2
  rw [(log_mean one_pos ga gm).2] at h₁
  have h₂ : Tail.around (0 : Vel) (associated f₀) = energy (associated f₀) := by
    unfold Tail.around energy
    simp only [sub_zero]
  rw [h₂,hsg.2.2] at h₁
  change 0 ≤ entropy (associated f₀) - _ at h₁
  linarith

theorem associated_of_same {f g : Density} (h : SameMoments f g) : associated f = associated g := by
  unfold associated
  rw [h.1,h.2.1,h.2.2]

theorem gain_late (hg : 0 < γ) {t : ℝ} (ht : 1 ≤ t) : gainBound γ C 3 t ≤ ENNReal.ofReal (2 * max (C 3) 0) := by
  refine ENNReal.ofReal_le_ofReal ?_
  have h₁ : t ^ (-(3-2)/γ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht (div_nonpos_of_nonpos_of_nonneg (by norm_num) hg.le)
  have h₂ : 0 ≤ t ^ (-(3-2)/γ) := Real.rpow_nonneg (by linarith) _
  have h₃ := le_max_left (C 3) 0
  have h₄ := le_max_right (C 3) 0
  calc C 3 * (1 + t ^ (-(3-2)/γ)) ≤ max (C 3) 0 * (1 + t ^ (-(3-2)/γ)) := mul_le_mul_of_nonneg_right h₃ (by linarith)
    _ ≤ _ := by nlinarith

/-- One time serves all random solutions whose initial states have bounded energy and entropy. -/
theorem uniform_time (hb : Measurable b) (hg : 0 < γ) (hs : Static γ b) (C : ℝ → ℝ) (E H : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T ≥ (0:ℝ), ∀ f₀, BoundedData E H f₀ → ∀ (Ω : Type) (_ : MeasurableSpace Ω) (ρ : Measure Ω) (X : Ω → ℝ → Cloud),
      Random γ b f₀ C ρ X → (∫ ω, entropy (dens (X ω T)) ∂ρ) ≤ entropy (associated f₀) + ε := by
  let G := max (H - Real.log (1 * (2 * Real.pi * 1) ^ (-3/2 : ℝ)) + E/2) 0
  have hG : 0 ≤ G := le_max_right _ _
  let a := 2 * max (C 3) 0
  have ha : 0 ≤ a := mul_nonneg (by norm_num) (le_max_right _ _)
  let A := 3 * (G * a + 1)/ε
  have hA : 0 < A := by positivity
  obtain ⟨δ,hδ,hst⟩ := hs (ε/3) (by positivity) E H A
  let S := 3 * (G * (G+1) + 1)/(ε * δ)
  have hS : 0 < S := by positivity
  refine ⟨1+S,by linarith,fun f₀ h₀ Ω _ ρ X hR => ?_⟩
  have hρ := hR.prob
  let T := 1+S
  let c₀ := entropy (associated f₀)
  let e (ω : Ω) (t : ℝ) := entropy (dens (X ω t)) - c₀
  let D (ω : Ω) (t : ℝ) := productionB (power γ b) (dens (X ω t))
  have hXt (t : ℝ) : Measurable (fun ω => X ω t) := hR.meas.comp measurable_prodMk_right
  have hdmeas : Measurable (fun μ : Cloud => productionB (power γ b) (dens μ)) := production_cloud γ hb
  have hjoint : Measurable (fun q : Ω × ℝ => D q.1 q.2) := hdmeas.comp hR.meas
  have hem (t : ℝ) : Measurable (fun ω => e ω t) := (entropy_dens_meas.comp (hXt t)).sub_const _
  have hgap : entropy f₀ - c₀ ≤ G := (gap_bound h₀).trans (le_max_left _ _)
  -- the entropies decrease and lie in a fixed interval
  have hdec : ∀ᵐ ω ∂ρ, ∀ s t, 0 ≤ s → s ≤ t → e ω t ≤ e ω s := by
    filter_upwards [hR.full] with ω hω s t hs hst
    have h := ((hω.1.2.1 (t+1) (by linarith)).2 s t hs hst (by linarith)).2
    have := ENNReal.toReal_nonneg (a := total (productionB (power γ b) ∘ fun t => dens (X ω t)) s t)
    change entropy (dens (X ω t)) - c₀ ≤ entropy (dens (X ω s)) - c₀
    linarith
  have hnn : ∀ᵐ ω ∂ρ, ∀ t, 0 ≤ t → 0 ≤ e ω t := hR.full.mono fun ω hω t ht => (Full.tail h₀.1 hω ht).2.1
  have hzero : ∀ᵐ ω ∂ρ, e ω 0 ≤ G := by
    filter_upwards [hR.full] with ω hω
    have : entropy (dens (X ω 0)) = entropy f₀ := entropy_congr hω.1.1.1
    change entropy (dens (X ω 0)) - c₀ ≤ G
    rw [this]; exact hgap
  have hup : ∀ᵐ ω ∂ρ, ∀ t, 0 ≤ t → e ω t ≤ G := by
    filter_upwards [hdec,hzero] with ω h₁ h₂ t ht using (h₁ 0 t le_rfl ht).trans h₂
  -- a time with a small mean production
  have hmean : ∃ τ ∈ Ioc (1:ℝ) T, (∫⁻ ω, D ω τ ∂ρ) ≤ ENNReal.ofReal ((G+1)/S) := by
    by_contra hcon
    push_neg at hcon
    have h₁ : ENNReal.ofReal (G+1) ≤ ∫⁻ τ in Ioc (1:ℝ) T, ∫⁻ ω, D ω τ ∂ρ := by
      calc ENNReal.ofReal (G+1) = ∫⁻ _ in Ioc (1:ℝ) T, ENNReal.ofReal ((G+1)/S) := by
            rw [setLIntegral_const,Real.volume_Ioc,← ENNReal.ofReal_mul (by positivity)]
            congr 1
            simp only [T]
            field_simp
            ring
        _ ≤ _ := setLIntegral_mono' measurableSet_Ioc fun τ hτ => (hcon τ hτ).le
    have h₂ : (∫⁻ τ in Ioc (1:ℝ) T, ∫⁻ ω, D ω τ ∂ρ) ≤ ENNReal.ofReal G := by
      rw [← lintegral_lintegral_swap (μ := ρ) (ν := volume.restrict (Ioc (1:ℝ) T)) (f := fun ω τ => D ω τ) hjoint.aemeasurable]
      calc (∫⁻ ω, (∫⁻ τ in Ioc (1:ℝ) T, D ω τ) ∂ρ) ≤ ∫⁻ _, ENNReal.ofReal G ∂ρ := by
            refine lintegral_mono_ae ?_
            filter_upwards [hR.full,hup] with ω hω h₃
            refine (lintegral_mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi zero_le_one))).trans ?_
            refine ((Full.tail h₀.1 hω le_rfl).2.2).le.trans (ENNReal.ofReal_le_ofReal (h₃ 0 le_rfl))
        _ = _ := by simp
    have := (ENNReal.ofReal_le_ofReal_iff hG).mp (h₁.trans h₂)
    linarith
  obtain ⟨τ,hτ,hDτ⟩ := hmean
  have hτ0 : 0 ≤ τ := by linarith [hτ.1]
  have hthird : (∫⁻ ω, gauge 3 (X ω τ) ∂ρ) ≤ ENNReal.ofReal a :=
    (hR.gain hg 3 (by norm_num) τ (by linarith [hτ.1])).trans (gain_late hg hτ.1.le)
  -- the entropy at that time
  have hpoint : ∀ᵐ ω ∂ρ, ENNReal.ofReal (e ω τ) ≤ ENNReal.ofReal (ε/3) +
      (ENNReal.ofReal G * (gauge 3 (X ω τ) / ENNReal.ofReal A) + ENNReal.ofReal G * (D ω τ / ENNReal.ofReal δ)) := by
    filter_upwards [hR.full,hR.ac,hup] with ω hω hac h₃
    have hA0 : ENNReal.ofReal A ≠ 0 := (ENNReal.ofReal_pos.mpr hA).ne'
    have hδ0 : ENNReal.ofReal δ ≠ 0 := (ENNReal.ofReal_pos.mpr hδ).ne'
    have hbig {x y : ℝ≥0∞} (hy0 : y ≠ 0) (hy : y ≠ ⊤) (h : y < x) : ENNReal.ofReal G ≤ ENNReal.ofReal G * (x/y) := by
      refine le_mul_of_one_le_right' ?_
      rw [ENNReal.le_div_iff_mul_le (Or.inl hy0) (Or.inl hy),one_mul]
      exact h.le
    by_cases c₁ : gauge 3 (X ω τ) ≤ ENNReal.ofReal A
    · by_cases c₂ : D ω τ ≤ ENNReal.ofReal δ
      · refine le_trans (ENNReal.ofReal_le_ofReal ?_) le_self_add
        have hw := hω.1.1.2.2.1 τ hτ0
        have hsame := weak_moments h₀.1 hω.1.1 hτ0
        have hent := (Full.tail h₀.1 hω hτ0).1
        have h₄ : entropy (dens (X ω τ)) ≤ H := by
          have h₅ : entropy (dens (X ω τ)) ≤ entropy f₀ := by
            have h₆ := ((hω.1.2.1 (τ+1) (by linarith)).2 0 τ le_rfl hτ0 (by linarith)).2
            have := ENNReal.toReal_nonneg (a := total (productionB (power γ b) ∘ fun t => dens (X ω t)) 0 τ)
            have h₇ : entropy (dens (X ω 0)) = entropy f₀ := entropy_congr hω.1.1.1
            change entropy (dens (X ω τ)) + _ = entropy (dens (X ω 0)) at h₆
            linarith
          exact h₅.trans h₀.2.2
        have h₈ : (∫⁻ v, ENNReal.ofReal (‖v‖^3 * dens (X ω τ) v)) ≤ ENNReal.ofReal A := by
          refine le_trans (le_of_eq ?_) c₁
          unfold gauge
          rw [dens_lintegral (hac τ hτ0) (by fun_prop)]
          refine lintegral_congr fun v => ?_
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _)]
          rw [show ‖v‖ ^ (3:ℝ) = ‖v‖ ^ 3 by exact_mod_cast Real.rpow_natCast ‖v‖ 3]
        have h₉ := hst (dens (X ω τ)) ⟨⟨hw.1,hw.2.1,hent⟩,by rw [hsame.2.2]; exact h₀.2.1,h₄⟩ h₈ c₂
        rw [associated_of_same hsame] at h₉
        change entropy (dens (X ω τ)) - c₀ ≤ ε/3
        linarith
      · refine (ENNReal.ofReal_le_ofReal (h₃ τ hτ0)).trans ?_
        exact ((hbig hδ0 ENNReal.ofReal_ne_top (not_le.mp c₂)).trans le_add_self).trans le_add_self
    · refine (ENNReal.ofReal_le_ofReal (h₃ τ hτ0)).trans ?_
      exact ((hbig hA0 ENNReal.ofReal_ne_top (not_le.mp c₁)).trans le_self_add).trans le_add_self
  have hint : (∫⁻ ω, ENNReal.ofReal (e ω τ) ∂ρ) ≤ ENNReal.ofReal ε := by
    have m₁ : Measurable fun ω => gauge 3 (X ω τ) := (gauge_borel 3).comp (hXt τ)
    have m₂ : Measurable fun ω => D ω τ := hdmeas.comp (hXt τ)
    refine (lintegral_mono_ae hpoint).trans ?_
    rw [lintegral_add_left measurable_const,lintegral_add_left ((m₁.div_const _).const_mul _),
      lintegral_const_mul _ (m₁.div_const _),lintegral_const_mul _ (m₂.div_const _),lintegral_const,measure_univ,mul_one]
    simp only [div_eq_mul_inv]
    rw [lintegral_mul_const _ m₁,lintegral_mul_const _ m₂,← ENNReal.ofReal_inv_of_pos hA,← ENNReal.ofReal_inv_of_pos hδ]
    calc _ ≤ ENNReal.ofReal (ε * 3⁻¹) + (ENNReal.ofReal G * (ENNReal.ofReal a * ENNReal.ofReal A⁻¹) +
          ENNReal.ofReal G * (ENNReal.ofReal ((G+1)/S) * ENNReal.ofReal δ⁻¹)) := by gcongr
      _ = ENNReal.ofReal (ε * 3⁻¹ + (G * (a * A⁻¹) + G * ((G+1)/S * δ⁻¹))) := by
          rw [← ENNReal.ofReal_mul ha,← ENNReal.ofReal_mul hG,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul hG,
            ← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h₁ : G * (a * A⁻¹) ≤ ε * 3⁻¹ := by
            simp only [A]
            rw [show G * (a * (3 * (G * a + 1)/ε)⁻¹) = ε * 3⁻¹ * (G * a/(G * a + 1)) by field_simp]
            exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
          have h₂ : G * ((G+1)/S * δ⁻¹) ≤ ε * 3⁻¹ := by
            simp only [S]
            rw [show G * ((G+1)/(3 * (G * (G+1) + 1)/(ε * δ)) * δ⁻¹) = ε * 3⁻¹ * (G * (G+1)/(G * (G+1) + 1)) by field_simp]
            exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
          linarith
  -- after that time the entropy is not larger
  have hi (t : ℝ) (ht : 0 ≤ t) : Integrable (fun ω => e ω t) ρ := by
    refine Integrable.of_bound (hem t).aestronglyMeasurable G ?_
    filter_upwards [hnn,hup] with ω h₁ h₂
    rw [Real.norm_of_nonneg (h₁ t ht)]
    exact h₂ t ht
  have hT0 : 0 ≤ T := by simp only [T]; linarith
  have h₁ : (∫ ω, e ω T ∂ρ) ≤ ε := by
    have h₂ : (∫ ω, e ω T ∂ρ) ≤ ∫ ω, e ω τ ∂ρ := integral_mono_ae (hi T hT0) (hi τ hτ0) (hdec.mono fun ω h => h τ T hτ0 hτ.2)
    have h₃ := ofReal_integral_eq_lintegral_ofReal (hi τ hτ0) (hnn.mono fun ω h => h τ hτ0)
    rw [← h₃] at hint
    exact h₂.trans ((ENNReal.ofReal_le_ofReal_iff hε.le).mp hint)
  have h₂ : (∫ ω, e ω T ∂ρ) = (∫ ω, entropy (dens (X ω T)) ∂ρ) - c₀ := by
    have h₃ : Integrable (fun ω => entropy (dens (X ω T))) ρ := ((hi T hT0).add (integrable_const c₀)).congr
      (ae_of_all _ fun ω => by simp [e])
    simp only [e]
    rw [integral_sub h₃ (integrable_const _)]
    simp
  change (∫ ω, entropy (dens (X ω T)) ∂ρ) ≤ c₀ + ε
  linarith

end Kinetic.NoCut
end
