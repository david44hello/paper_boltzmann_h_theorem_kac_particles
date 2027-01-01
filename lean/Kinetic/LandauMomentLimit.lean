module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.LandauMomentExchange

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic


section
variable {γ T s t : ℝ} {f : Path} {G : CurrentL} {p : Density} {φ : ℕ → Density} {M : ℝ}

theorem angular_moment_limit (hγ : γ ≤ 0) (hf : EnergyBound f T)
    (hv : Measurable (Function.uncurry (naturalL γ G)))
    (hs : 0 ≤ s) (ht : t ≤ T)
    (hi : Integrable (arcCurrent (naturalL γ G)) ((volume.restrict (Ioc s t)).prod volume))
    (hg : ∀ᵐ τ ∂volume.restrict (Ioc s t), AngularGradient (f τ) (G τ))
    (h : MomentTests p φ M) (i : Fin 3) :
    Tendsto (fun n => ∫ x, directTermL (naturalL γ G) (φ n) i x
      ∂(volume.restrict (Ioc s t)).prod volume) atTop (𝓝 0) := by
  let μ := (volume.restrict (Ioc s t)).prod (volume : Measure Pair)
  let V := naturalL γ G
  have hlim := angularSecond_limit h
  obtain ⟨hp,_,hl,hφ,he,_,hM,hb⟩ := h
  have mn n := nearTermL_measurable hv (hφ n) i
  have mf n := farTermL_measurable hf.2.1 (hφ n) γ i
  have hn n : ∀ᵐ x ∂μ, ‖nearTermL V (φ n) i x‖ ≤ 2*M * arcCurrent V x :=
    ae_of_all _ (nearTermL_bound (hφ n) hM (hb n) V i)
  have hF n : ∀ᵐ x ∂μ, ‖farTermL γ f (φ n) i x‖ ≤ M * pairBudget f x :=
    (interval_good hs ht).mono fun x hx =>
      farTermL_bound (hφ n) hM (hb n) hγ f i x (hf.2.2.1 _ hx)
  have hi₁ := hi.const_mul (2*M)
  have hi₂ := (pairBudget_integrable hf hs ht).const_mul M
  have h₁ : Tendsto (fun n => ∫ x, nearTermL V (φ n) i x ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero (μ := μ) (G := ℝ)]
    refine tendsto_integral_of_dominated_convergence _ (fun n =>
      (mn n).aestronglyMeasurable) hi₁ hn ?_
    filter_upwards with x
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [angular_test_limit hp hφ he x.2] with n hzero
    simp [nearTermL,directTermL,hzero,hl]
  have h₂ : Tendsto (fun n => ∫ x, farTermL γ f (φ n) i x ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero (μ := μ) (G := ℝ)]
    refine tendsto_integral_of_dominated_convergence _ (fun n =>
      (mf n).aestronglyMeasurable) hi₂ hF ?_
    filter_upwards with x
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hlim x.2 i] with n hzero
    simp [farTermL,hzero]
  have hsum := h₁.add h₂
  rw [add_zero] at hsum
  refine hsum.congr' (Eventually.of_forall fun n => ?_)
  exact (moment_exchange (hφ n) i hg (directTermL_integrable hv hi (hφ n) i)
    (hi₁.mono' (mn n).aestronglyMeasurable (hn n))
    (hi₂.mono' (mf n).aestronglyMeasurable (hF n))).symm

theorem vanishing_landau_tests {a : ℝ} (ha : 0 < a) (hu : a ≤ 4)
    (h : CurveL (-a) f (naturalL (-a) G) T)
    (hg : ∀ᵐ τ ∂volume.restrict (Ioc 0 T), AngularGradient (f τ) (G τ))
    (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T) : VanishingTests (f t) (f s) := by
  intro p φ M hφ
  let μ := (volume.restrict (Ioc s t)).prod (volume : Measure Pair)
  let V := naturalL (-a) G
  have hi := landau_curve_arc ha hu h hs ht
  have hlim := angular_moment_limit (neg_nonpos.mpr ha.le) h.1 h.2.1 hs ht hi
    (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc hs ht) hg) hφ
  have hsum := (tendsto_finsetSum Finset.univ (fun i _ => hlim i)).const_mul 2
  simp only [Finset.sum_const_zero,mul_zero] at hsum
  refine hsum.congr' (Eventually.of_forall fun n => ?_)
  have htest := hφ.2.2.2.1 n
  obtain ⟨hint,he⟩ := h.2.2.2 _ _ hs hst ht _ htest
  have heq : flowL V (φ n) = fun x => ∑ i, directTermL V (φ n) i x := by
    funext x
    exact inner_sum _ _
  have hh : (∫ v, φ n v * (f t v - f s v)) = 2 * ∫ x, flowL V (φ n) x ∂μ :=
    he.trans (congrArg (fun x : ℝ => 2*x) (integral_prod _ hint).symm)
  dsimp only
  rw [hh,heq,integral_finsetSum _ (fun i _ => directTermL_integrable h.2.1 hi htest i)]

theorem landau_conserves (hlo : -4 ≤ γ) (hhi : γ < 0) (ht : 0 < T) :
    Conserves γ .landau T := by
  intro f hf t hmem
  change HSolL γ f T at hf
  rcases hmem.1.eq_or_lt with he|he
  · subst t
    exact ⟨rfl,rfl,rfl⟩
  obtain ⟨G,hg,hm,hcont⟩ := jointly_measurable_gradient γ hlo hhi T ht f hf
  have hc : CurveL γ f (naturalL γ G) T := by
    refine ⟨hf.1,hm,?_,hcont⟩
    refine lt_of_eq_of_lt (lintegral_congr_ae ?_) (sqrt_budget hf.2.2.1).1
    filter_upwards [hg] with τ hτ
    have e : actionL γ (f τ) (naturalL γ G τ) = productionL γ (f τ) :=
      (natural_landau_action γ (f τ) (G τ)).trans (production_eq_of_gradient hτ).symm
    exact congrArg (fun x : ℝ≥0∞ => x^(1/2:ℝ)) e
  refine recover_moments (hf.1.2.2.1 t hmem) (hf.1.2.2.1 0 ⟨le_rfl,ht.le⟩) ?_
  have ha : 0 < -γ := neg_pos.mpr hhi
  have hu : -γ ≤ 4 := by linarith
  exact vanishing_landau_tests ha hu (G := G) (by simpa only [neg_neg] using hc)
    hg le_rfl he hmem.2

end

end Kinetic
end
