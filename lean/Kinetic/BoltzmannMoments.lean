module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.TruncatedCollision
public import Kinetic.LandauMomentLimit

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic


def smallTermB (γ : ℝ) (b : ℝ → ℝ) (f : Path) (φ : Density) :=
  (largeSet 0)ᶜ.indicator (directTermB γ b f φ)

theorem smallTermB_bound {φ : Density} {M : ℝ} (h : IsTest φ)
    (hM : 0 ≤ M) (hb : GradientBound φ M) (γ : ℝ) (b : ℝ → ℝ) (f : Path)
    (p : ℝ × Collision) :
    ‖smallTermB γ b f φ p‖ ≤ M * ‖smallCollision γ b f p‖ := by
  have ha : 0 ≤ impact p.2 := Real.arccos_nonneg _
  rcases le_or_gt ‖p.2.1.2‖ 1 with h₁|h₁
  · have hn : p ∈ (largeSet 0)ᶜ := fun he => not_lt.mpr h₁ he.1
    rw [smallTermB,indicator_of_mem hn,directTermB,smallCollision,ite_eq_left h₁,
      norm_mul,norm_mul,Real.norm_eq_abs (jump _ _),Real.norm_of_nonneg
        (mul_nonneg ha (sq_nonneg _)),mul_left_comm M]
    exact mul_le_mul_of_nonneg_left (impact_jump_bound h hM hb p.2) (norm_nonneg _)
  have he : p ∈ largeSet 0 := ⟨h₁,ha⟩
  rw [smallTermB,indicator_of_notMem (notMem_compl_iff.mpr he),norm_zero]
  exact mul_nonneg hM (norm_nonneg _)

theorem boltzmann_test_limit {γ T s t : ℝ} {b : ℝ → ℝ} {f : Path}
    (hlo : -4 ≤ γ) (hhi : γ < 0) (hb : Measurable b)
    (hp : ∀ θ ∈ Ioo 0 Real.pi, 0 ≤ b θ) (hfin : angularMoment b 2 < ⊤)
    (hf : HSolB (power γ b) f T) (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T) :
    VanishingTests (f t) (f s) := by
  let := collision_sigma_finite
  let μ := volume.restrict (Ioc s t)
  let ν := μ.prod collisionLaw
  intro g φ M h
  have htest := h.2.2.2.1
  have hM := h.2.2.2.2.2.2.1
  have hl := h.2.2.2.2.2.2.2
  have hgood : ∀ᵐ p ∂ν, Admissible (f p.1) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)]
      with p ht'
    exact hf.1.2.2.1 _ ⟨hs.trans ht'.1.le,ht'.2.trans ht⟩
  have hi := collisionBudget_integrable hb hp hfin hf.1 hs ht
  have hj := smallCollision_integrable hlo hb hp hfin hf hs ht
  let D n := directTermB γ b f (φ n)
  let S n := smallTermB γ b f (φ n)
  let A n := (largeSet 0).indicator (axialTerm γ b f (φ n))
  have hd n : Integrable (D n) ν := (hf.2.2.2 s t hs hst ht _ (htest n)).1
  have hs' n : Integrable (S n) ν := (hd n).indicator (measurable_largeSet _).compl
  have ha n : Measurable (A n) := axialTerm_measurable hb hf.1.2.1 _ (htest n)
  have hbound n : ∀ᵐ p ∂ν, ‖A n p‖ ≤ 3*M * collisionBudget b f p :=
    hgood.mono fun p h' => largeTerm_axial_bound hhi.le b f p h' (htest n) hM (hl n)
  have hi' := hi.const_mul (3*M)
  have hint n : Integrable (A n) ν := hi'.mono' (ha n).aestronglyMeasurable (hbound n)
  have h₁ : Tendsto (fun n => ∫ p, S n p ∂ν) atTop (𝓝 0) := by
    rw [← integral_zero (μ := ν) (G := ℝ)]
    refine tendsto_integral_of_dominated_convergence _ (fun n => (hs' n).aestronglyMeasurable)
      (hj.norm.const_mul M) (fun n => ae_of_all _ (smallTermB_bound (htest n) hM (hl n) γ b f)) ?_
    filter_upwards with p
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [jump_moment_limit h p.2] with n hn
    simp [S,smallTermB,indicator,directTermB,hn]
  have h₂ : Tendsto (fun n => ∫ p, A n p ∂ν) atTop (𝓝 0) := by
    rw [← integral_zero (μ := ν) (G := ℝ)]
    refine tendsto_integral_of_dominated_convergence _ (fun n => (ha n).aestronglyMeasurable)
      hi' hbound ?_
    filter_upwards with p
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [jump_moment_limit h p.2,jump_moment_limit h (axialFlip p.2)] with n hn hm
    have he : axialJump (φ n) p.2 = 0 := (congrArg₂ (· + ·) hn hm).trans (add_zero _)
    simp [A,indicator,axialTerm,he]
  have hsum := (h₂.add h₁).div_const 4
  simp only [add_zero,zero_div] at hsum
  refine hsum.congr' (Eventually.of_forall fun n => ?_)
  have hcut := (hd n).indicator (measurable_largeSet 0)
  have hex : (∫ p, (largeSet 0).indicator (D n) p ∂ν) = ∫ p, A n p ∂ν := by
    refine tendsto_nhds_unique ((integral_largeSet_limit hcut).congr' ?_)
      (integral_largeSet_limit (hint n))
    exact Eventually.of_forall fun m => truncated_exchange hhi.le hb hf.1.2.1 hgood hi
      (htest n) hM (hl n) (reciprocalWidth_pos m)
  have e : (∫ v, φ n v * (f t v - f s v)) = (∫ p, D n p ∂ν) / 4 :=
    (hf.2.2.2 s t hs hst ht _ (htest n)).2.trans
      (congrArg (fun x : ℝ => x/4) (integral_prod _ (hd n)).symm)
  have hel (p) : (largeSet 0).indicator (D n) p + S n p = D n p := by
    by_cases hh : p ∈ largeSet 0 <;> simp [S,D,smallTermB,indicator,hh]
  dsimp only
  rw [e,← hex,← integral_add hcut (hs' n)]
  simp_rw [hel]

theorem boltzmann_conserves {γ T : ℝ} (hlo : -4 ≤ γ) (hhi : γ < 0)
    {b : ℝ → ℝ} (hb : Measurable b) (hp : ∀ θ ∈ Ioo 0 Real.pi, 0 ≤ b θ)
    (hfin : angularMoment b 2 < ⊤) (ht : 0 < T) :
    Conserves γ (.boltzmann b) T := by
  intro f hf t hmem
  change HSolB (power γ b) f T at hf
  rcases hmem.1.eq_or_lt with he|he
  · subst t
    exact ⟨rfl,rfl,rfl⟩
  exact recover_moments (hf.1.2.2.1 t hmem) (hf.1.2.2.1 0 ⟨le_rfl,ht.le⟩)
    (boltzmann_test_limit hlo hhi hb hp hfin hf le_rfl he hmem.2)

/-- Corollary 5.1. For Boltzmann only the second angular moment is required. -/
theorem conservation_laws : corCons := by
  intro γ hlo hhi K hK T ht
  cases K with
  | landau => exact landau_conserves hlo hhi ht
  | boltzmann b => exact boltzmann_conserves hlo hhi hK.1 hK.2.1 hK.2.2 ht

end Kinetic
end
