module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacCasesRoot
public import Kinetic.KacCasesShift
public import Kinetic.SteadyResult

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic.Outside
open Unique Weak Graze Tail

variable {γ T : ℝ} {g : Density} {f : Path}

/-- The derivative of `√F` along a path. -/
def rootPath (f : Path) : CurrentL := fun t => rootOf (f t) (selectedPath f t)

theorem root_path_meas (hf : Measurable (Function.uncurry f)) : Measurable (Function.uncurry (rootPath f)) := by
  have hF : Measurable fun p : ℝ × Pair => binaryDensity (f p.1) p.2 :=
    (hf.comp (measurable_fst.prodMk (measurable_fst.comp (velocityEquiv.measurable.comp measurable_snd)))).mul
      (hf.comp (measurable_fst.prodMk (measurable_snd.comp (velocityEquiv.measurable.comp measurable_snd))))
  exact (hF.sqrt.const_mul 2).inv.smul (selected_measurable hf)

theorem root_path_finite (hl : -4 ≤ γ) (hu : γ < 0) (h : HSolL γ f T) : ∀ᵐ t ∂volume.restrict (Ioc 0 T), productionL γ (f t) < ⊤ := by
  have hrun := (course_of_sol hl hu h.1.1 (K := .landau) trivial h).run
  exact ae_lt_top' hrun.dmeas hrun.fin.ne

/-- With a finite production the derivative exists, and the production is the same number in both forms. -/
theorem root_at {u : Density} (hu : γ < 0) (ha : Admissible u) (hm : Measurable (selected u)) (hP : productionL γ u < ⊤) :
    AngularGradient u (selected u) ∧ RootGradient u (rootOf u (selected u)) ∧ rootProduction γ (rootOf u (selected u)) = productionL γ u := by
  have hg : AngularGradient u (selected u) := gradient_of_finite hP
  have e := root_production (γ := γ) ha.2.1 hg
  exact ⟨hg,root_gradient ha hm hg (root_local ha.1 hm hu (e.trans_lt hP)),e⟩

theorem root_path_good (hl : -4 ≤ γ) (hu : γ < 0) (h : HSolL γ f T) : ∀ᵐ t ∂volume.restrict (Ioc 0 T),
    AngularGradient (f t) (selectedPath f t) ∧ RootGradient (f t) (rootPath f t) ∧ rootProduction γ (rootPath f t) = productionL γ (f t) := by
  have hm : ∀ t, Measurable (selectedPath f t) := fun t => (selected_measurable h.1.2.1).of_uncurry_left
  filter_upwards [root_path_finite hl hu h,ae_restrict_mem measurableSet_Ioc] with t ht htT
  exact root_at hu (h.1.2.2.1 t ⟨htT.1.le,htT.2⟩) (hm t) ht

/-- The current is the same in both forms. -/
theorem root_path_current {t : ℝ} (h0 : ∀ v, 0 ≤ f t v) (h : AngularGradient (f t) (selectedPath f t)) (ψ : Pair → Vel) :
    (∫ z : Pair, inner ℝ (-(‖z.2‖ ^ γ * (2 * Real.sqrt (pairValue (f t) z.1 z.2))) • rootPath f t z) (ψ z)) =
      ∫ z : Pair, inner ℝ (naturalL γ (selectedPath f) t z) (ψ z) := by
  refine integral_congr_ae ?_
  filter_upwards [h.2.1] with z hz
  have h₀ := root_back (G := selectedPath f t) h0 hz
  have e : (-(‖z.2‖ ^ γ * (2 * Real.sqrt (pairValue (f t) z.1 z.2)))) • rootPath f t z = naturalL γ (selectedPath f) t z := by
    unfold naturalL
    rw [← h₀,smul_smul,neg_mul]
    rfl
  rw [e]

/-- The second bridge: an H-solution of the Landau equation satisfies all conditions in the definition of the source.
The derivative of `√F` comes from the one of `F` by the chain rule. -/
theorem entropy_solution (hl : -4 ≤ γ) (hu : γ < 0) (h : HSolL γ f T) (h1 : mass (f 0) = 1) : LandauEntropySolution γ f T := by
  have hT := h.1.1
  have hb := balance_of_sol hl hu hT (K := .landau) trivial h
  have good := root_path_good hl hu h
  refine ⟨h,conserves_admitted hl hu hT (K := .landau) trivial f h,h1,rootPath f,root_path_meas h.1.2.1,
    good.mono fun t ht => ht.2.1,fun t ht => ?_,fun φ hφ hc t ht => ?_⟩
  · obtain ⟨h₁,h₂⟩ := hb.2 0 t le_rfl ht.1 ht.2
    have part : (∫⁻ s in Ioc 0 t, rootProduction γ (rootPath f s)) = total (productionL γ ∘ f) 0 t := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht.2) good] with s hs using hs.2.2
    rw [part]
    exact ⟨hb.1 t ht,h₁,h₂.le⟩
  · have hm := landau_moving hl hu h hφ hc ht
    have part : (∫ s in Ioc 0 t, ∫ z : Pair, inner ℝ (-(‖z.2‖ ^ γ * (2 * Real.sqrt (pairValue (f s) z.1 z.2))) • rootPath f s z)
        (testL (fun v => φ (s,v)) z)) = ∫ s in Ioc 0 t, ∫ z : Pair, inner ℝ (naturalL γ (selectedPath f) s z) (testL (fun v => φ (s,v)) z) := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht.2) good,ae_restrict_mem measurableSet_Ioc] with s hs hsT
      exact root_path_current (h.1.2.2.1 s ⟨hsT.1.le,hsT.2.trans ht.2⟩).2.1 hs.1 _
    rw [part]
    exact hm

/-- In the moved coordinates the initial state satisfies the conditions of the source. -/
theorem trapped_smooth (hpos : ∀ v, 0 < g v) (ht : Trapped g) (hh : LocalHolder fun v => Real.log (g v)) :
    ∃ a, GaussianSmooth (slide a g) := by
  obtain ⟨M,⟨m,hm,a,θ,hθ,rfl⟩,c,hc,C,hC,hb⟩ := ht
  obtain ⟨hs,α,hα,N,K,hK,hH⟩ := hh
  let κ := m * (2 * Real.pi * θ) ^ (-3/2 : ℝ)
  have hκ : 0 < κ := by positivity
  have hM (v : Vel) : maxwellian m a θ (v+a) = κ * Real.exp (-(1/(2*θ)) * ‖v‖^2) := by
    unfold maxwellian
    rw [add_sub_cancel_right]
    congr 2
    ring
  refine ⟨a,⟨1/(2*θ),by positivity,c*κ,by positivity,C*κ,by positivity,fun v => ?_⟩,?_,?_⟩
  · have := hb (v+a)
    rw [hM] at this
    exact ⟨(le_of_eq (mul_assoc c κ _)).trans this.1,this.2.trans (le_of_eq (mul_assoc C κ _).symm)⟩
  · exact hs.comp (contDiff_id.add contDiff_const)
  · let δ := min α (1/2)
    have hδ : 0 < δ := lt_min hα (by norm_num)
    have hδα : δ ≤ α := min_le_left _ _
    let l : ℝ := N + (α - δ)
    have hA : 0 < K*(1+‖a‖)^N*2^(α-δ) := by positivity
    refine ⟨δ,hδ,(min_le_right _ _).trans_lt (by norm_num),l,K*(1+‖a‖)^N*2^(α-δ),hA,fun R hR v w hv hw => ?_⟩
    have hR0 : 0 < R := zero_lt_one.trans_le hR
    have e (x : Vel) : iteratedFDeriv ℝ 2 (fun v => Real.log (slide a g v)) x =
        iteratedFDeriv ℝ 2 (fun v => Real.log (g v)) (x+a) :=
      iteratedFDeriv_comp_add_right (f := fun v => Real.log (g v)) 2 a x
    rw [e,e]
    have hR' : 1 ≤ R + ‖a‖ := by linarith [norm_nonneg a]
    have h₁ := hH (R+‖a‖) hR' (v+a) (w+a) ((norm_add_le _ _).trans (by linarith)) ((norm_add_le _ _).trans (by linarith))
    rw [add_sub_add_right_eq_sub] at h₁
    refine h₁.trans ?_
    have h₂ : (R+‖a‖)^N ≤ (1+‖a‖)^N * R^N := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ N
      nlinarith [norm_nonneg a,mul_nonneg (norm_nonneg a) (sub_nonneg.mpr hR)]
    have h₃ : ‖v-w‖^α ≤ (2*R)^(α-δ) * ‖v-w‖^δ := by
      rcases (norm_nonneg (v-w)).eq_or_lt with h0 | h0
      · rw [← h0,Real.zero_rpow hα.ne',Real.zero_rpow hδ.ne',mul_zero]
      · have h₄ : ‖v-w‖ ≤ 2*R := (norm_sub_le _ _).trans (by linarith)
        have h₅ : ‖v-w‖^α = ‖v-w‖^(α-δ) * ‖v-w‖^δ := by rw [← Real.rpow_add h0]; congr 1; ring
        rw [h₅]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow h0.le h₄ (by linarith)) (Real.rpow_nonneg h0.le _)
    have h₆ : R^l = R^N * R^(α-δ) := by
      simp only [l]
      rw [Real.rpow_add hR0,Real.rpow_natCast]
    rw [h₆]
    rw [Real.mul_rpow (by norm_num) hR0.le] at h₃
    have h₇ : 0 ≤ ‖v-w‖^α := Real.rpow_nonneg (norm_nonneg _) _
    calc K*(R+‖a‖)^N*‖v-w‖^α ≤ K*((1+‖a‖)^N*R^N)*((2^(α-δ)*R^(α-δ))*‖v-w‖^δ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h₂ hK.le) h₃ h₇ (by positivity)
      _ = _ := by ring

/-- Uniqueness for very soft potentials, from the theorem of the source. -/
theorem tabary_unique (ta : TabaryUniqueness) (hl : -3 ≤ γ) (hh : γ ≤ -2) (hg : ProbState g) (hpos : ∀ v, 0 < g v)
    (ht : Trapped g) (hs : LocalHolder fun v => Real.log (g v)) : UniqueThrough (globalL γ g) ⊤ := by
  intro f hf f' hf' t htime
  have hl4 : -4 ≤ γ := by linarith
  have hu : γ < 0 := by linarith
  obtain ⟨a,ha⟩ := trapped_smooth hpos ht hs
  have hga : ProbState (slide a g) := by
    obtain ⟨h₁,h₂,-⟩ := slide_adm a hg.1
    exact ⟨h₁,h₂.trans hg.2.1,slide_entropy a hg.2.2⟩
  have key (f : Path) (hf : globalL γ g f) (T : ℝ) (hT : T > 0) : LandauEntropySolution γ (fun t => slide a (f t)) T := by
    refine entropy_solution hl4 hu (slide_solution a (hf.2 T hT)) ?_
    have := (slide_adm a ((hf.2 1 one_pos).1.2.2.1 0 ⟨le_rfl,zero_le_one⟩)).2.1
    exact this.trans ((integral_congr_ae hf.1).trans hg.2.1)
  exact slide_cancel a (ta γ hl hh (slide a g) hga ha _ _ (key f hf) (key f' hf') (slide_congr a hf.1) (slide_congr a hf'.1)
    t htime.1)

end Kinetic.Outside
end
