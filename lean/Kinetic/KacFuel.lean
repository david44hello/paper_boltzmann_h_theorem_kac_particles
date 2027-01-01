module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacCore
public import Kinetic.KacStarts
public import Kinetic.KacMixed
public import Kinetic.KacLowerB

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Kinetic.Weak
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac

/-- The facts about the limit equation that the assembly uses. -/
structure Fuel (γ : ℝ) (K : Dynamics) (S : SolClass) (f₀ : Density) : Prop where
  random : ∀ (P : ℝ → ProbabilityMeasure Cloud), ContinuousOn P (Ici 0) → ∀ μ₀ : Cloud,
    (μ₀ : Measure Vel) = densityLaw f₀ → (P 0 : Measure Cloud) = Measure.dirac μ₀ →
    (∀ t ≥ 0, ∀ᵐ μ : Cloud ∂(P t : Measure Cloud), (μ : Measure Vel) ≪ volume ∧ warmth μ ≤ ENNReal.ofReal (energy f₀)) →
    (∫⁻ t in Ioi (0:ℝ), ∫⁻ μ, prodD γ K (dens μ) ∂(P t : Measure Cloud)) < ⊤ →
    (∀ (m : ℕ) (ψ : (Fin m → ℝ) → ℝ) (φ : Fin m → Density), ContDiff ℝ 1 ψ → (∀ i, IsTest (φ i)) →
      ∀ s t, 0 ≤ s → s ≤ t → (∫ μ, cyl ψ φ μ ∂(P t : Measure Cloud)) - (∫ μ, cyl ψ φ μ ∂(P s : Measure Cloud)) =
        ∫ τ in Ioc s t, ∫ μ, fderiv ℝ ψ (fun i => avg (φ i) μ) (fun i => pairing γ K (φ i) (dens μ)) ∂(P τ : Measure Cloud)) →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ρ : Measure Ω) (X : Ω → ℝ → Cloud), IsProbabilityMeasure ρ ∧
      Measurable (Function.uncurry X) ∧ (∀ t ≥ 0, ρ.map (fun ω => X ω t) = P t) ∧
      ∀ᵐ ω ∂ρ, (∀ t ≥ 0, (X ω t : Measure Vel) ≪ volume ∧ warmth (X ω t) ≤ ENNReal.ofReal (energy f₀)) ∧
        S (fun t => dens (X ω t))
  balance : ∀ f, S f → ∀ T > 0, Balance f (prodD γ K ∘ f) T
  settle : ∀ f, S f → Tendsto (fun t => entropy (f t)) atTop (𝓝 (entropy (associated f₀)))
  start : ∀ f, S f → f 0 =ᵐ[volume] f₀

/-! ### Compactness -/

/-- Laws with a common bound for the mean energy form a relatively compact set. -/
theorem laws_compact (C : ℝ) : IsCompact {R : ProbabilityMeasure Cloud | (∫⁻ μ, warmth μ ∂(R : Measure Cloud)) ≤ ENNReal.ofReal C} := by
  let S := {R : ProbabilityMeasure Cloud | (∫⁻ μ, warmth μ ∂(R : Measure Cloud)) ≤ ENNReal.ofReal C}
  have hcl : IsClosed S := by
    have hN (N : ℕ) : IsClosed {R : ProbabilityMeasure Cloud | (∫⁻ μ, ENNReal.ofReal (avg (coolAt N) μ) ∂(R : Measure Cloud)) ≤ ENNReal.ofReal C} := by
      have hc := avg_continuous (coolAt_cont N) (coolAt_bdd N)
      have h0 (μ) : 0 ≤ avg (coolAt N) μ := integral_nonneg (coolAt_nn N)
      have hb (μ : Cloud) : |avg (coolAt N) μ| ≤ N := by
        have := norm_integral_le_of_norm_le_const (μ := (μ : Measure Vel)) (f := coolAt N) (ae_of_all _ (coolAt_bdd N))
        rwa [probReal_univ,mul_one] at this
      have he (R : ProbabilityMeasure Cloud) : (∫⁻ μ, ENNReal.ofReal (avg (coolAt N) μ) ∂(R : Measure Cloud)) =
          ENNReal.ofReal (∫ μ, avg (coolAt N) μ ∂(R : Measure Cloud)) :=
        (ofReal_integral_eq_lintegral_ofReal (Integrable.of_bound hc.aestronglyMeasurable N (ae_of_all _ hb)) (ae_of_all _ h0)).symm
      simp_rw [he]
      have hcont : Continuous (fun R : ProbabilityMeasure Cloud => ∫ μ, avg (coolAt N) μ ∂(R : Measure Cloud)) :=
        ProbabilityMeasure.continuous_iff_forall_continuous_integral.1 continuous_id
          (BoundedContinuousFunction.ofNormedAddCommGroup (avg (coolAt N)) hc N hb)
      exact isClosed_le (ENNReal.continuous_ofReal.comp hcont) continuous_const
    have : S = ⋂ N : ℕ, {R : ProbabilityMeasure Cloud | (∫⁻ μ, ENNReal.ofReal (avg (coolAt N) μ) ∂(R : Measure Cloud)) ≤ ENNReal.ofReal C} := by
      ext R
      simp only [S,mem_setOf_eq,mem_iInter]
      have hmono : ∀ μ : Cloud, Monotone fun N : ℕ => ENNReal.ofReal (avg (coolAt N) μ) := fun μ N M hNM => by
        refine ENNReal.ofReal_le_ofReal (integral_mono (test_int (coolAt_cont N) (coolAt_bdd N) μ) (test_int (coolAt_cont M) (coolAt_bdd M) μ) fun v => ?_)
        exact min_le_min_left _ (by exact_mod_cast hNM)
      simp_rw [warmth_sup]
      rw [lintegral_iSup (fun N => (avg_continuous (coolAt_cont N) (coolAt_bdd N)).measurable.ennreal_ofReal) (fun N M h μ => hmono μ h)]
      exact iSup_le_iff
    rw [this]
    exact isClosed_iInter hN
  have ht : IsTightMeasureSet {((R : ProbabilityMeasure Cloud) : Measure Cloud) | R ∈ S} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    by_cases htop : ε = ⊤
    · exact ⟨∅,isCompact_empty,fun μ _ => by rw [htop]; exact le_top⟩
    let e := ε.toReal
    have he : 0 < e := ENNReal.toReal_pos hε.ne' htop
    let D := max C 0
    let E := (D+1)/e
    have hE : 0 < E := by positivity
    refine ⟨_,warm_compact E,?_⟩
    rintro _ ⟨R,hR,rfl⟩
    have h₁ := hot_small (R := R) (le_max_right C 0) (hR.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))) hE
    have h₂ : D/E ≤ e := by
      rw [div_le_iff₀ hE]
      have : e*E = D+1 := by simp only [E]; field_simp
      linarith
    rw [← ENNReal.ofReal_toReal htop]
    change (R : Measure Cloud) {μ | ¬ warmth μ ≤ ENNReal.ofReal E} ≤ _
    rw [← ENNReal.ofReal_toReal (measure_ne_top (R : Measure Cloud) {μ | ¬ warmth μ ≤ ENNReal.ofReal E})]
    exact ENNReal.ofReal_le_ofReal (h₁.trans h₂)
  have := isCompact_closure_of_isTightMeasureSet ht
  rwa [hcl.closure_eq] at this

section
variable {γ : ℝ} {K : Dynamics} {g : Density} {n : ℕ → ℕ} {B : ℕ → Kernel} {P : ∀ k, ℝ → Law (n k + 2)}

/-- One subsequence along which the laws of the clouds converge at all times. -/
theorem Motor.converge (M : Motor γ K g B P) {C : ℝ} (hC : 0 ≤ C) (hL : ∀ k, Level g C (P k 0)) :
    ∃ p : ℕ → ℕ, StrictMono p ∧ ∃ Q : ℝ → ProbabilityMeasure Cloud, ContinuousOn Q (Ici 0) ∧
      (∀ t ≥ 0, (∫⁻ μ, warmth μ ∂(Q t : Measure Cloud)) ≤ ENNReal.ofReal C) ∧
      ∀ t ≥ 0, Tendsto (fun k => cloudLaw (P (p k) t)) atTop (𝓝 (Q t)) := by
  let S := {R : ProbabilityMeasure Cloud | (∫⁻ μ, warmth μ ∂(R : Measure Cloud)) ≤ ENNReal.ofReal C}
  have hS : IsCompact S := laws_compact C
  have hin (k) {t : ℝ} (ht : 0 ≤ t) : cloudLaw (P k t) ∈ S := law_warmth (herd_sober (M.herd k) (hL k) ht)
  have hval (k) {t : ℝ} (ht : 0 ≤ t) (m : ℕ) {ψ : (Fin m → ℝ) → ℝ} (hψ : ContDiff ℝ 1 ψ) :
      (∫ μ, cyl ψ (firsts m) μ ∂(cloudLaw (P k t) : Measure Cloud)) = ∫ V, P k t V * cyl ψ (firsts m) (cloud V) :=
    cloudLaw_integral ((M.herd k).sym t ht) (cyl_cont hψ (firsts_test m)).measurable
  -- rational times
  let T := {q : ℚ // 0 ≤ q}
  have hT : IsCompact (univ.pi fun _ : T => S) := isCompact_univ_pi fun _ => hS
  obtain ⟨R,hR,p,hp,hl⟩ := hT.tendsto_subseq (x := fun k (q : T) => cloudLaw (P k ((q : ℚ) : ℝ)))
    fun k q _ => hin k (by exact_mod_cast q.2)
  have hrat (q : T) : Tendsto (fun k => cloudLaw (P (p k) ((q : ℚ) : ℝ))) atTop (𝓝 (R q)) := (tendsto_pi_nhds.mp hl) q
  -- the means converge at all times
  have hmean (t : ℝ) (ht : 0 ≤ t) (m : ℕ) (ψ : (Fin m → ℝ) → ℝ) (hψ : ContDiff ℝ 1 ψ) :
      CauchySeq fun k => ∫ V, P (p k) t V * cyl ψ (firsts m) (cloud V) := by
    obtain ⟨L,hL0,hLm⟩ := M.modulus m ψ (firsts m) hψ (firsts_test m)
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨δ,hδ,hδ'⟩ : ∃ δ > 0, L * Real.sqrt δ < ε/4 := by
      have hc : Tendsto (fun δ : ℝ => L * Real.sqrt δ) (𝓝[>] 0) (𝓝 (L * Real.sqrt 0)) :=
        ((Real.continuous_sqrt.tendsto 0).const_mul L).mono_left nhdsWithin_le_nhds
      rw [Real.sqrt_zero,mul_zero] at hc
      obtain ⟨δ,h₁,h₂⟩ := ((hc.eventually (gt_mem_nhds (show 0 < ε/4 by positivity))).and self_mem_nhdsWithin).exists
      exact ⟨δ,h₂,h₁⟩
    obtain ⟨q,hq₁,hq₂⟩ := exists_rat_btwn (show t < t+δ by linarith)
    have hq0 : (0:ℝ) ≤ q := ht.trans hq₁.le
    have hstep (k) : |(∫ V, P (p k) q V * cyl ψ (firsts m) (cloud V)) - ∫ V, P (p k) t V * cyl ψ (firsts m) (cloud V)| ≤ ε/4 := by
      refine (hLm (p k) t q ht hq₁.le).trans (le_trans ?_ hδ'.le)
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hL0
    have hc := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (hrat ⟨q,by exact_mod_cast hq0⟩))
    obtain ⟨c,hcb⟩ := cyl_bdd hψ (firsts_test m)
    have hc' := hc (BoundedContinuousFunction.ofNormedAddCommGroup (cyl ψ (firsts m)) (cyl_cont hψ (firsts_test m)) c hcb)
    have hc'' : CauchySeq fun k => ∫ V, P (p k) q V * cyl ψ (firsts m) (cloud V) :=
      (hc'.congr fun k => hval (p k) hq0 m hψ).cauchySeq
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff'.mp hc'' (ε/4) (by positivity)
    refine ⟨N,fun k hk => ?_⟩
    have a₁ := hN k hk
    rw [Real.dist_eq] at a₁ ⊢
    have a₂ := abs_le.mp (hstep k)
    have a₃ := abs_le.mp (hstep N)
    have a₄ := abs_lt.mp a₁
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  have hex (t : ℝ) (ht : 0 ≤ t) : ∃ R ∈ S, Tendsto (fun k => cloudLaw (P (p k) t)) atTop (𝓝 R) := by
    obtain ⟨R,hR,j,hj,hlj⟩ := hS.tendsto_subseq (x := fun k => cloudLaw (P (p k) t)) fun k => hin _ ht
    refine ⟨R,hR,law_tendsto hC (fun k => hin _ ht) hR fun m ψ hψ => ?_⟩
    obtain ⟨c,hcb⟩ := cyl_bdd hψ (firsts_test m)
    have h₁ := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlj
      (BoundedContinuousFunction.ofNormedAddCommGroup (cyl ψ (firsts m)) (cyl_cont hψ (firsts_test m)) c hcb)
    have h₂ : CauchySeq fun k => ∫ μ, cyl ψ (firsts m) μ ∂(cloudLaw (P (p k) t) : Measure Cloud) := by
      have := hmean t ht m ψ hψ
      simpa only [hval _ ht m hψ] using this
    exact tendsto_nhds_of_cauchySeq_of_subseq h₂ hj.tendsto_atTop h₁
  choose! Q hQ hQl using hex
  refine ⟨p,hp,Q,?_,fun t ht => hQ t ht,fun t ht => hQl t ht⟩
  -- continuity in time
  intro t ht
  refine tendsto_of_seq_tendsto fun x hx => ?_
  have hx0 : ∀ᶠ j in atTop, 0 ≤ x j := hx.eventually self_mem_nhdsWithin
  have hxt : Tendsto x atTop (𝓝 t) := hx.mono_right nhdsWithin_le_nhds
  have hfix : Tendsto (fun j => Q (max (x j) 0)) atTop (𝓝 (Q t)) := by
    refine law_tendsto hC (fun j => hQ _ (le_max_right _ _)) (hQ t ht) fun m ψ hψ => ?_
    obtain ⟨L,hL0,hLm⟩ := M.modulus m ψ (firsts m) hψ (firsts_test m)
    obtain ⟨c,hcb⟩ := cyl_bdd hψ (firsts_test m)
    have hlim (s : ℝ) (hs : 0 ≤ s) : Tendsto (fun k => ∫ V, P (p k) s V * cyl ψ (firsts m) (cloud V)) atTop
        (𝓝 (∫ μ, cyl ψ (firsts m) μ ∂(Q s : Measure Cloud))) :=
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (hQl s hs)
        (BoundedContinuousFunction.ofNormedAddCommGroup (cyl ψ (firsts m)) (cyl_cont hψ (firsts_test m)) c hcb)).congr
        fun k => hval (p k) hs m hψ
    have hmod (s : ℝ) (hs : 0 ≤ s) : |(∫ μ, cyl ψ (firsts m) μ ∂(Q s : Measure Cloud)) - ∫ μ, cyl ψ (firsts m) μ ∂(Q t : Measure Cloud)| ≤
        L * Real.sqrt |s-t| := by
      refine le_of_tendsto ((hlim s hs).sub (hlim t ht)).abs (Eventually.of_forall fun k => ?_)
      rcases le_total s t with h | h
      · rw [abs_sub_comm,abs_sub_comm s,abs_of_nonneg (by linarith : 0 ≤ t-s)]; exact hLm (p k) s t hs h
      · rw [abs_of_nonneg (by linarith : 0 ≤ s-t)]; exact hLm (p k) t s ht h
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun j => norm_nonneg _) (fun j => hmod _ (le_max_right _ _)) ?_
    have hy : Tendsto (fun j => max (x j) 0) atTop (𝓝 t) := by
      have := hxt.max (tendsto_const_nhds (x := (0:ℝ)))
      rwa [max_eq_left ht] at this
    have h₂ := ((Real.continuous_sqrt.tendsto _).comp ((hy.sub_const t).abs)).const_mul L
    simpa using h₂
  refine hfix.congr' ?_
  filter_upwards [hx0] with j hj
  rw [max_eq_left hj]
  rfl

end

end Kinetic.Kac
end
