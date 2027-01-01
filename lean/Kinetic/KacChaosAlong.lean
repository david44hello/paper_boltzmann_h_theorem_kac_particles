module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacTract

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac
open Tail
variable {u : Vel} {θ γ : ℝ} {f₀ : Density}

/-- What the propagation of chaos uses about the solution. -/
structure Tract (g : Density) (f : Path) : Prop where
  adm : ∀ t, 0 ≤ t → Admissible (f t)
  one : ∀ t, 0 ≤ t → mass (f t) = 1
  ent : ∀ t, 0 ≤ t → EntropyFinite (f t)
  log : ∀ t, 0 ≤ t → (∫ v, f t v * Real.log (g v)) = entropy g
  cont : ContinuousOn (fun t => entropy (f t)) (Ici 0)
  settle : Tendsto (fun t => entropy (f t)) atTop (𝓝 (entropy g))

theorem tract_of_global (hl : -4 ≤ γ) (hu : γ < 0) {K : Dynamics} (hK : Active K) (hθ : 0 < θ) (hf₀ : ProbState f₀)
    (hg : associated f₀ = maxwellian 1 u θ) {f : Path} (h0 : fromData f₀ f) (hf : Global γ K f) :
    Tract (maxwellian 1 u θ) f := by
  have hKa := active_admits hK
  have hm0 : mass (f 0) = 1 := (integral_congr_ae h0).trans hf₀.2.1
  have hE (T : ℝ) (hT : 0 < T) := sol_energy (hf T hT)
  have hadm (t : ℝ) (ht : 0 ≤ t) : Admissible (f t) := (hE (t+1) (by linarith)).2.2.1 t ⟨ht,by linarith⟩
  have hsame (t : ℝ) (ht : 0 ≤ t) : SameMoments (f t) (f 0) :=
    Weak.conserves_admitted hl hu (by linarith : 0 < t+1) hKa _ (hf _ (by linarith)) t ⟨ht,by linarith⟩
  have hbal (T : ℝ) (hT : 0 < T) := balance_of_sol hl hu hT hKa (hf T hT)
  obtain ⟨g1,g2,g3⟩ := maxwell_state u hθ
  have hm (t : ℝ) (ht : 0 ≤ t) : mass (f t) = 1 := (hsame t ht).1.trans hm0
  have hgs : SameMoments (maxwellian 1 u θ) (f 0) := by
    have := associated_same (hadm 0 le_rfl) (by rw [hm0]; exact one_pos) (by rw [associated_congr h0,hg]; exact g1)
    rwa [associated_congr h0,hg] at this
  refine ⟨hadm,hm,fun t ht => (hbal (t+1) (by linarith)).1 t ⟨ht,by linarith⟩,fun t ht => ?_,?_,?_⟩
  · unfold entropy
    rw [(log_mean hθ (hadm t ht) (hm t ht)).2,(log_mean hθ g1 g2).2]
    have h₁ : around u (f t) = around u (f 0) := around_same u (hadm t ht) (hadm 0 le_rfl) (hsame t ht)
    have h₂ : around u (maxwellian 1 u θ) = around u (f 0) := around_same u g1 (hadm 0 le_rfl) hgs
    rw [h₁,h₂]
  · intro s hs
    have hs0 : 0 ≤ s := hs
    let T := s+1
    have hT : 0 < T := by simp only [T]; linarith
    let d := prodD γ K ∘ f
    have hfin : (∫⁻ τ in Ioc 0 T, d τ) ≠ ⊤ := ((hbal T hT).2 0 T le_rfl hT.le le_rfl).1.ne
    have hz : Tendsto (fun t => ∫⁻ τ in uIoc s t, d τ ∂volume.restrict (Ioc 0 T)) (𝓝[Ici 0] s) (𝓝 0) := by
      refine tendsto_setLIntegral_zero hfin ?_
      have h₁ : Tendsto (fun t => ENNReal.ofReal |t-s|) (𝓝[Ici 0] s) (𝓝 0) := by
        have h₂ : Continuous fun t : ℝ => ENNReal.ofReal |t-s| :=
          ENNReal.continuous_ofReal.comp (by fun_prop : Continuous fun t : ℝ => |t-s|)
        have h₃ := h₂.tendsto s
        simp only [sub_self,abs_zero,ENNReal.ofReal_zero] at h₃
        exact h₃.mono_left nhdsWithin_le_nhds
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₁ (fun _ => bot_le) fun t => ?_
      refine (Measure.restrict_apply_le _ _).trans (le_of_eq ?_)
      rw [Real.volume_uIoc]
    have hz' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hz
    rw [ContinuousWithinAt,tendsto_iff_dist_tendsto_zero]
    refine hz'.congr' ?_
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds (show s < T by simp only [T]; linarith))] with t ht htT
    have ht0 : 0 ≤ t := ht
    have htT' : t ≤ T := le_of_lt htT
    have hsT : s ≤ T := by simp only [T]; linarith
    simp only [Function.comp_apply,Real.dist_eq]
    have hsub {a c : ℝ} (ha : 0 ≤ a) (hc : c ≤ T) : (∫⁻ τ in Ioc a c, d τ ∂volume.restrict (Ioc 0 T)) = total d a c := by
      rw [Measure.restrict_restrict measurableSet_Ioc,inter_eq_left.mpr (Ioc_subset_Ioc ha hc)]
      rfl
    rcases le_total s t with h | h
    · rw [uIoc_of_le h,hsub hs0 htT']
      have := ((hbal T hT).2 s t hs0 h htT').2
      have h₁ : 0 ≤ (total d s t).toReal := ENNReal.toReal_nonneg
      rw [abs_sub_comm,abs_of_nonneg (by linarith)]
      linarith
    · rw [uIoc_of_ge h,hsub ht0 hsT]
      have := ((hbal T hT).2 t s ht0 h hsT).2
      have h₁ : 0 ≤ (total d t s).toReal := ENNReal.toReal_nonneg
      rw [abs_of_nonneg (by linarith)]
      linarith
  · have := (equilibrium_result γ hl hu K hK f hf (by rw [hm0]; exact one_pos)).2.1
    rwa [associated_congr h0,hg] at this

theorem warmth_density {f : Density} (hf : Admissible f) (hp : IsProbabilityMeasure (densityLaw f)) :
    warmth ⟨densityLaw f,hp⟩ = ENNReal.ofReal (energy f) := by
  change (∫⁻ v, ENNReal.ofReal (‖v‖^2) ∂densityLaw f) = _
  unfold densityLaw
  rw [lintegral_withDensity_eq_lintegral_mul _ hf.1.ennreal_ofReal (by fun_prop)]
  unfold energy
  rw [ofReal_integral_eq_lintegral_ofReal hf.2.2.2 (ae_of_all _ fun v => mul_nonneg (sq_nonneg _) (hf.2.1 v))]
  refine lintegral_congr fun v => ?_
  rw [Pi.mul_apply,mul_comm,← ENNReal.ofReal_mul (sq_nonneg _)]

theorem state_kl (hθ : 0 < θ) {f : Density} (hf : Admissible f) (h1 : mass f = 1) (he : EntropyFinite f) :
    (∫⁻ v, relativePoint (f v) (maxwellian 1 u θ v)) =
      ENNReal.ofReal (entropy f - ∫ v, f v * Real.log (maxwellian 1 u θ v)) := by
  obtain ⟨g1,g2,g3⟩ := maxwell_state u hθ
  exact (kl_real hf.2.1 g3 hf.2.2.1 g1.2.2.1 (h1.trans g2.symm) he (log_mean hθ hf h1).1).1

/-- One function of the dual family almost reaches the relative entropy. -/
theorem dual_near (hθ : 0 < θ) {f : Density} (hf : Admissible f) (h1 : mass f = 1) (he : EntropyFinite f) {δ : ℝ} (hδ : 0 < δ) :
    ∃ φ : Density, Continuous φ ∧ (∃ c, ∀ v, |φ v| ≤ c) ∧ (entropy f - ∫ v, f v * Real.log (maxwellian 1 u θ v)) -
      ((∫ v, φ v * f v) - ∫ v, (Real.exp (φ v) - 1) * maxwellian 1 u θ v) ≤ δ := by
  obtain ⟨g1,g2,g3⟩ := maxwell_state u hθ
  let h := entropy f - ∫ v, f v * Real.log (maxwellian 1 u θ v)
  rcases le_or_gt h δ with hh | hh
  · refine ⟨fun _ => 0,continuous_const,⟨0,fun v => by simp⟩,?_⟩
    simp only [zero_mul,Real.exp_zero,sub_self,integral_zero,sub_zero]
    exact hh
  have hp := densityLaw_prob hf h1
  let μ : Cloud := ⟨densityLaw f,hp⟩
  have hkl := state_kl (u := u) hθ hf h1 he
  have hh0 : 0 ≤ h := by linarith
  -- the dual entropy is finite
  have hle (j : ℕ) : gain (maxwellian 1 u θ) (bumps j) μ ≤ h := by
    obtain ⟨c,hc⟩ := bumps_bdd j
    have := gibbs hf.2.2.1 g1.2.2.1 hf.1 g1.1 hf.2.1 g3 hh0 hkl.le (bumps_cont j).measurable hc
    have e : avg (bumps j) μ = ∫ v, bumps j v * f v := densityLaw_integral hf.1 hf.2.1 _
    unfold gain
    rw [e]
    linarith
  have hr : rough (maxwellian 1 u θ) μ < ⊤ :=
    (iSup_le fun j => ENNReal.ofReal_le_ofReal (hle j)).trans_lt (ENNReal.ofReal_lt_top (r := h))
  have hd : dens μ =ᵐ[volume] f := dens_of hf.1 hf.2.1 rfl
  have h₁ := rough_density g1 g2 g3 hr
  have h₂ : (∫⁻ v, relativePoint (dens μ v) (maxwellian 1 u θ v)) = ENNReal.ofReal h := by
    rw [← hkl]
    exact lintegral_congr_ae (hd.mono fun v hv => by simp only [hv])
  rw [h₂] at h₁
  have h₃ : ENNReal.ofReal (h-δ) < rough (maxwellian 1 u θ) μ :=
    ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)).trans_le h₁
  obtain ⟨j,hj⟩ := lt_iSup_iff.mp h₃
  have h₄ : h - δ < gain (maxwellian 1 u θ) (bumps j) μ := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by linarith)).mp hj
  refine ⟨bumps j,bumps_cont j,bumps_bdd j,?_⟩
  have e : avg (bumps j) μ = ∫ v, bumps j v * f v := densityLaw_integral hf.1 hf.2.1 _
  unfold gain at h₄
  rw [e] at h₄
  change h - _ ≤ δ
  linarith

open Classical in
/-- A continuous function of the clouds as a function of all measures. -/
theorem lawTest_of_cont {χ : Cloud → ℝ} (hχ : Continuous χ) {c : ℝ} (hc : ∀ μ, |χ μ| ≤ c) :
    LawTest (fun m => if h : IsProbabilityMeasure m then χ ⟨m,h⟩ else 0) := by
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc (cloud (n := 0) 0))
  refine ⟨⟨c,fun m => ?_⟩,fun μ ν hμ hν hn => ?_⟩
  · dsimp only
    split_ifs
    · exact hc _
    · simpa using hc0
  · simp only [dif_pos (hμ _),dif_pos hν]
    refine (hχ.tendsto _).comp (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun φ => ?_)
    exact hn φ φ.continuous ⟨‖φ‖,fun v => φ.norm_coe_le_norm v⟩

/-- Along any choice of the times the systems follow the solution, for a subsequence. -/
theorem chaos_along {S : SolClass} {D : Dissipation} {B : ℕ → Kernel} (hθ : 0 < θ) (hg : associated f₀ = maxwellian 1 u θ)
    {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) {P P' : ∀ k, ℝ → Law (n k + 2)} (h0 : Starts f₀ (fun k => P k 0))
    (hP' : ∀ k t, 0 ≤ t → P' k t =ᵐ[volume] P k t) {C : ℝ} (hC : 0 ≤ C) (hL : ∀ k, Level (maxwellian 1 u θ) C (P' k 0))
    (hH : ∀ k, Herd (B k) (maxwellian 1 u θ) (P' k))
    (hmod : ∀ (m : ℕ) (ψ : (Fin m → ℝ) → ℝ) (φ : Fin m → Density), ContDiff ℝ 1 ψ → (∀ i, IsTest (φ i)) →
      ∃ L, 0 ≤ L ∧ ∀ k s t, 0 ≤ s → s ≤ t →
        |(∫ V, P' k t V * cyl ψ φ (cloud V)) - ∫ V, P' k s V * cyl ψ φ (cloud V)| ≤ L * Real.sqrt (t-s))
    (hfin : ∀ k, ∀ t ≥ 0, FiniteN (P k t)) (hsym : ∀ k t, 0 ≤ t → SymmetricProb (P k t))
    {p : ℕ → ℕ} (hp : StrictMono p) (hlim : SequenceLimit S D B P p) {T : ℝ≥0∞} (huniq : UniqueThrough S T)
    {f : Path} (hf : S f) (hF : Tract (maxwellian 1 u θ) f) {t : ℕ → ℝ} (ht : ∀ k, t k ∈ timeSet T) (j : ℕ) :
    ∃ q : ℕ → ℕ, StrictMono q ∧ Tendsto (fun k => |entropyN (P (p (q k)) (t (q k))) - entropy (f (t (q k)))| +
      marginalDist j (P (p (q k)) (t (q k))) (f (t (q k)))) atTop (𝓝 0) := by
  classical
  obtain ⟨Ω,_,μ,ff,hμ,hS,-,hall,hent,-⟩ := hlim
  let g := maxwellian 1 u θ
  -- the random limit is the solution
  have hsame (τ : ℝ) (hτ : τ ∈ timeSet T) : ∀ᵐ ω ∂μ, ff ω τ =ᵐ[volume] f τ := hS.mono fun ω hω => huniq _ hω _ hf τ hτ
  have hent' : TendstoUniformlyOn (fun k t => entropyN (P (p k) t)) (fun t => entropy (f t)) atTop (timeSet T) := by
    refine (hent.mono (fun τ hτ => hτ.1 : timeSet T ⊆ Ici 0)).congr_right fun τ hτ => ?_
    have : (∫ ω, entropy (ff ω τ) ∂μ) = ∫ _ω, entropy (f τ) ∂μ :=
      integral_congr_ae ((hsame τ hτ).mono fun ω hω => entropy_congr hω)
    simpa using this
  have hgap : Tendsto (fun k => entropyN (P (p k) (t k)) - entropy (f (t k))) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hent' ε hε] with k hk
    have := hk (t k) (ht k)
    rw [dist_comm,Real.dist_eq] at this
    rw [Real.dist_eq,sub_zero]
    exact this
  have hprob (τ : ℝ) : IsProbabilityMeasure (densityLaw (f (max τ 0))) :=
    densityLaw_prob (hF.adm _ (le_max_right _ _)) (hF.one _ (le_max_right _ _))
  let X (τ : ℝ) : Cloud := ⟨densityLaw (f (max τ 0)),hprob τ⟩
  have hXm {τ : ℝ} (hτ : 0 ≤ τ) : (X τ : Measure Vel) = densityLaw (f τ) := by
    change densityLaw (f (max τ 0)) = _
    rw [max_eq_left hτ]
  have hXavg {τ : ℝ} (hτ : 0 ≤ τ) (φ : Density) : avg φ (X τ) = ∫ v, φ v * f τ v := by
    unfold avg
    rw [hXm hτ]
    exact densityLaw_integral (hF.adm τ hτ).1 (hF.adm τ hτ).2.1 _
  -- the averages at one time
  have hcl (τ : ℝ) (hτ : τ ∈ timeSet T) {χ : Cloud → ℝ} (hχ : Continuous χ) {c : ℝ} (hc : ∀ μ, |χ μ| ≤ c) :
      Tendsto (fun k => ∫ V, P (p k) τ V * χ (cloud V)) atTop (𝓝 (χ (X τ))) := by
    let Φ : Distribution → ℝ := fun m => if h : IsProbabilityMeasure m then χ ⟨m,h⟩ else 0
    have h₁ := ((hall τ hτ.1).2.2.2 Φ (lawTest_of_cont hχ hc)).2
    have e₁ : stochasticTest μ (fun ω => ff ω τ) Φ = χ (X τ) := by
      have : stochasticTest μ (fun ω => ff ω τ) Φ = ∫ _ω, Φ (densityLaw (f τ)) ∂μ :=
        integral_congr_ae ((hsame τ hτ).mono fun ω hω => congrArg Φ (densityLaw_congr hω))
      rw [this]
      have hpr : IsProbabilityMeasure (densityLaw (f τ)) := densityLaw_prob (hF.adm τ hτ.1) (hF.one τ hτ.1)
      have h₂ : Φ (densityLaw (f τ)) = χ (X τ) := by
        simp only [Φ,dif_pos hpr]
        congr 1
        exact Subtype.ext (hXm hτ.1).symm
      simp [h₂]
    rw [e₁] at h₁
    refine h₁.congr fun k => integral_congr_ae (ae_of_all _ fun V => ?_)
    have hpe := empirical_prob V
    simp only [Φ,dif_pos hpe]
    rfl
  have htilt (k : ℕ) (τ : ℝ) (hτ : 0 ≤ τ) : tilt g (P k τ) = tilt g (P k 0) := by
    have hc (s : ℝ) (hs : 0 ≤ s) : tilt g (P' k s) = tilt g (P k s) := by
      unfold tilt
      congr 1
      exact integral_congr_ae ((hP' k s hs).mono fun V hV => by simp only [hV])
    rw [← hc τ hτ,← hc 0 le_rfl]
    exact herd_tilt hθ (hH k) hτ
  have htl := (h0.tilt_limit hθ hg).comp hp.tendsto_atTop
  have hjn (q : ℕ → ℕ) (hq : StrictMono q) : ∀ᶠ k in atTop, j ≤ n (p (q k)) + 2 :=
    ((hn.comp (hp.comp hq).tendsto_atTop).eventually (eventually_ge_atTop j)).mono fun k hk => by
      simp only [Function.comp_apply] at hk
      omega
  -- the rest is common for both kinds of times
  have finish (q : ℕ → ℕ) (hq : StrictMono q) {H : ℝ} (hH' : Tendsto (fun k => entropy (f (t (q k)))) atTop (𝓝 H))
      (hφ : ∀ δ > 0, ∃ (φ : Density) (x : ℝ), Measurable φ ∧ (∃ c, ∀ v, |φ v| ≤ c) ∧
        Tendsto (fun k => ∫ V, P (p (q k)) (t (q k)) V * avg φ (cloud V)) atTop (𝓝 x) ∧
        Tendsto (fun k => ∫ v, φ v * f (t (q k)) v) atTop (𝓝 x) ∧
        (H - entropy g) - (x - ∫ v, (Real.exp (φ v) - 1) * g v) ≤ δ) :
      Tendsto (fun k => |entropyN (P (p (q k)) (t (q k))) - entropy (f (t (q k)))| +
        marginalDist j (P (p (q k)) (t (q k))) (f (t (q k)))) atTop (𝓝 0) := by
    have h₁ : Tendsto (fun k => entropyN (P (p (q k)) (t (q k))) - tilt g (P (p (q k)) (t (q k)))) atTop
        (𝓝 (H - entropy g)) := by
      have h₂ := ((hgap.comp hq.tendsto_atTop).add hH').sub (htl.comp hq.tendsto_atTop)
      rw [zero_add] at h₂
      refine h₂.congr fun k => ?_
      simp only [Function.comp_apply]
      rw [htilt _ _ (ht (q k)).1]
      ring
    have h₂ : Tendsto (fun k => entropy (f (t (q k))) - ∫ v, f (t (q k)) v * Real.log (g v)) atTop (𝓝 (H - entropy g)) :=
      (hH'.sub_const (entropy g)).congr fun k => by rw [hF.log _ (ht (q k)).1]
    have h₃ := close_along hθ (n := fun k => n (p (q k))) (Q := fun k => P (p (q k)) (t (q k))) (f := fun k => f (t (q k)))
      (fun k => hsym _ _ (ht _).1) (fun k => hfin _ _ (ht _).1) (fun k => hF.adm _ (ht _).1) (fun k => hF.one _ (ht _).1)
      (fun k => hF.ent _ (ht _).1) h₁ h₂ hφ (hjn q hq)
    simpa using (hgap.comp hq.tendsto_atTop).abs.add h₃
  by_cases hinf : Tendsto t atTop atTop
  · -- the times tend to infinity
    refine ⟨id,strictMono_id,finish id strictMono_id (hF.settle.comp hinf) fun δ hδ => ?_⟩
    refine ⟨fun _ => 0,0,measurable_const,⟨0,fun v => by simp⟩,?_,?_,?_⟩
    · simp [avg]
    · simp
    · simp only [sub_self,Real.exp_zero,zero_mul,integral_zero]
      simpa [g] using hδ.le
  · -- a subsequence of the times converges
    rw [tendsto_atTop] at hinf
    push_neg at hinf
    obtain ⟨b,hb⟩ := hinf
    have hfr : ∃ᶠ k in atTop, t k ≤ b := hb.mono fun k hk => le_of_lt (by simpa using hk)
    obtain ⟨q₁,hq₁,hb₁⟩ := extraction_of_frequently_atTop hfr
    obtain ⟨τ,hτb,q₂,hq₂,hτ⟩ := (isCompact_Icc (a := (0:ℝ)) (b := b)).tendsto_subseq (x := fun k => t (q₁ k))
      fun k => ⟨(ht _).1,hb₁ k⟩
    let q := q₁ ∘ q₂
    have hq : StrictMono q := hq₁.comp hq₂
    have hτ' : Tendsto (fun k => t (q k)) atTop (𝓝 τ) := hτ
    have hτ0 : 0 ≤ τ := hτb.1
    have hτT : τ ∈ timeSet T := ⟨hτ0,le_of_tendsto ((ENNReal.continuous_ofReal.tendsto _).comp hτ')
      (Eventually.of_forall fun k => (ht (q k)).2)⟩
    have hsq : Tendsto (fun k => Real.sqrt |t (q k) - τ|) atTop (𝓝 0) := by
      have h₁ : Continuous fun x : ℝ => Real.sqrt |x - τ| := by fun_prop
      have h₂ := (h₁.tendsto τ).comp hτ'
      rw [sub_self,abs_zero,Real.sqrt_zero] at h₂
      exact h₂
    refine ⟨q,hq,finish q hq ((hF.cont τ hτ0).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hτ',Eventually.of_forall fun k => (ht (q k)).1⟩)) fun δ hδ => ?_⟩
    obtain ⟨φ,hφ,⟨c,hc⟩,hgain⟩ := dual_near (u := u) hθ (hF.adm τ hτ0) (hF.one τ hτ0) (hF.ent τ hτ0) hδ
    rw [hF.log τ hτ0] at hgain
    -- the modulus for the systems themselves, symmetric in the times
    have hmod' (m : ℕ) (ψ : (Fin m → ℝ) → ℝ) (φ : Fin m → Density) (hψ : ContDiff ℝ 1 ψ) (hφ : ∀ i, IsTest (φ i)) :
        ∃ L, 0 ≤ L ∧ ∀ k x y, 0 ≤ x → 0 ≤ y →
          |(∫ V, P k x V * cyl ψ φ (cloud V)) - ∫ V, P k y V * cyl ψ φ (cloud V)| ≤ L * Real.sqrt |x-y| := by
      obtain ⟨L,hL0,hLm⟩ := hmod m ψ φ hψ hφ
      have hc (k : ℕ) (s : ℝ) (hs : 0 ≤ s) : (∫ V, P' k s V * cyl ψ φ (cloud V)) = ∫ V, P k s V * cyl ψ φ (cloud V) :=
        integral_congr_ae ((hP' k s hs).mono fun V hV => by simp only [hV])
      refine ⟨L,hL0,fun k x y hx hy => ?_⟩
      rw [← hc k x hx,← hc k y hy]
      rcases le_total y x with h | h
      · rw [abs_of_nonneg (sub_nonneg.mpr h)]
        exact hLm k y x hy h
      · rw [abs_sub_comm,abs_sub_comm x y,abs_of_nonneg (sub_nonneg.mpr h)]
        exact hLm k x y hx h
    -- averages of smooth functions along the moving times
    have hcm (m : ℕ) (ψ : (Fin m → ℝ) → ℝ) (φ : Fin m → Density) (hψ : ContDiff ℝ 1 ψ) (hφ : ∀ i, IsTest (φ i)) :
        Tendsto (fun k => ∫ V, P (p (q k)) (t (q k)) V * cyl ψ φ (cloud V)) atTop (𝓝 (cyl ψ φ (X τ))) := by
      obtain ⟨L,hL0,hLm⟩ := hmod' m ψ φ hψ hφ
      obtain ⟨c,hc⟩ := cyl_bdd hψ hφ
      have h₁ := (hcl τ hτT (cyl_cont hψ hφ) hc).comp hq.tendsto_atTop
      have h₂ : Tendsto (fun k => (∫ V, P (p (q k)) (t (q k)) V * cyl ψ φ (cloud V)) - ∫ V, P (p (q k)) τ V * cyl ψ φ (cloud V))
          atTop (𝓝 0) := by
        refine squeeze_zero_norm (fun k => ?_) (by simpa using hsq.const_mul L)
        exact hLm _ _ _ (ht (q k)).1 hτ0
      have h₃ := h₂.add h₁
      rw [zero_add] at h₃
      exact h₃.congr fun k => by simp only [Function.comp_apply]; ring
    -- the laws of the clouds along the moving times
    let R₀ : ProbabilityMeasure Cloud := ⟨Measure.dirac (X τ),inferInstance⟩
    have hS' (k : ℕ) := herd_sober (hH (p (q k))) (hL (p (q k))) (ht (q k)).1
    let C' := max C (energy (f τ))
    have hXw : warmth (X τ) = ENNReal.ofReal (energy (f τ)) := by
      have : X τ = ⟨densityLaw (f τ),densityLaw_prob (hF.adm τ hτ0) (hF.one τ hτ0)⟩ := Subtype.ext (hXm hτ0)
      rw [this,warmth_density (hF.adm τ hτ0)]
    have hlawm : Tendsto (fun k => cloudLaw (P' (p (q k)) (t (q k)))) atTop (𝓝 R₀) := by
      refine law_tendsto (C := C') (hC.trans (le_max_left _ _)) (fun k => (law_warmth (hS' k)).trans
        (ENNReal.ofReal_le_ofReal (le_max_left _ _))) ?_ fun m ψ hψ => ?_
      · change (∫⁻ μ, warmth μ ∂Measure.dirac (X τ)) ≤ _
        rw [lintegral_dirac' _ warmth_meas,hXw]
        exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
      · have hm := (cyl_cont hψ (firsts_test m)).measurable
        have e : (∫ μ, cyl ψ (firsts m) μ ∂(R₀ : Measure Cloud)) = cyl ψ (firsts m) (X τ) :=
          integral_dirac' _ _ hm.stronglyMeasurable
        rw [e]
        refine (hcm m ψ (firsts m) hψ (firsts_test m)).congr fun k => ?_
        rw [cloudLaw_integral (hS' k).sym hm]
        exact (integral_congr_ae ((hP' _ _ (ht (q k)).1).mono fun V hV => by simp only [hV])).symm
    -- the solution along the moving times
    have hXt : Tendsto (fun k => X (t (q k))) atTop (𝓝 (X τ)) := by
      refine cloud_tendsto fun χ hχ => ?_
      let ψ (y : Fin 1 → ℝ) : ℝ := y 0
      have hψ : ContDiff ℝ 1 ψ := contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0
      have hcy (μ : Cloud) : cyl ψ (fun _ => χ) μ = avg χ μ := rfl
      obtain ⟨L,hL0,hLm⟩ := hmod' 1 ψ (fun _ => χ) hψ fun _ => hχ
      obtain ⟨c,hc⟩ := cyl_bdd hψ (φ := fun _ => χ) fun _ => hχ
      have hlip (x y : ℝ) (hx : x ∈ timeSet T) (hy : y ∈ timeSet T) : |avg χ (X x) - avg χ (X y)| ≤ L * Real.sqrt |x-y| :=
        le_of_tendsto (((hcl x hx (cyl_cont hψ fun _ => hχ) hc).sub (hcl y hy (cyl_cont hψ fun _ => hχ) hc)).abs)
          (Eventually.of_forall fun k => hLm _ x y hx.1 hy.1)
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) (by simpa using hsq.const_mul L)
      rw [Real.dist_eq]
      exact hlip _ _ (ht (q k)) hτT
    have hav := avg_continuous hφ hc
    refine ⟨φ,∫ v, φ v * f τ v,hφ.measurable,⟨c,hc⟩,?_,?_,?_⟩
    · have h₁ := average_limit (p := fun k => P' (p (q k)) (t (q k))) (fun k => (hS' k).sym) hlawm hav
        ⟨c,fun μ => avg_abs hc μ⟩
      have e : (∫ μ, avg φ μ ∂(R₀ : Measure Cloud)) = ∫ v, φ v * f τ v := by
        rw [← hXavg hτ0]
        exact integral_dirac' _ _ hav.measurable.stronglyMeasurable
      rw [e] at h₁
      refine h₁.congr fun k => ?_
      exact integral_congr_ae ((hP' _ _ (ht (q k)).1).mono fun V hV => by simp only [hV])
    · have h₁ := (hav.tendsto _).comp hXt
      rw [hXavg hτ0] at h₁
      exact h₁.congr fun k => hXavg (ht (q k)).1 φ
    · exact hgain

end Kinetic.Kac
end
