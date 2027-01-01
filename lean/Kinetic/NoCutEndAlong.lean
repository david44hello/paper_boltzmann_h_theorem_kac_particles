module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.NoCutEndRandom

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Kinetic.Kac
open scoped ENNReal Topology NNReal
namespace Kinetic.NoCut
variable {u : Vel} {θ γ : ℝ} {f₀ : Density}

/-- Along any choice of the times the systems follow the solution, for a subsequence. -/
theorem chaos_sway {S : SolClass} {D : Dissipation} {B : ℕ → Kernel} (hθ : 0 < θ) (hg : associated f₀ = maxwellian 1 u θ)
    {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) {P P' : ∀ k, ℝ → Law (n k + 2)} (h0 : Starts f₀ (fun k => P k 0))
    (hP' : ∀ k t, 0 ≤ t → P' k t =ᵐ[volume] P k t) {C : ℝ} (hC : 0 ≤ C) (hL : ∀ k, Level (maxwellian 1 u θ) C (P' k 0))
    (hH : ∀ k, Herd (B k) (maxwellian 1 u θ) (P' k))
    (hmod : Sways P')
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
  have hXavg {τ : ℝ} (hτ : 0 ≤ τ) (φ : Density) : Kac.avg φ (X τ) = ∫ v, φ v * f τ v := by
    unfold Kac.avg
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
        Tendsto (fun k => ∫ V, P (p (q k)) (t (q k)) V * Kac.avg φ (cloud V)) atTop (𝓝 x) ∧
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
    · simp [Kac.avg]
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
    refine ⟨q,hq,finish q hq ((hF.cont τ hτ0).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hτ',Eventually.of_forall fun k => (ht (q k)).1⟩)) fun δ hδ => ?_⟩
    obtain ⟨φ,hφ,⟨c,hc⟩,hgain⟩ := dual_near (u := u) hθ (hF.adm τ hτ0) (hF.one τ hτ0) (hF.ent τ hτ0) hδ
    rw [hF.log τ hτ0] at hgain
    -- the modulus for the systems themselves, symmetric in the times
    have hmod' (m : ℕ) (ψ : (Fin m → ℝ) → ℝ) (φ : Fin m → Density) (hψ : ContDiff ℝ 1 ψ) (hφ : ∀ i, IsTest (φ i)) (ε : ℝ) (hε : 0 < ε) :
        ∃ δ > 0, ∀ᶠ k in atTop, ∀ x y, 0 ≤ x → 0 ≤ y → |x-y| ≤ δ →
          |(∫ V, P k x V * cyl ψ φ (cloud V)) - ∫ V, P k y V * cyl ψ φ (cloud V)| ≤ ε := by
      obtain ⟨δ,hδ,h⟩ := hmod.near hψ hφ hε
      have hc (k : ℕ) (s : ℝ) (hs : 0 ≤ s) : (∫ V, P' k s V * cyl ψ φ (cloud V)) = ∫ V, P k s V * cyl ψ φ (cloud V) :=
        integral_congr_ae ((hP' k s hs).mono fun V hV => by simp only [hV])
      refine ⟨δ,hδ,h.mono fun k hk x y hx hy hxy => ?_⟩
      rw [← hc k x hx,← hc k y hy]
      exact hk x y hx hy hxy
    have hpq : Tendsto (fun k => p (q k)) atTop atTop := (hp.comp hq).tendsto_atTop
    have hnear (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ k in atTop, |t (q k) - τ| ≤ δ :=
      (Metric.tendsto_nhds.mp hτ' δ hδ).mono fun k hk => by rw [Real.dist_eq] at hk; exact hk.le
    -- averages of smooth functions along the moving times
    have hcm (m : ℕ) (ψ : (Fin m → ℝ) → ℝ) (φ : Fin m → Density) (hψ : ContDiff ℝ 1 ψ) (hφ : ∀ i, IsTest (φ i)) :
        Tendsto (fun k => ∫ V, P (p (q k)) (t (q k)) V * cyl ψ φ (cloud V)) atTop (𝓝 (cyl ψ φ (X τ))) := by
      obtain ⟨c,hc⟩ := cyl_bdd hψ hφ
      have h₁ := (hcl τ hτT (cyl_cont hψ hφ) hc).comp hq.tendsto_atTop
      have h₂ : Tendsto (fun k => (∫ V, P (p (q k)) (t (q k)) V * cyl ψ φ (cloud V)) - ∫ V, P (p (q k)) τ V * cyl ψ φ (cloud V))
          atTop (𝓝 0) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        obtain ⟨δ,hδ,h⟩ := hmod' m ψ φ hψ hφ (ε/2) (by positivity)
        filter_upwards [hpq.eventually h,hnear δ hδ] with k hk hk'
        rw [Real.dist_eq,sub_zero]
        exact (hk _ _ (ht (q k)).1 hτ0 hk').trans_lt (half_lt_self hε)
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
      have hcy (μ : Cloud) : cyl ψ (fun _ => χ) μ = Kac.avg χ μ := rfl
      obtain ⟨c,hc⟩ := cyl_bdd hψ (φ := fun _ => χ) fun _ => hχ
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨δ,hδ,h⟩ := hmod' 1 ψ (fun _ => χ) hψ (fun _ => hχ) (ε/2) (by positivity)
      filter_upwards [hnear δ hδ] with k hk
      rw [Real.dist_eq]
      refine lt_of_le_of_lt ?_ (half_lt_self hε)
      exact le_of_tendsto (((hcl _ (ht (q k)) (cyl_cont hψ fun _ => hχ) hc).sub (hcl τ hτT (cyl_cont hψ fun _ => hχ) hc)).abs)
        ((hp.tendsto_atTop.eventually h).mono fun j hj => hj _ τ (ht (q k)).1 hτ0 hk)
    have hav := avg_continuous hφ hc
    refine ⟨φ,∫ v, φ v * f τ v,hφ.measurable,⟨c,hc⟩,?_,?_,?_⟩
    · have h₁ := average_limit (p := fun k => P' (p (q k)) (t (q k))) (fun k => (hS' k).sym) hlawm hav
        ⟨c,fun μ => avg_abs hc μ⟩
      have e : (∫ μ, Kac.avg φ μ ∂(R₀ : Measure Cloud)) = ∫ v, φ v * f τ v := by
        rw [← hXavg hτ0]
        exact integral_dirac' _ _ hav.measurable.stronglyMeasurable
      rw [e] at h₁
      refine h₁.congr fun k => ?_
      exact integral_congr_ae ((hP' _ _ (ht (q k)).1).mono fun V hV => by simp only [hV])
    · have h₁ := (hav.tendsto _).comp hXt
      rw [hXavg hτ0] at h₁
      exact h₁.congr fun k => hXavg (ht (q k)).1 φ
    · exact hgain

end Kinetic.NoCut
end
