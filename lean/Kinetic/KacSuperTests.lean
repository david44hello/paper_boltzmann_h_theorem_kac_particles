module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacSuperCurve
public import Kinetic.UniqueWide

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac
open Weak Unique

/-- A family of tests that approximates each test with common bounds for the first two derivatives. -/
structure Rich (χ : ℕ → Density) : Prop where
  test : ∀ j, IsTest (χ j)
  dense : ∀ φ, IsTest φ → ∃ (q : ℕ → ℕ) (C : ℝ), (∀ k, _root_.Kinetic.Mild (χ (q k)) C) ∧ _root_.Kinetic.Mild φ C ∧
    (∀ k v, |χ (q k) v| ≤ C) ∧ ∀ v, Tendsto (fun k => χ (q k) v) atTop (𝓝 (φ v))

/-- There is a countable family of this kind. -/
theorem exists_rich : ∃ χ, Rich χ := by
  let S (N : ℕ) : Set C(Vel, ℝ) := {f | IsTest f ∧ _root_.Kinetic.Mild f N ∧ ∀ v, |f v| ≤ N}
  have h0 (N) : (S N).Nonempty := ⟨0,⟨contDiff_const,HasCompactSupport.zero⟩,
    ⟨contDiff_const,Nat.cast_nonneg N,fun v => by
      rw [show (((0 : C(Vel, ℝ)) : Vel → ℝ)) = fun _ => 0 from rfl]
      simp,fun v w => by
      rw [show (((0 : C(Vel, ℝ)) : Vel → ℝ)) = fun _ => 0 from rfl]
      simp only [fderiv_fun_const,Pi.zero_apply,sub_self,norm_zero]
      positivity⟩,fun v => by simp⟩
  have hd (N) : ∃ u : ℕ → S N, DenseRange u := by
    have := (h0 N).to_subtype
    exact TopologicalSpace.exists_dense_seq (S N)
  choose u hu using hd
  refine ⟨fun j => (u j.unpair.1 j.unpair.2 : C(Vel, ℝ)),fun j => (u _ _).2.1,fun φ hφ => ?_⟩
  obtain ⟨C,hC⟩ := test_bound hφ
  obtain ⟨B,hB⟩ := _root_.Kinetic.Mild.of_test hφ
  obtain ⟨N,hN⟩ := exists_nat_ge (max B C)
  let f : S N := ⟨⟨φ,hφ.1.continuous⟩,hφ,hB.mono ((le_max_left _ _).trans hN),
    fun v => (hC v).trans ((le_max_right _ _).trans hN)⟩
  obtain ⟨w,hw,hl⟩ := mem_closure_iff_seq_limit.mp (hu N f)
  choose r hr using hw
  have hk (k : ℕ) : ((u (Nat.pair N (r k)).unpair.1 (Nat.pair N (r k)).unpair.2 : C(Vel, ℝ)) : Vel → ℝ) =
      (w k : C(Vel, ℝ)) := by
    rw [Nat.unpair_pair,← hr k]
  refine ⟨fun k => Nat.pair N (r k),N,fun k => ?_,f.2.2.1,fun k v => ?_,fun v => ?_⟩
  · simp only [hk]
    exact (w k).2.2.1
  · simp only [hk]
    exact (w k).2.2.2 v
  · simp only [hk]
    have hc : Tendsto (fun k => ((w k : S N) : C(Vel, ℝ))) atTop (𝓝 (f : C(Vel, ℝ))) :=
      (continuous_subtype_val.tendsto f).comp hl
    exact ((continuous_eval_const (F := C(Vel, ℝ)) v).tendsto _).comp hc

/-- The approximation in the form that the random curves use. -/
theorem Rich.near {χ : ℕ → Density} (h : Rich χ) : ∀ φ, IsTest φ → ∃ q : ℕ → ℕ,
    (∃ C, ∀ k v, |χ (q k) v| ≤ C) ∧ ∀ v, Tendsto (fun k => χ (q k) v) atTop (𝓝 (φ v)) := by
  intro φ hφ
  obtain ⟨q,C,_,_,h₁,h₂⟩ := h.dense φ hφ
  exact ⟨q,⟨C,h₁⟩,h₂⟩

/-- A cloud is absolutely continuous when its density has the whole mass. -/
theorem dens_ac {μ : Cloud} (h : (densityLaw (dens μ)) univ = 1) : (μ : Measure Vel) ≪ volume := by
  let η := densityLaw still
  haveI : IsProbabilityMeasure η := inferInstanceAs (IsProbabilityMeasure (densityLaw still))
  have hs : Measurable (fun v => ENNReal.ofReal (still v)) := still_state.1.1.ennreal_ofReal
  have hv : (volume : Measure Vel) ≪ η := withDensity_absolutelyContinuous' hs.aemeasurable
    (ae_of_all _ fun v => by simpa using still_state.2.2 v)
  let κ := ProbabilityTheory.Kernel.rnDeriv selfKernel (ProbabilityTheory.Kernel.const Cloud η) μ
  have hk : κ =ᵐ[η] (μ : Measure Vel).rnDeriv η :=
    ProbabilityTheory.Kernel.rnDeriv_eq_rnDeriv_measure (κ := selfKernel)
      (η := ProbabilityTheory.Kernel.const Cloud η) (a := μ)
  have hm : Measurable κ := ProbabilityTheory.Kernel.measurable_rnDeriv_right _ _ _
  have hfin : ∀ᵐ v ∂(volume : Measure Vel), κ v < ⊤ := by
    refine hv.ae_le ?_
    filter_upwards [hk,(μ : Measure Vel).rnDeriv_lt_top η] with v h₁ h₂
    rwa [h₁]
  have h₂ : η.withDensity κ = volume.withDensity ((fun v => ENNReal.ofReal (still v)) * κ) :=
    (withDensity_mul _ hs hm).symm
  have h₃ : densityLaw (dens μ) = η.withDensity κ := by
    rw [h₂]
    refine withDensity_congr_ae ?_
    filter_upwards [hfin] with v hv'
    change ENNReal.ofReal (dens μ v) = ENNReal.ofReal (still v) * _
    rw [dens,ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hv'.ne,mul_comm]
  have h₄ : densityLaw (dens μ) ≤ (μ : Measure Vel) := by
    rw [h₃,withDensity_congr_ae hk]
    exact Measure.withDensity_rnDeriv_le _ _
  have hfm : IsFiniteMeasure (densityLaw (dens μ)) := ⟨by rw [h]; exact ENNReal.one_lt_top⟩
  have h₅ := Measure.eq_of_le_of_measure_univ_eq h₄ (h.trans measure_univ.symm)
  rw [← h₅]
  exact withDensity_absolutelyContinuous _ _

/-- The absolutely continuous clouds are a measurable set. -/
theorem smooth_set : MeasurableSet {μ : Cloud | (μ : Measure Vel) ≪ volume} := by
  have hm : Measurable fun μ : Cloud => (densityLaw (dens μ)) univ := by
    have : (fun μ : Cloud => (densityLaw (dens μ)) univ) = fun μ => ∫⁻ v, ENNReal.ofReal (dens μ v) := by
      funext μ
      rw [densityLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    rw [this]
    exact dens_meas.ennreal_ofReal.lintegral_prod_right'
  have he : {μ : Cloud | (μ : Measure Vel) ≪ volume} = {μ | (densityLaw (dens μ)) univ = 1} := by
    ext μ
    constructor
    · intro h
      change (densityLaw (dens μ)) univ = 1
      rw [← dens_spec h]
      exact measure_univ
    · intro h
      exact dens_ac h
  rw [he]
  exact hm (measurableSet_singleton 1)

/-- A quantity that is measurable along each measurable path of densities is measurable
on the clouds with bounded energy. -/
theorem warm_lift {β : Type*} [MeasurableSpace β] [Inhabited β] {F : Density → β}
    (h : ∀ w : Path, Measurable (Function.uncurry w) → Measurable fun t => F (w t)) (E : ℝ) :
    ∃ g : Cloud → β, Measurable g ∧ ∀ μ : Cloud, warmth μ ≤ ENNReal.ofReal E → g μ = F (dens μ) := by
  let W : Set Cloud := {μ | warmth μ ≤ ENNReal.ofReal E}
  have hWc : IsCompact W := warm_compact E
  have hWm : MeasurableSet W := hWc.isClosed.measurableSet
  have := isCompact_iff_compactSpace.mp hWc
  by_cases hne : W.Nonempty
  swap
  · exact ⟨fun _ => default,measurable_const,fun μ hμ => (hne ⟨μ,hμ⟩).elim⟩
  have := hne.to_subtype
  have hpol : PolishSpace W := by
    letI := TopologicalSpace.metrizableSpaceMetric W
    infer_instance
  obtain ⟨e,he⟩ := MeasureTheory.exists_measurableEmbedding_real W
  let w : Path := fun t => dens (he.invFun t : Cloud)
  have hw : Measurable (Function.uncurry w) :=
    dens_meas.comp (((measurable_subtype_coe.comp he.measurable_invFun).comp measurable_fst).prodMk measurable_snd)
  have hFW : Measurable fun μ : W => F (dens μ) := by
    have h₁ : (fun μ : W => F (dens μ)) = (fun t => F (w t)) ∘ e := by
      funext μ
      simp only [Function.comp_apply,w,he.leftInverse_invFun μ]
    rw [h₁]
    exact (h w hw).comp he.measurable
  classical
  refine ⟨fun μ => if hμ : μ ∈ W then F (dens μ) else default,?_,fun μ hμ => dif_pos hμ⟩
  exact Measurable.dite (f := fun μ : W => F (dens μ)) hFW measurable_const hWm

/-- What the random solutions need from one equation. -/
structure Engine (γ : ℝ) (K : Dynamics) : Prop where
  wide : Wide γ K
  repairs : Repairs (prodD γ K) (pairing γ K)
  readQ : ∀ φ, IsTest φ → ∀ E : ℝ, ∃ g : Cloud → ℝ, Measurable g ∧
    ∀ μ : Cloud, warmth μ ≤ ENNReal.ofReal E → g μ = pairing γ K φ (dens μ)
  readD : ∀ E : ℝ, ∃ g : Cloud → ℝ≥0∞, Measurable g ∧
    ∀ μ : Cloud, (μ : Measure Vel) ≪ volume → warmth μ ≤ ENNReal.ofReal E → g μ = prodD γ K (dens μ)

variable {γ : ℝ} {K : Dynamics}

/-- The mass and the energy of the density of a cloud. -/
theorem dens_bound {μ : Cloud} (h : (μ : Measure Vel) ≪ volume) {E : ℝ} (hw : warmth μ ≤ ENNReal.ofReal E) :
    Admissible (dens μ) ∧ mass (dens μ) + energy (dens μ) ≤ 1 + max E 0 := by
  obtain ⟨h₁,h₂,h₃⟩ := dens_state h (hw.trans_lt ENNReal.ofReal_lt_top)
  refine ⟨h₁,?_⟩
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hw
  rw [ENNReal.toReal_ofReal'] at this
  rw [h₂,h₃]
  linarith

/-- The equation for the family gives the equation for every test. -/
theorem all_tests (hK : Engine γ K) {χ : ℕ → Density} (hχ : Rich χ) {X : ℝ → Cloud} (hX : Measurable X) {E : ℝ}
    (hE : ∀ t ≥ 0, warmth (X t) ≤ ENNReal.ofReal E)
    (hac : ∀ᵐ t ∂volume.restrict (Ici 0), (X t : Measure Vel) ≪ volume)
    (hD : ∀ T > 0, (∫⁻ t in Ioc 0 T, prodD γ K (dens (X t))) < ⊤)
    (hw : ∀ l s t, 0 ≤ s → s ≤ t → IntegrableOn (fun τ => pairing γ K (χ l) (dens (X τ))) (Ioc s t) ∧
      avg (χ l) (X t) - avg (χ l) (X s) = ∫ τ in Ioc s t, pairing γ K (χ l) (dens (X τ))) :
    ∀ φ, IsTest φ → ∀ s t, 0 ≤ s → s < t → IntegrableOn (fun τ => pairing γ K φ (dens (X τ))) (Ioc s t) ∧
      avg φ (X t) - avg φ (X s) = ∫ τ in Ioc s t, pairing γ K φ (dens (X τ)) := by
  intro φ hφ s t hs hst
  have ht : 0 < t := hs.trans_lt hst
  obtain ⟨q,C,h₁,h₂,h₃,h₄⟩ := hχ.dense φ hφ
  obtain ⟨A,hA0,hA⟩ := hK.wide.bound C (1 + max E 0)
  obtain ⟨g,hgm,hg⟩ := hK.readD E
  have hsub : Ioc s t ⊆ Ioc 0 t := Ioc_subset_Ioc hs le_rfl
  have hac' : ∀ᵐ τ ∂volume.restrict (Ioc s t), (X τ : Measure Vel) ≪ volume :=
    ae_restrict_of_ae_restrict_of_subset (fun τ hτ => hs.trans hτ.1.le) hac
  have hdg : ∀ᵐ τ ∂volume.restrict (Ioc s t), g (X τ) = prodD γ K (dens (X τ)) := by
    filter_upwards [hac',ae_restrict_mem measurableSet_Ioc] with τ h hτ
    exact hg _ h (hE τ (hs.trans hτ.1.le))
  have hfin : (∫⁻ τ in Ioc s t, g (X τ)) < ⊤ := by
    rw [lintegral_congr_ae hdg]
    exact (lintegral_mono_set hsub).trans_lt (hD t ht)
  have hgX : Measurable fun τ => g (X τ) := hgm.comp hX
  have hroot := (root_int (integrable_toReal_of_lintegral_ne_top hgX.aemeasurable hfin.ne)).const_mul A
  have hgood : ∀ᵐ τ ∂volume.restrict (Ioc s t), Admissible (dens (X τ)) ∧
      mass (dens (X τ)) + energy (dens (X τ)) ≤ 1 + max E 0 ∧ prodD γ K (dens (X τ)) < ⊤ ∧
      g (X τ) = prodD γ K (dens (X τ)) := by
    filter_upwards [hac',hdg,ae_lt_top hgX hfin.ne,ae_restrict_mem measurableSet_Ioc] with τ a₁ a₂ a₃ hτ
    obtain ⟨b₁,b₂⟩ := dens_bound a₁ (hE τ (hs.trans hτ.1.le))
    exact ⟨b₁,b₂,a₂ ▸ a₃,a₂⟩
  have hlim : ∀ᵐ τ ∂volume.restrict (Ioc s t), Tendsto (fun k => pairing γ K (χ (q k)) (dens (X τ))) atTop
      (𝓝 (pairing γ K φ (dens (X τ)))) :=
    hgood.mono fun τ h => hK.wide.conv _ φ C h₁ h₂ h₄ _ h.1 h.2.2.1
  have hdom {ψ : Density} (hψ : _root_.Kinetic.Mild ψ C) : ∀ᵐ τ ∂volume.restrict (Ioc s t),
      ‖pairing γ K ψ (dens (X τ))‖ ≤ A * Real.sqrt (g (X τ)).toReal := by
    filter_upwards [hgood] with τ h
    rw [h.2.2.2]
    exact hA ψ hψ _ h.1 h.2.1 h.2.2.1
  have hi (k) := (hw (q k) s t hs hst.le).1
  have hφm : AEStronglyMeasurable (fun τ => pairing γ K φ (dens (X τ))) (volume.restrict (Ioc s t)) :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun k => (hi k).aestronglyMeasurable) hlim
  refine ⟨hroot.mono' hφm (hdom h₂),?_⟩
  have hR := tendsto_integral_of_dominated_convergence _ (fun k => (hi k).aestronglyMeasurable) hroot
    (fun k => hdom (h₁ k)) hlim
  have hL (r : ℝ) : Tendsto (fun k => avg (χ (q k)) (X r)) atTop (𝓝 (avg φ (X r))) :=
    tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun k => (test_measurable (hχ.test (q k))).aestronglyMeasurable) (integrable_const C)
      (fun k => ae_of_all _ (h₃ k)) (ae_of_all _ h₄)
  refine tendsto_nhds_unique ((hL t).sub (hL s)) (hR.congr fun k => ?_)
  exact ((hw (q k) s t hs hst.le).2).symm

/-- Proposition 11.3 for both equations. The laws are the laws of random solutions. -/
theorem random_solutions (sp : Superposition) (hK : Engine γ K) {f₀ : Density} (h0 : ProbState f₀)
    {P : ℝ → ProbabilityMeasure Cloud} (hP : ContinuousOn P (Ici 0)) {μ₀ : Cloud}
    (hμ₀ : (μ₀ : Measure Vel) = densityLaw f₀) (hP0 : (P 0 : Measure Cloud) = Measure.dirac μ₀) {E : ℝ}
    (hE : ∀ t ≥ 0, ∀ᵐ μ ∂(P t : Measure Cloud), warmth μ ≤ ENNReal.ofReal E)
    (hac : ∀ᵐ t ∂volume.restrict (Ioi 0), ∀ᵐ (μ : Cloud) ∂(P t : Measure Cloud), (μ : Measure Vel) ≪ volume)
    (hD : (∫⁻ t in Ioi (0:ℝ), ∫⁻ μ, prodD γ K (dens μ) ∂(P t : Measure Cloud)) < ⊤)
    {χ : ℕ → Density} (hχ : Rich χ)
    (heq : ∀ (m : ℕ) (ψ : (Fin m → ℝ) → ℝ), ContDiff ℝ 1 ψ → ∀ s t, 0 ≤ s → s ≤ t →
      (∫ μ, ψ (fun i => avg (χ i) μ) ∂(P t : Measure Cloud)) -
        (∫ μ, ψ (fun i => avg (χ i) μ) ∂(P s : Measure Cloud)) =
        ∫ τ in Ioc s t, ∫ μ, fderiv ℝ ψ (fun i => avg (χ i) μ) (fun i => pairing γ K (χ i) (dens μ))
          ∂(P τ : Measure Cloud)) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ρ : Measure Ω) (X : Ω → ℝ → Cloud), IsProbabilityMeasure ρ ∧
      Measurable (Function.uncurry X) ∧ (∀ t ≥ 0, ρ.map (fun ω => X ω t) = P t) ∧
      ∀ᵐ ω ∂ρ, (∀ t ≥ 0, (X ω t : Measure Vel) ≪ volume ∧ warmth (X ω t) ≤ ENNReal.ofReal E) ∧
        fromData f₀ (fun t => dens (X ω t)) ∧ ∀ T > 0, EnergyBound (fun t => dens (X ω t)) T ∧
          EntropyFinite (dens (X ω 0)) ∧ total (prodD γ K ∘ fun t => dens (X ω t)) 0 T < ⊤ ∧
          Evolves (pairing γ K) (fun t => dens (X ω t)) T := by
  choose q hqm hq using fun l => hK.readQ (χ l) (hχ.test l) E
  obtain ⟨g,hgm,hg⟩ := hK.readD E
  have hgood : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ∀ᵐ (μ : Cloud) ∂(P t : Measure Cloud),
      (μ : Measure Vel) ≪ volume ∧ warmth μ ≤ ENNReal.ofReal E ∧ g μ = prodD γ K (dens μ) := by
    filter_upwards [hac,ae_restrict_mem measurableSet_Ioi] with t ht ht0
    filter_upwards [ht,hE t (le_of_lt ht0)] with μ h₁ h₂
    exact ⟨h₁,h₂,hg μ h₁ h₂⟩
  have hgD : (∫⁻ t in Ioi (0:ℝ), ∫⁻ μ, g μ ∂(P t : Measure Cloud)) < ⊤ := by
    refine lt_of_eq_of_lt (lintegral_congr_ae ?_) hD
    filter_upwards [hgood] with t ht
    exact lintegral_congr_ae (ht.mono fun μ h => h.2.2)
  have hint (l : ℕ) : (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (Real.exp (-t)) *
      ∫⁻ μ, ENNReal.ofReal |q l μ| ∂(P t : Measure Cloud)) < ⊤ := by
    obtain ⟨B,hB⟩ := _root_.Kinetic.Mild.of_test (hχ.test l)
    obtain ⟨A,hA0,hA⟩ := hK.wide.bound B (1 + max E 0)
    refine weighted_finite (D := g) (A := ENNReal.ofReal (A+1)) ENNReal.ofReal_ne_top ?_ hgD
    have hA1 : ENNReal.ofReal (A+1) ≠ 0 := by simp; linarith
    filter_upwards [hgood] with t ht
    by_cases hfin : (∫⁻ μ, g μ ∂(P t : Measure Cloud)) = ⊤
    · rw [hfin,ENNReal.mul_top hA1,add_top]
      exact le_top
    · have h₁ : ∀ᵐ μ ∂(P t : Measure Cloud), ENNReal.ofReal |q l μ| ≤
          ENNReal.ofReal (A+1) + ENNReal.ofReal (A+1) * g μ := by
        filter_upwards [ht,ae_lt_top hgm hfin] with μ h hlt
        obtain ⟨b₁,b₂⟩ := dens_bound h.1 h.2.1
        have h₂ := hA (χ l) hB _ b₁ b₂ (h.2.2 ▸ hlt)
        rw [← h.2.2] at h₂
        rw [hq l μ h.2.1]
        have h₃ : A * Real.sqrt (g μ).toReal ≤ (A+1) + (A+1) * (g μ).toReal := by
          have h₄ := root_le (g μ).toReal
          rw [abs_of_nonneg ENNReal.toReal_nonneg] at h₄
          have h₅ : 0 ≤ (g μ).toReal := ENNReal.toReal_nonneg
          nlinarith [mul_le_mul_of_nonneg_left h₄ hA0]
        refine (ENNReal.ofReal_le_ofReal (h₂.trans h₃)).trans (le_of_eq ?_)
        rw [ENNReal.ofReal_add (by linarith) (mul_nonneg (by linarith) ENNReal.toReal_nonneg),
          ENNReal.ofReal_mul (by linarith),ENNReal.ofReal_toReal hlt.ne]
      refine (lintegral_mono_ae h₁).trans (le_of_eq ?_)
      rw [lintegral_add_left measurable_const,lintegral_const_mul _ hgm]
      simp
  obtain ⟨Ω,mΩ,ρ,X,hρ,hXm,hXl,hcur⟩ := random_curves sp hP hP0 hE hχ.test hχ.near hqm hint
    (fun m ψ hψ s t hs hst => by
      rw [heq m ψ hψ s t hs hst]
      refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ => integral_congr_ae ?_
      filter_upwards [hE τ (hs.trans hτ.1.le)] with μ hμ
      congr 1
      funext i
      exact (hq i μ hμ).symm)
  refine ⟨Ω,mΩ,ρ,X,hρ,hXm,hXl,?_⟩
  have hXt (t : ℝ) : Measurable fun ω => X ω t := hXm.comp measurable_prodMk_right
  have hXo (ω : Ω) : Measurable (X ω) := hXm.comp measurable_prodMk_left
  -- densities at almost all times
  have h₁ : ∀ᵐ ω ∂ρ, ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), (X ω t : Measure Vel) ≪ volume := by
    rw [Measure.ae_ae_comm (hXm smooth_set)]
    filter_upwards [hac,ae_restrict_mem measurableSet_Ioi] with t ht ht0
    rw [← hXl t (le_of_lt ht0)] at ht
    exact (ae_map_iff (p := fun μ : Cloud => (μ : Measure Vel) ≪ volume) (hXt t).aemeasurable smooth_set).mp ht
  -- finite production
  have h₂ : ∀ᵐ ω ∂ρ, (∫⁻ t in Ioi (0:ℝ), g (X ω t)) < ⊤ := by
    have hgj : Measurable fun p : Ω × ℝ => g (X p.1 p.2) := hgm.comp hXm
    refine ae_lt_top hgj.lintegral_prod_right' (ne_of_lt ?_)
    rw [lintegral_lintegral_swap hgj.aemeasurable]
    refine lt_of_eq_of_lt (setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_) hgD
    simp only [← hXl t (le_of_lt ht)]
    exact (lintegral_map hgm (hXt t)).symm
  filter_upwards [h₁,h₂,hcur] with ω a₁ a₂ a₃
  obtain ⟨b₀,b₁,b₂⟩ := a₃
  have hacI : ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), (X ω t : Measure Vel) ≪ volume := by
    rwa [← Measure.restrict_congr_set (Ioi_ae_eq_Ici (μ := volume))]
  have hDT (T : ℝ) (_ : T > 0) : (∫⁻ t in Ioc 0 T, prodD γ K (dens (X ω t))) < ⊤ := by
    have hsub : Ioc 0 T ⊆ Ioi (0:ℝ) := fun t ht => ht.1
    refine lt_of_eq_of_lt (lintegral_congr_ae ?_) ((lintegral_mono_set hsub).trans_lt a₂)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub a₁,ae_restrict_mem measurableSet_Ioc] with t h ht
    exact (hg _ h (b₁ t ht.1.le)).symm
  have hall := all_tests hK hχ (hXo ω) b₁ hacI hDT fun l s t hs hst => by
    have hc : EqOn (fun τ => q l (X ω τ)) (fun τ => pairing γ K (χ l) (dens (X ω τ))) (Ioc s t) :=
      fun τ hτ => hq l _ (b₁ τ (hs.trans hτ.1.le))
    obtain ⟨c₁,c₂⟩ := b₂ l s t hs hst
    exact ⟨c₁.congr_fun hc measurableSet_Ioc,c₂.trans (setIntegral_congr_fun measurableSet_Ioc hc)⟩
  obtain ⟨d₁,d₂,d₃⟩ := good_core hK.repairs h0 (hXo ω) (by rw [b₀,hμ₀]) b₁ hacI hDT
    fun φ hφ s t hs hst => (hall φ hφ s t hs hst).2
  exact ⟨fun t ht => ⟨d₁ t ht,b₁ t ht⟩,d₂,d₃⟩

/-- The Boltzmann equation. -/
theorem engine_boltzmann {b : ℝ → ℝ} (hl : -4 ≤ γ) (hu : γ < 0) (hb : Angular b) : Engine γ (.boltzmann b) := by
  let := collision_sigma_finite
  have hin : Measurable fun p : Cloud × Collision => incoming (dens p.1) p.2 := by
    have h₁ : Measurable fun p : Cloud × Collision => dens p.1 (p.2.1.1 + (1/2:ℝ) • p.2.1.2) :=
      dens_meas.comp (measurable_fst.prodMk (by fun_prop))
    have h₂ : Measurable fun p : Cloud × Collision => dens p.1 (p.2.1.1 - (1/2:ℝ) • p.2.1.2) :=
      dens_meas.comp (measurable_fst.prodMk (by fun_prop))
    exact h₁.mul h₂
  have hout : Measurable fun p : Cloud × Collision => outgoing (dens p.1) p.2 := by
    have h₁ : Measurable fun p : Cloud × Collision =>
        dens p.1 (p.2.1.1 + (1/2:ℝ) • (‖p.2.1.2‖ • p.2.2.val)) :=
      dens_meas.comp (measurable_fst.prodMk (by fun_prop))
    have h₂ : Measurable fun p : Cloud × Collision =>
        dens p.1 (p.2.1.1 - (1/2:ℝ) • (‖p.2.1.2‖ • p.2.2.val)) :=
      dens_meas.comp (measurable_fst.prodMk (by fun_prop))
    exact h₁.mul h₂
  have hr : Measurable fun p : Cloud × Collision => rateAt (power γ b) p.2 := (rate_meas hb.1).comp measurable_snd
  refine ⟨wide_admits hl hu hb,repairs_boltzmann hl hu hb,fun φ hφ _ => ⟨_,?_,fun μ _ => rfl⟩,
    fun _ => ⟨_,?_,fun μ _ _ => rfl⟩⟩
  · have hm : Measurable fun p : Cloud × Collision => fluxDensity γ b φ (dens p.1) p.2 :=
      (hr.mul (hin.sub hout)).mul ((Transport.jump_meas hφ).comp measurable_snd)
    exact (hm.stronglyMeasurable.integral_prod_right' (ν := collisionLaw)).measurable.div_const 4
  · exact (Measurable.lintegral_prod_right' (ν := collisionLaw) (measurable_diss hr hin hout)).div_const 4

/-- Proposition 11.3 for the Boltzmann equation. -/
theorem random_boltzmann {b : ℝ → ℝ} (sp : Superposition) (hl : -4 ≤ γ) (hu : γ < 0) (hb : Angular b)
    {f₀ : Density} (h0 : ProbState f₀)
    {P : ℝ → ProbabilityMeasure Cloud} (hP : ContinuousOn P (Ici 0)) {μ₀ : Cloud}
    (hμ₀ : (μ₀ : Measure Vel) = densityLaw f₀) (hP0 : (P 0 : Measure Cloud) = Measure.dirac μ₀) {E : ℝ}
    (hE : ∀ t ≥ 0, ∀ᵐ μ ∂(P t : Measure Cloud), warmth μ ≤ ENNReal.ofReal E)
    (hac : ∀ᵐ t ∂volume.restrict (Ioi 0), ∀ᵐ (μ : Cloud) ∂(P t : Measure Cloud), (μ : Measure Vel) ≪ volume)
    (hD : (∫⁻ t in Ioi (0:ℝ), ∫⁻ μ, productionB (power γ b) (dens μ) ∂(P t : Measure Cloud)) < ⊤)
    {χ : ℕ → Density} (hχ : Rich χ)
    (heq : ∀ (m : ℕ) (ψ : (Fin m → ℝ) → ℝ), ContDiff ℝ 1 ψ → ∀ s t, 0 ≤ s → s ≤ t →
      (∫ μ, ψ (fun i => avg (χ i) μ) ∂(P t : Measure Cloud)) -
        (∫ μ, ψ (fun i => avg (χ i) μ) ∂(P s : Measure Cloud)) =
        ∫ τ in Ioc s t, ∫ μ, fderiv ℝ ψ (fun i => avg (χ i) μ) (fun i => pairingB γ b (χ i) (dens μ))
          ∂(P τ : Measure Cloud)) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ρ : Measure Ω) (X : Ω → ℝ → Cloud), IsProbabilityMeasure ρ ∧
      Measurable (Function.uncurry X) ∧ (∀ t ≥ 0, ρ.map (fun ω => X ω t) = P t) ∧
      ∀ᵐ ω ∂ρ, (∀ t ≥ 0, (X ω t : Measure Vel) ≪ volume ∧ warmth (X ω t) ≤ ENNReal.ofReal E) ∧
        globalB (power γ b) f₀ (fun t => dens (X ω t)) := by
  obtain ⟨Ω,mΩ,ρ,X,h₁,h₂,h₃,h₄⟩ := random_solutions (K := .boltzmann b) sp (engine_boltzmann hl hu hb) h0 hP hμ₀ hP0 hE hac hD hχ heq
  refine ⟨Ω,mΩ,ρ,X,h₁,h₂,h₃,?_⟩
  filter_upwards [h₄] with ω h
  refine ⟨h.1,h.2.1,fun T hT => ?_⟩
  obtain ⟨hbd,he,hfin,hev⟩ := h.2.2 T hT
  obtain ⟨M,hM⟩ := hbd.2.2.2
  exact ⟨hbd,he,hfin,continuity_of_evolves hl hu hb hbd.2.1 (M := M) (κ := fun _ => M)
    (fun t ht => tame_trivial (hbd.2.2.1 t ht) (hM t ht)) hfin hev⟩

end Kinetic.Kac
end
