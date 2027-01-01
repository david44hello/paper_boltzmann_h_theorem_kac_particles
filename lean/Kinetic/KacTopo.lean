module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacBase

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic.Kac
variable {n : ℕ}

theorem test_int {φ : Density} (hφ : Continuous φ) {C : ℝ} (hC : ∀ v, |φ v| ≤ C) (μ : Cloud) :
    Integrable φ (μ : Measure Vel) :=
  Integrable.of_bound hφ.aestronglyMeasurable C (ae_of_all _ hC)

/-- Convergence of the averages of smooth tests is enough. -/
theorem cloud_tendsto {μ : ℕ → Cloud} {ν : Cloud}
    (h : ∀ φ, IsTest φ → Tendsto (fun k => avg φ (μ k)) atTop (𝓝 (avg φ ν))) :
    Tendsto μ atTop (𝓝 ν) := by
  refine tendsto_of_forall_isOpen_le_liminf' fun G hG => ?_
  rw [hG.measure_eq_iSup_isCompact]
  refine iSup₂_le fun K hKG => iSup_le fun hK => ?_
  obtain ⟨V,hV,hKV,hVG,hVc⟩ := exists_open_between_and_isCompact_closure hK hG hKG
  obtain ⟨f,hf,hr,hs,h1⟩ := exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hV hK.isClosed hKV
  have hf01 (v) : 0 ≤ f v ∧ f v ≤ 1 := hr (mem_range_self v)
  have ht : IsTest f := ⟨hf,by rw [HasCompactSupport,tsupport,hs]; exact hVc⟩
  have hb (v) : |f v| ≤ 1 := abs_le.mpr ⟨by linarith [(hf01 v).1],(hf01 v).2⟩
  have hu (ρ : Cloud) : ENNReal.ofReal (avg f ρ) = ∫⁻ v, ENNReal.ofReal (f v) ∂(ρ : Measure Vel) :=
    ofReal_integral_eq_lintegral_ofReal (test_int hf.continuous hb ρ) (ae_of_all _ fun v => (hf01 v).1)
  have hlow : (ν : Measure Vel) K ≤ ENNReal.ofReal (avg f ν) := by
    rw [hu,← lintegral_indicator_one hK.measurableSet]
    refine lintegral_mono fun v => ?_
    by_cases hv : v ∈ K
    · rw [indicator_of_mem hv,(h1 v).mp hv]; simp
    · rw [indicator_of_notMem hv]; exact bot_le
  have hup (ρ : Cloud) : ENNReal.ofReal (avg f ρ) ≤ (ρ : Measure Vel) G := by
    rw [hu,← lintegral_indicator_one hG.measurableSet]
    refine lintegral_mono fun v => ?_
    by_cases hv : v ∈ G
    · rw [indicator_of_mem hv]
      simpa using ENNReal.ofReal_le_ofReal (hf01 v).2
    · have : f v = 0 := by
        by_contra hne
        exact hv (hVG (subset_closure (hs ▸ (Function.mem_support.mpr hne))))
      rw [indicator_of_notMem hv,this]; simp
  have hlim := (ENNReal.continuous_ofReal.tendsto _).comp (h f ht)
  calc (ν : Measure Vel) K ≤ ENNReal.ofReal (avg f ν) := hlow
    _ = liminf (fun k => ENNReal.ofReal (avg f (μ k))) atTop := hlim.liminf_eq.symm
    _ ≤ _ := liminf_le_liminf (Eventually.of_forall fun k => hup (μ k))

theorem avg_continuous {φ : Density} (hφ : Continuous φ) {C : ℝ} (hC : ∀ v, |φ v| ≤ C) :
    Continuous (avg φ) :=
  ProbabilityMeasure.continuous_iff_forall_continuous_integral.1 continuous_id
    (BoundedContinuousFunction.ofNormedAddCommGroup φ hφ C hC)

/-- Countably many tests approximate every test uniformly. -/
theorem uniform_tests : ∃ χ : ℕ → Density, (∀ j, IsTest (χ j)) ∧ ∀ φ, IsTest φ → ∀ ε > 0,
    ∃ j, ∀ v, |χ j v - φ v| ≤ ε := by
  let S (N : ℕ) : Set C(Vel, ℝ) := {f | IsTest f ∧ ∀ v, (N:ℝ) < ‖v‖ → f v = 0}
  have h0 (N) : (S N).Nonempty := ⟨0,⟨contDiff_const,HasCompactSupport.zero⟩,fun v _ => rfl⟩
  have hd (N) : ∃ u : ℕ → S N, DenseRange u := by
    have := (h0 N).to_subtype
    exact TopologicalSpace.exists_dense_seq (S N)
  choose u hu using hd
  refine ⟨fun j => (u j.unpair.1 j.unpair.2 : C(Vel, ℝ)),fun j => (u _ _).2.1,fun φ hφ ε hε => ?_⟩
  obtain ⟨R,hR⟩ := hφ.2.isCompact.isBounded.exists_norm_le
  obtain ⟨N,hN⟩ := exists_nat_ge R
  let f : S N := ⟨⟨φ,hφ.1.continuous⟩,hφ,fun v hv => by
    by_contra hne
    exact absurd (hR v (subset_closure (Function.mem_support.mpr hne))) (not_le.mpr (hN.trans_lt hv))⟩
  obtain ⟨w,hw,hl⟩ := mem_closure_iff_seq_limit.mp (hu N f)
  have hc : Tendsto (fun k => ((w k : S N) : C(Vel, ℝ))) atTop (𝓝 (f : C(Vel, ℝ))) :=
    (continuous_subtype_val.tendsto f).comp hl
  have hU := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hc
    (Metric.closedBall 0 N) (isCompact_closedBall _ _)
  obtain ⟨k,hk⟩ := (Metric.tendstoUniformlyOn_iff.mp hU ε hε).exists
  obtain ⟨r,hr⟩ := hw k
  refine ⟨Nat.pair N r,fun v => ?_⟩
  have e : ((u (Nat.pair N r).unpair.1 (Nat.pair N r).unpair.2 : C(Vel, ℝ)) v) = (w k : C(Vel, ℝ)) v := by
    rw [Nat.unpair_pair,← hr]
  change |((u (Nat.pair N r).unpair.1 (Nat.pair N r).unpair.2 : C(Vel, ℝ)) v) - φ v| ≤ ε
  rw [e]
  by_cases hv : (N:ℝ) < ‖v‖
  · rw [(w k).2.2 v hv,show φ v = 0 from f.2.2 v hv,sub_zero,abs_zero]
    exact hε.le
  · have := hk v (mem_closedBall_zero_iff.mpr (not_lt.mp hv))
    rw [dist_comm,Real.dist_eq] at this
    exact this.le

/-- The identity as a kernel from the clouds to the velocities. -/
def selfKernel : ProbabilityTheory.Kernel Cloud Vel := ⟨fun μ => μ, measurable_subtype_coe⟩

instance : ProbabilityTheory.IsMarkovKernel selfKernel := ⟨fun μ => μ.2⟩

theorem avg_meas {φ : Density} (hφ : Measurable φ) : Measurable (avg φ) :=
  (hφ.stronglyMeasurable.integral_kernel (κ := selfKernel)).measurable

/-- Averages of a fixed countable family of tests. -/
def tests : ℕ → Density := Classical.choose uniform_tests
theorem tests_test (j : ℕ) : IsTest (tests j) := (Classical.choose_spec uniform_tests).1 j
theorem tests_near {φ : Density} (hφ : IsTest φ) {ε : ℝ} (hε : 0 < ε) : ∃ j, ∀ v, |tests j v - φ v| ≤ ε :=
  (Classical.choose_spec uniform_tests).2 φ hφ ε hε

/-- The coordinates of a cloud. -/
def coords (μ : Cloud) : ℕ → ℝ := fun j => avg (tests j) μ

theorem coords_continuous : Continuous coords := by
  refine continuous_pi fun j => ?_
  obtain ⟨C,hC⟩ := Weak.test_bound (tests_test j)
  exact avg_continuous (tests_test j).1.continuous hC

theorem coords_tendsto {μ : ℕ → Cloud} {ν : Cloud} (h : Tendsto (fun k => coords (μ k)) atTop (𝓝 (coords ν))) :
    Tendsto μ atTop (𝓝 ν) := by
  refine cloud_tendsto fun φ hφ => Metric.tendsto_atTop.mpr fun ε hε => ?_
  obtain ⟨j,hj⟩ := tests_near hφ (show 0 < ε/4 by positivity)
  obtain ⟨C,hC⟩ := Weak.test_bound (tests_test j)
  obtain ⟨D,hD⟩ := Weak.test_bound hφ
  have hn (ρ : Cloud) : |avg (tests j) ρ - avg φ ρ| ≤ ε/4 := by
    unfold avg
    rw [← integral_sub (test_int (tests_test j).1.continuous hC ρ) (test_int hφ.1.continuous hD ρ)]
    have := norm_integral_le_of_norm_le_const (μ := (ρ : Measure Vel)) (f := fun v => tests j v - φ v)
      (ae_of_all _ fun v => hj v)
    refine this.trans (le_of_eq ?_)
    simp
  obtain ⟨K,hK⟩ := Metric.tendsto_atTop.mp ((tendsto_pi_nhds.mp h) j) (ε/4) (by positivity)
  refine ⟨K,fun k hk => ?_⟩
  have h₁ := hK k hk
  rw [Real.dist_eq] at h₁ ⊢
  have h₂ := abs_le.mp (hn (μ k))
  have h₃ := abs_le.mp (hn ν)
  have h₄ := abs_lt.mp h₁
  change -(ε/4) < avg (tests j) (μ k) - avg (tests j) ν ∧ avg (tests j) (μ k) - avg (tests j) ν < ε/4 at h₄
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

theorem coords_inducing : Topology.IsInducing coords := by
  rw [Topology.isInducing_iff_nhds]
  refine fun μ => le_antisymm (coords_continuous.tendsto μ).le_comap ?_
  have : Tendsto (fun ν : Cloud => ν) (comap coords (𝓝 (coords μ))) (𝓝 μ) :=
    tendsto_of_seq_tendsto fun u hu => coords_tendsto (tendsto_comap.comp hu)
  exact this

theorem coords_embedding : Topology.IsEmbedding coords :=
  ⟨coords_inducing,coords_inducing.injective⟩

instance : SecondCountableTopology Cloud := coords_inducing.secondCountableTopology

theorem coords_meas : Measurable coords :=
  measurable_pi_iff.mpr fun j => avg_meas (tests_test j).1.continuous.measurable

instance : BorelSpace Cloud := by
  constructor
  refine le_antisymm ?_ ?_
  · letI m : MeasurableSpace Cloud := borel Cloud
    haveI : BorelSpace Cloud := ⟨rfl⟩
    have hm : @Measurable _ _ (borel Cloud) _ (fun μ : Cloud => (μ : Measure Vel)) := by
      refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
        (BorelSpace.measurable_eq (α := Vel)) isPiSystem_isOpen fun G hG => ?_
      exact (lowerSemicontinuous_iff_le_liminf.mpr fun μ =>
        ProbabilityMeasure.le_liminf_measure_open_of_tendsto (continuous_id.tendsto μ) hG).measurable
    exact measurable_iff_comap_le.mp hm
  · rw [coords_inducing.eq_induced,borel_comap]
    have := coords_meas
    rw [← BorelSpace.measurable_eq (α := ℕ → ℝ)]
    exact measurable_iff_comap_le.mp this

/-- The energy, cut at a level. -/
def coolAt (N : ℕ) (v : Vel) : ℝ := min (‖v‖^2) N

theorem coolAt_cont (N : ℕ) : Continuous (coolAt N) := (continuous_norm.pow 2).min continuous_const
theorem coolAt_nn (N : ℕ) (v : Vel) : 0 ≤ coolAt N v := le_min (by positivity) (Nat.cast_nonneg N)
theorem coolAt_bdd (N : ℕ) (v : Vel) : |coolAt N v| ≤ N := by
  rw [abs_of_nonneg (coolAt_nn N v)]
  exact min_le_right _ _

theorem warmth_sup (μ : Cloud) : warmth μ = ⨆ N : ℕ, ENNReal.ofReal (avg (coolAt N) μ) := by
  have h (N) : ENNReal.ofReal (avg (coolAt N) μ) = ∫⁻ v, ENNReal.ofReal (coolAt N v) ∂(μ : Measure Vel) :=
    ofReal_integral_eq_lintegral_ofReal (test_int (coolAt_cont N) (coolAt_bdd N) μ) (ae_of_all _ (coolAt_nn N))
  simp_rw [h]
  rw [← lintegral_iSup (fun N => (coolAt_cont N).measurable.ennreal_ofReal)
    (fun N M hNM v => ENNReal.ofReal_le_ofReal (min_le_min_left _ (by exact_mod_cast hNM)))]
  refine lintegral_congr fun v => le_antisymm ?_ (iSup_le fun N => ENNReal.ofReal_le_ofReal (min_le_left _ _))
  obtain ⟨N,hN⟩ := exists_nat_ge (‖v‖^2)
  exact le_iSup_of_le N (by rw [coolAt,min_eq_left hN])

theorem warmth_lsc : LowerSemicontinuous warmth := by
  rw [show warmth = fun μ => ⨆ N : ℕ, ENNReal.ofReal (avg (coolAt N) μ) from funext warmth_sup]
  exact lowerSemicontinuous_iSup fun N =>
    (ENNReal.continuous_ofReal.comp (avg_continuous (coolAt_cont N) (coolAt_bdd N))).lowerSemicontinuous

theorem warm_closed (E : ℝ≥0∞) : IsClosed {μ : Cloud | warmth μ ≤ E} := warmth_lsc.isClosed_preimage E

theorem warm_tail {E : ℝ≥0∞} {μ : Cloud} (h : warmth μ ≤ E) {r : ℝ} (hr : 0 < r) :
    (μ : Measure Vel) {v | r < ‖v‖} ≤ E / ENNReal.ofReal (r^2) := by
  have hm : Measurable (fun v : Vel => ENNReal.ofReal (‖v‖^2)) := by fun_prop
  refine le_trans (measure_mono fun v (hv : r < ‖v‖) => ?_)
    ((meas_ge_le_lintegral_div hm.aemeasurable (ε := ENNReal.ofReal (r^2))
      (by simp [hr.ne']) ENNReal.ofReal_ne_top).trans (ENNReal.div_le_div_right h _))
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hr.le hv.le 2)

theorem warm_compact (E : ℝ) : IsCompact {μ : Cloud | warmth μ ≤ ENNReal.ofReal E} := by
  have h : IsTightMeasureSet {((μ : Cloud) : Measure Vel) | μ ∈ {μ : Cloud | warmth μ ≤ ENNReal.ofReal E}} := by
    refine isTightMeasureSet_of_tendsto_measure_norm_gt ?_
    have hl : Tendsto (fun r : ℝ => ENNReal.ofReal E / ENNReal.ofReal (r^2)) atTop (𝓝 0) := by
      have := ENNReal.Tendsto.const_div (a := ENNReal.ofReal E) (ENNReal.tendsto_ofReal_atTop.comp
        (tendsto_pow_atTop (two_ne_zero (α := ℕ)) : Tendsto (fun r : ℝ => r^2) atTop atTop)) (Or.inr ENNReal.ofReal_ne_top)
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    refine iSup₂_le fun ρ hρ => ?_
    obtain ⟨μ,hμ,rfl⟩ := hρ
    exact warm_tail hμ hr
  have := isCompact_closure_of_isTightMeasureSet h
  rwa [(warm_closed _).closure_eq] at this

theorem cloud_meas : Measurable (cloud : State (n+2) → Cloud) := by
  refine Measurable.subtype_mk (Measure.measurable_of_measurable_coe _ fun s hs => ?_)
  unfold empirical
  simp only [Measure.smul_apply,Measure.coe_finsetSum,Finset.sum_apply,smul_eq_mul]
  refine Measurable.const_mul (Finset.measurable_sum _ fun i _ => ?_) _
  exact (Measure.measurable_coe hs).comp (Measure.measurable_dirac.comp (measurable_pi_apply i))

theorem avg_cloud (φ : Density) (V : State (n+2)) :
    avg φ (cloud V) = (∑ i, φ (V i)) / ((n+2 : ℕ) : ℝ) := by
  change ∫ v, φ v ∂empirical V = _
  unfold empirical
  rw [integral_smul_measure,integral_finsetSum_measure (fun i _ => integrable_dirac (by simp))]
  simp only [integral_dirac,smul_eq_mul,ENNReal.toReal_inv,ENNReal.toReal_natCast]
  rw [inv_mul_eq_div]

theorem warmth_cloud (V : State (n+2)) :
    warmth (cloud V) = ENNReal.ofReal ((∑ i, ‖V i‖^2) / ((n+2 : ℕ) : ℝ)) := by
  change ∫⁻ v, ENNReal.ofReal (‖v‖^2) ∂empirical V = _
  unfold empirical
  rw [lintegral_smul_measure,lintegral_finsetSum_measure]
  simp only [lintegral_dirac,smul_eq_mul]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity),ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.ofReal_natCast,ENNReal.div_eq_inv_mul]

theorem lawOf_prob {N : ℕ} {P : Law N} (h : SymmetricProb P) : IsProbabilityMeasure (lawOf P) := by
  constructor
  rw [lawOf,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal h.2.2.1 (ae_of_all _ h.2.1),h.2.2.2.1,ENNReal.ofReal_one]

open Classical in
/-- The law of the empirical measure of the particles. -/
def cloudLaw (P : Law (n+2)) : ProbabilityMeasure Cloud :=
  if h : IsProbabilityMeasure ((lawOf P).map cloud) then ⟨_, h⟩ else ⟨Measure.dirac (cloud (n := 0) 0), inferInstance⟩

theorem cloudLaw_eq {P : Law (n+2)} (h : SymmetricProb P) :
    (cloudLaw P : Measure Cloud) = (lawOf P).map cloud := by
  have := lawOf_prob h
  have hm : IsProbabilityMeasure ((lawOf P).map (cloud : State (n+2) → Cloud)) := inferInstance
  have : cloudLaw P = ⟨_,hm⟩ := dif_pos hm
  rw [this]
  rfl

theorem lawOf_integral {N : ℕ} {P : Law N} (hm : Measurable P) (h0 : ∀ V, 0 ≤ P V) (F : State N → ℝ) :
    (∫ V, F V ∂lawOf P) = ∫ V, P V * F V := by
  rw [lawOf,integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (ae_of_all _ fun V => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun V => ?_)
  simp only [ENNReal.toReal_ofReal (h0 V),smul_eq_mul]

theorem cloudLaw_integral {P : Law (n+2)} (h : SymmetricProb P) {Ψ : Cloud → ℝ} (hΨ : Measurable Ψ) :
    (∫ μ, Ψ μ ∂(cloudLaw P : Measure Cloud)) = ∫ V, P V * Ψ (cloud V) := by
  rw [cloudLaw_eq h,integral_map cloud_meas.aemeasurable hΨ.aestronglyMeasurable]
  exact lawOf_integral h.1 h.2.1 _

theorem cloudLaw_lintegral {P : Law (n+2)} (h : SymmetricProb P) {Ψ : Cloud → ℝ≥0∞} (hΨ : Measurable Ψ) :
    (∫⁻ μ, Ψ μ ∂(cloudLaw P : Measure Cloud)) = ∫⁻ V, Ψ (cloud V) ∂lawOf P := by
  rw [cloudLaw_eq h,lintegral_map hΨ cloud_meas]

end Kinetic.Kac
end
