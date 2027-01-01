module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacTopo

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac

/-- The superposition principle on sequences, Ambrosio and Trevisan, Well posedness of Lagrangian
flows and continuity equations in metric measure spaces, Anal. PDE 7 (2014), Theorem 7.1.
A weakly continuous family of laws that solves the continuity equation, tested with bounded
continuously differentiable functions of finitely many coordinates with bounded derivatives, and for which
each component of the velocity is integrable, is carried by a measure on the continuous curves that solve
the ordinary differential equation. -/
def Superposition : Prop :=
  ∀ T : ℝ, 0 < T → ∀ (ν : ℝ → ProbabilityMeasure (ℕ → ℝ)) (c : ℝ → (ℕ → ℝ) → ℕ → ℝ),
    ContinuousOn ν (Icc 0 T) → Measurable (Function.uncurry c) →
    (∀ l, (∫⁻ t in Ioc 0 T, ∫⁻ x, ENNReal.ofReal |c t x l| ∂(ν t : Measure (ℕ → ℝ))) < ⊤) →
    (∀ (m : ℕ) (ψ : (Fin m → ℝ) → ℝ), ContDiff ℝ 1 ψ →
      (∃ C, ∀ y, |ψ y| ≤ C ∧ ‖fderiv ℝ ψ y‖ ≤ C) → ∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
        (∫ x, ψ (fun i => x i) ∂(ν t : Measure (ℕ → ℝ))) - (∫ x, ψ (fun i => x i) ∂(ν s : Measure (ℕ → ℝ))) =
          ∫ τ in Ioc s t, ∫ x, fderiv ℝ ψ (fun i => x i) (fun i => c τ x i) ∂(ν τ : Measure (ℕ → ℝ))) →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (x : Ω → ℝ → ℕ → ℝ), IsProbabilityMeasure μ ∧
      (∀ ω, ContinuousOn (x ω) (Icc 0 T)) ∧ (∀ t ∈ Icc 0 T, Measurable fun ω => x ω t) ∧
      (∀ t ∈ Ioo 0 T, μ.map (fun ω => x ω t) = ν t) ∧
      ∀ᵐ ω ∂μ, ∀ l, IntegrableOn (fun τ => c τ (x ω τ) l) (Ioc 0 T) ∧
        ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → x ω t l - x ω s l = ∫ τ in Ioc s t, c τ (x ω τ) l

/-- A weakly continuous family of laws is a kernel. -/
theorem laws_measurable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [HasOuterApproxClosed Y] {P : ℝ → ProbabilityMeasure Y} (hP : Continuous P) :
    Measurable (fun t => (P t : Measure Y)) := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure (S := {s : Set Y | IsOpen s})
    BorelSpace.measurable_eq isPiSystem_isOpen ?_
  intro U hU
  refine LowerSemicontinuous.measurable fun t => ?_
  refine lowerSemicontinuousAt_iff_le_liminf.mpr ?_
  exact ProbabilityMeasure.le_liminf_measure_open_of_tendsto (hP.tendsto t) hU

/-- An additive error that is small against an additive function on short intervals is zero. -/
theorem additive_zero {e m : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t)
    (h : ∀ ε > 0, ∃ δ > 0, ∀ x y, s ≤ x → x ≤ y → y ≤ t → y - x < δ → |e y - e x| ≤ ε * (m y - m x)) :
    e t = e s := by
  have key (ε : ℝ) (hε : 0 < ε) : |e t - e s| ≤ ε * (m t - m s) := by
    obtain ⟨δ,hδ,hh⟩ := h ε hε
    obtain ⟨n,hn⟩ := exists_nat_gt ((t-s)/δ)
    have hn0 : 0 < (n:ℝ) := (div_nonneg (by linarith) hδ.le).trans_lt hn
    let p (i : ℕ) : ℝ := s + (t-s) * (i/n)
    have hp0 : p 0 = s := by simp [p]
    have hpn : p n = t := by
      simp only [p]
      rw [div_self hn0.ne']
      ring
    have hstep (i : ℕ) : p (i+1) - p i = (t-s)/n := by
      simp only [p]
      push_cast
      ring
    have hsm : (t-s)/n < δ := by
      rw [div_lt_iff₀ hδ] at hn
      rw [div_lt_iff₀ hn0]
      linarith
    have hmono (i : ℕ) (hi : i < n) : |e (p (i+1)) - e (p i)| ≤ ε * (m (p (i+1)) - m (p i)) := by
      have h₀ : 0 ≤ (t-s)/n := div_nonneg (by linarith) hn0.le
      have hts : 0 ≤ t - s := by linarith
      refine hh _ _ ?_ (by linarith [hstep i]) ?_ (by rw [hstep i]; exact hsm)
      · simp only [p]
        have : 0 ≤ (t-s) * ((i:ℝ)/n) := by positivity
        linarith
      · simp only [p]
        have h₁ : (((i+1:ℕ):ℝ))/n ≤ 1 := by
          rw [div_le_one hn0]
          exact_mod_cast hi
        nlinarith
    calc |e t - e s| = |∑ i ∈ Finset.range n, (e (p (i+1)) - e (p i))| := by
          rw [Finset.sum_range_sub (fun i => e (p i)),hp0,hpn]
      _ ≤ ∑ i ∈ Finset.range n, |e (p (i+1)) - e (p i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range n, ε * (m (p (i+1)) - m (p i)) :=
          Finset.sum_le_sum fun i hi => hmono i (Finset.mem_range.mp hi)
      _ = ε * (m t - m s) := by
          rw [← Finset.mul_sum,Finset.sum_range_sub (fun i => m (p i)),hp0,hpn]
  have hz : |e t - e s| ≤ 0 := by
    refine ge_of_tendsto (show Tendsto (fun ε => ε * (m t - m s)) (𝓝[>] (0:ℝ)) (𝓝 0) from ?_) ?_
    · have : Tendsto (fun ε : ℝ => ε * (m t - m s)) (𝓝 0) (𝓝 (0 * (m t - m s))) :=
        tendsto_id.mul_const _
      rw [zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε using key ε hε
  linarith [abs_nonpos_iff.mp hz]

/-- Uniform continuity in the first variable over a compact set of the second. -/
theorem uniform_first {Y E : Type*} [TopologicalSpace Y] [NormedAddCommGroup E] {F : ℝ × Y → E}
    (hF : Continuous F) {K : Set Y} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ a ∈ Icc (0:ℝ) 1, ∀ a' ∈ Icc (0:ℝ) 1, |a-a'| < δ → ∀ y ∈ K, ‖F (a,y) - F (a',y)‖ ≤ ε := by
  have := isCompact_iff_compactSpace.mp hK
  let f : C(ℝ × K, E) := ⟨fun p => F (p.1,p.2),by fun_prop⟩
  have hc := (isCompact_Icc (a := (0:ℝ)) (b := 1)).uniformContinuousOn_of_continuous
    f.curry.continuous.continuousOn
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff.mp hc ε hε
  refine ⟨δ,hδ,fun a ha a' ha' hd y hy => ?_⟩
  have := (ContinuousMap.dist_apply_le_dist (f := f.curry a) (g := f.curry a') (⟨y,hy⟩ : K)).trans
    (h a ha a' ha' (by rwa [Real.dist_eq])).le
  rwa [dist_eq_norm] at this

section laws
variable {P : ℝ → ProbabilityMeasure Cloud} {Y : Type*} [TopologicalSpace Y] {j : Cloud → Y}

theorem mean_int {f : Cloud → ℝ} (hf : Continuous f) {C : ℝ} (hC : ∀ μ, |f μ| ≤ C)
    (Q : ProbabilityMeasure Cloud) : Integrable f (Q : Measure Cloud) :=
  (integrable_const C).mono' hf.measurable.aestronglyMeasurable (ae_of_all _ hC)

theorem mean_continuous (hP : Continuous P) {f : Cloud → ℝ} (hf : Continuous f) {C : ℝ} (hC : ∀ μ, |f μ| ≤ C) :
    Continuous (fun t => ∫ μ, f μ ∂(P t : Measure Cloud)) := by
  rw [continuous_iff_continuousAt]
  intro t
  exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (hP.tendsto t))
    (BoundedContinuousFunction.ofNormedAddCommGroup f hf C hC)

/-- Joint continuity of the means of a family of functions. -/
theorem joint_mean (hP : Continuous P) (hj : Continuous j) {K : Set Y} (hK : IsCompact K) (hjK : ∀ μ, j μ ∈ K)
    {F : ℝ × Y → ℝ} (hF : Continuous F) :
    ContinuousOn (fun p : ℝ × ℝ => ∫ μ, F (p.1,j μ) ∂(P p.2 : Measure Cloud)) (Icc 0 1 ×ˢ univ) := by
  have hb (a : ℝ) : ∃ C, ∀ μ, |F (a,j μ)| ≤ C := by
    obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn (f := fun y => F (a,y)) (by fun_prop)
    exact ⟨C,fun μ => hC _ (hjK μ)⟩
  have hc (a : ℝ) : Continuous fun μ => F (a,j μ) := by fun_prop
  rintro ⟨a,r⟩ ⟨ha,_⟩
  rw [ContinuousWithinAt,Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := uniform_first hF hK (half_pos hε)
  obtain ⟨C,hC⟩ := hb a
  obtain ⟨η,hη,h'⟩ := Metric.tendsto_nhds_nhds.mp ((mean_continuous hP (hc a) hC).tendsto r) (ε/2) (half_pos hε)
  refine ⟨min δ η,lt_min hδ hη,?_⟩
  rintro ⟨x,y⟩ ⟨hx,_⟩ hd
  rw [Prod.dist_eq,max_lt_iff] at hd
  have h₁ := h' (hd.2.trans_le (min_le_right _ _))
  obtain ⟨C',hC'⟩ := hb x
  have h₂ : |(∫ μ, F (x,j μ) ∂(P y : Measure Cloud)) - ∫ μ, F (a,j μ) ∂(P y : Measure Cloud)| ≤ ε/2 := by
    rw [← integral_sub (mean_int (hc x) hC' _) (mean_int (hc a) hC _),← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := ε/2) (ae_of_all _ fun μ => ?_)).trans (by simp)
    exact h x hx a ha (by rw [← Real.dist_eq]; exact hd.1.trans_le (min_le_left _ _)) _ (hjK μ)
  rw [Real.dist_eq] at h₁ ⊢
  have h₃ := abs_lt.mp h₁
  have h₄ := abs_le.mp h₂
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

end laws

theorem exp_close {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : |Real.exp (-x) - Real.exp (-y)| ≤ |x-y| := by
  have h (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) : |Real.exp (-a) - Real.exp (-b)| ≤ b - a := by
    have h₁ : Real.exp (-b) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (by linarith)
    rw [abs_of_nonneg (by linarith)]
    have h₂ : Real.exp (-b) = Real.exp (-a) * Real.exp (-(b-a)) := by rw [← Real.exp_add]; ring_nf
    have h₃ : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h₄ := Real.add_one_le_exp (-(b-a))
    have h₅ := Real.exp_pos (-a)
    rw [h₂]
    nlinarith
  rcases le_total x y with hxy|hxy
  · rw [abs_sub_comm x y,abs_of_nonneg (by linarith : 0 ≤ y - x)]
    exact h x y hx hxy
  · rw [abs_sub_comm,abs_of_nonneg (by linarith : 0 ≤ x - y)]
    exact h y x hy hxy

theorem exp_unit {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) ∈ Icc (0:ℝ) 1 :=
  ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (by linarith)⟩

section weighted
variable {P : ℝ → ProbabilityMeasure Cloud} {m : ℕ} {j v : Cloud → Fin m → ℝ} {R T : ℝ}

/-- The continuity equation for the coordinates multiplied with a weight that decays in time. -/
theorem weighted_equation (hP : Continuous P) (hj : Continuous j) (hR : ∀ μ, ‖j μ‖ ≤ R)
    (hv : Measurable v) (hint : (∫⁻ t in Ioc 0 T, ∫⁻ μ, ‖v μ‖ₑ ∂(P t : Measure Cloud)) < ⊤)
    (heq : ∀ ψ : (Fin m → ℝ) → ℝ, ContDiff ℝ 1 ψ → ∀ s t, 0 ≤ s → s ≤ t →
      (∫ μ, ψ (j μ) ∂(P t : Measure Cloud)) - (∫ μ, ψ (j μ) ∂(P s : Measure Cloud)) =
        ∫ τ in Ioc s t, ∫ μ, fderiv ℝ ψ (j μ) (v μ) ∂(P τ : Measure Cloud))
    {ψ : (Fin m → ℝ) → ℝ} (hψ : ContDiff ℝ 1 ψ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    IntegrableOn (fun τ => ∫ μ, fderiv ℝ ψ (Real.exp (-τ) • j μ) (Real.exp (-τ) • (v μ - j μ))
      ∂(P τ : Measure Cloud)) (Ioc s t) ∧
    (∫ μ, ψ (Real.exp (-t) • j μ) ∂(P t : Measure Cloud)) -
      (∫ μ, ψ (Real.exp (-s) • j μ) ∂(P s : Measure Cloud)) =
        ∫ τ in Ioc s t, ∫ μ, fderiv ℝ ψ (Real.exp (-τ) • j μ) (Real.exp (-τ) • (v μ - j μ))
          ∂(P τ : Measure Cloud) := by
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR (P 0 : ProbabilityMeasure Cloud).nonempty.some)
  let K : Set (Fin m → ℝ) := Metric.closedBall 0 R
  have hK : IsCompact K := isCompact_closedBall _ _
  have hjK (μ) : j μ ∈ K := by simpa [K] using hR μ
  have hdψ : Continuous (fderiv ℝ ψ) := hψ.continuous_fderiv (by simp)
  let D (p : ℝ × (Fin m → ℝ)) : (Fin m → ℝ) →L[ℝ] ℝ := p.1 • fderiv ℝ ψ (p.1 • p.2)
  have hD : Continuous D := by
    simp only [D]
    fun_prop
  let β (p : ℝ × (Fin m → ℝ)) : ℝ := D p p.2
  have hβ : Continuous β := hD.clm_apply continuous_snd
  obtain ⟨M₀,hM₀⟩ := ((isCompact_Icc (a := (0:ℝ)) (b := 1)).prod hK).exists_bound_of_continuousOn hD.continuousOn
  let M := max M₀ 0
  have hM (a) (ha : a ∈ Icc (0:ℝ) 1) (μ) : ‖D (a,j μ)‖ ≤ M := (hM₀ _ ⟨ha,hjK μ⟩).trans (le_max_left _ _)
  have hM0 : 0 ≤ M := le_max_right _ _
  -- the laws are a kernel
  have hκm := laws_measurable hP
  let κ : ProbabilityTheory.Kernel ℝ Cloud := ⟨fun t => P t,hκm⟩
  have hκp : ProbabilityTheory.IsMarkovKernel κ := ⟨fun t => (P t).2⟩
  have hhm : Measurable fun τ => ∫⁻ μ, ‖v μ‖ₑ ∂(P τ : Measure Cloud) :=
    (hv.enorm.comp measurable_snd).lintegral_kernel_prod_right' (κ := κ)
  let H (τ : ℝ) : ℝ := (∫⁻ μ, ‖v μ‖ₑ ∂(P τ : Measure Cloud)).toReal
  have hHi : IntegrableOn H (Ioc 0 T) := integrable_toReal_of_lintegral_ne_top hhm.aemeasurable hint.ne
  have hH0 (τ) : 0 ≤ H τ := ENNReal.toReal_nonneg
  have hvi : ∀ᵐ τ ∂volume.restrict (Ioc 0 T), Integrable v (P τ : Measure Cloud) ∧
      (∫ μ, ‖v μ‖ ∂(P τ : Measure Cloud)) = H τ := by
    filter_upwards [ae_lt_top hhm hint.ne] with τ hτ
    exact ⟨⟨hv.aestronglyMeasurable,hτ⟩,integral_norm_eq_lintegral_enorm hv.aestronglyMeasurable⟩
  let kA (τ : ℝ) := ∫ μ, D (Real.exp (-τ),j μ) (v μ) ∂(P τ : Measure Cloud)
  have hem : Measurable fun p : ℝ × Cloud => (Real.exp (-p.1),j p.2) :=
    (Real.measurable_exp.comp measurable_fst.neg).prodMk (hj.measurable.comp measurable_snd)
  have hkAm (x : ℝ) : StronglyMeasurable fun τ => ∫ μ, D (Real.exp (-x),j μ) (v μ) ∂(P τ : Measure Cloud) := by
    have h : Measurable fun p : ℝ × Cloud => D (Real.exp (-x),j p.2) (v p.2) := by
      have h₁ : Continuous fun q : (Fin m → ℝ) × (Fin m → ℝ) => D (Real.exp (-x),q.1) q.2 := by fun_prop
      exact h₁.measurable.comp ((hj.measurable.comp measurable_snd).prodMk (hv.comp measurable_snd))
    exact h.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)
  have hkm : StronglyMeasurable kA := by
    have h : Measurable fun p : ℝ × Cloud => D (Real.exp (-p.1),j p.2) (v p.2) := by
      have h₁ : Continuous fun q : (ℝ × (Fin m → ℝ)) × (Fin m → ℝ) => D q.1 q.2 := by fun_prop
      exact h₁.measurable.comp (hem.prodMk (hv.comp measurable_snd))
    exact h.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)
  have hdom (τ x : ℝ) (hx : 0 ≤ x) (hτ : Integrable v (P τ : Measure Cloud)) :
      Integrable (fun μ => D (Real.exp (-x),j μ) (v μ)) (P τ : Measure Cloud) := by
    refine (hτ.norm.const_mul M).mono' ?_ (ae_of_all _ fun μ => ?_)
    · have h₁ : Continuous fun q : (Fin m → ℝ) × (Fin m → ℝ) => D (Real.exp (-x),q.1) q.2 := by fun_prop
      exact (h₁.measurable.comp (hj.measurable.prodMk hv)).aestronglyMeasurable
    · exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hM _ (exp_unit hx) μ) (norm_nonneg _))
  have hbound (x τ : ℝ) (hx : 0 ≤ x) (hτ : (∫ μ, ‖v μ‖ ∂(P τ : Measure Cloud)) = H τ)
      (hi : Integrable v (P τ : Measure Cloud)) :
      ‖∫ μ, D (Real.exp (-x),j μ) (v μ) ∂(P τ : Measure Cloud)‖ ≤ M * H τ := by
    rw [← hτ,← integral_const_mul]
    exact norm_integral_le_of_norm_le (hi.norm.const_mul M) (ae_of_all _ fun μ =>
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hM _ (exp_unit hx) μ) (norm_nonneg _)))
  have hAi (x : ℝ) (hx : 0 ≤ x) : IntegrableOn (fun τ => ∫ μ, D (Real.exp (-x),j μ) (v μ)
      ∂(P τ : Measure Cloud)) (Ioc 0 T) := by
    refine (hHi.const_mul M).mono' (hkAm x).aestronglyMeasurable ?_
    filter_upwards [hvi] with τ hτ using hbound x τ hx hτ.2 hτ.1
  have hki : IntegrableOn kA (Ioc 0 T) := by
    refine (hHi.const_mul M).mono' hkm.aestronglyMeasurable ?_
    filter_upwards [hvi,ae_restrict_mem measurableSet_Ioc] with τ hτ hτ' using hbound τ τ hτ'.1.le hτ.2 hτ.1
  let B (p : ℝ × ℝ) := ∫ μ, β (p.1,j μ) ∂(P p.2 : Measure Cloud)
  have hBc : ContinuousOn B (Icc 0 1 ×ˢ univ) := joint_mean hP hj hK hjK hβ
  let bb (τ : ℝ) := B (Real.exp (-τ),τ)
  have hbc : ContinuousOn bb (Ici 0) := by
    refine hBc.comp (f := fun τ : ℝ => (Real.exp (-τ),τ)) (by fun_prop) fun τ hτ => ⟨exp_unit hτ,mem_univ _⟩
  have hbi (x y : ℝ) (hx : 0 ≤ x) : IntegrableOn bb (Ioc x y) :=
    ((hbc.mono fun τ (hτ : τ ∈ Icc x y) => hx.trans hτ.1).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hβb (a : ℝ) (ha : a ∈ Icc (0:ℝ) 1) (μ) : |β (a,j μ)| ≤ M * R :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hM a ha μ) (hR μ) (norm_nonneg _) hM0)
  have hβi (a : ℝ) (ha : a ∈ Icc (0:ℝ) 1) (τ) : Integrable (fun μ => β (a,j μ)) (P τ : Measure Cloud) :=
    mean_int (by fun_prop) (hβb a ha) _
  -- the integrand of the claim
  have hform : ∀ᵐ τ ∂volume.restrict (Ioc 0 T),
      (∫ μ, fderiv ℝ ψ (Real.exp (-τ) • j μ) (Real.exp (-τ) • (v μ - j μ)) ∂(P τ : Measure Cloud)) =
        kA τ - bb τ := by
    filter_upwards [hvi,ae_restrict_mem measurableSet_Ioc] with τ hτ hτ'
    simp only [kA,bb,B]
    rw [← integral_sub (hdom τ τ hτ'.1.le hτ.1) (hβi _ (exp_unit hτ'.1.le) τ)]
    refine integral_congr_ae (ae_of_all _ fun μ => ?_)
    simp only [D,β,map_smul,map_sub,smul_eq_mul]
    rw [mul_sub]
    rfl
  have hsub : Ioc s t ⊆ Ioc 0 T := Ioc_subset_Ioc hs ht
  have hform' := ae_restrict_of_ae_restrict_of_subset hsub hform
  have hki' := hki.mono_set hsub
  refine ⟨(hki'.sub (hbi s t hs)).congr (hform'.mono fun τ hτ => hτ.symm),?_⟩
  rw [integral_congr_ae hform']
  refine Eq.trans ?_ (integral_sub hki' (hbi s t hs)).symm
  -- the error is additive
  let g (τ : ℝ) := ∫ μ, ψ (Real.exp (-τ) • j μ) ∂(P τ : Measure Cloud)
  let e (τ : ℝ) := g τ - (∫ x in Ioc 0 τ, kA x) + ∫ x in Ioc 0 τ, bb x
  let mm (τ : ℝ) := ∫ x in Ioc 0 τ, (3 + H x)
  have hsplit {f : ℝ → ℝ} {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hf : IntegrableOn f (Ioc 0 y)) :
      (∫ z in Ioc 0 y, f z) - (∫ z in Ioc 0 x, f z) = ∫ z in Ioc x y, f z := by
    rw [← Ioc_union_Ioc_eq_Ioc hx hxy,setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hf.mono_set (Ioc_subset_Ioc le_rfl hxy)) (hf.mono_set (Ioc_subset_Ioc hx le_rfl))]
    ring
  suffices h : e t = e s by
    have h₁ := hsplit hs hst (hki.mono_set (Ioc_subset_Ioc le_rfl ht))
    have h₂ := hsplit hs hst (hbi 0 t le_rfl)
    simp only [e] at h
    change g t - g s = _
    linarith
  refine additive_zero (m := mm) hst fun ε hε => ?_
  have hR1 : 0 < R + 1 := by linarith
  obtain ⟨δ₁,hδ₁,h₁⟩ := uniform_first hD hK (div_pos hε hR1)
  have hBu := ((isCompact_Icc (a := (0:ℝ)) (b := 1)).prod (isCompact_Icc (a := (0:ℝ)) (b := T))).uniformContinuousOn_of_continuous
    (hBc.mono (prod_mono_right (subset_univ _)))
  obtain ⟨δ₂,hδ₂,h₂⟩ := Metric.uniformContinuousOn_iff.mp hBu ε hε
  refine ⟨min δ₁ δ₂,lt_min hδ₁ hδ₂,fun x y hx hxy hy hd => ?_⟩
  have hx0 : 0 ≤ x := hs.trans hx
  have hy0 : 0 ≤ y := hx0.trans hxy
  have hyT : y ≤ T := hy.trans ht
  have hd₁ : y - x < δ₁ := hd.trans_le (min_le_left _ _)
  have hd₂ : y - x < δ₂ := hd.trans_le (min_le_right _ _)
  have hDc (z z' : ℝ) (hz : 0 ≤ z) (hz' : 0 ≤ z') (hzz : |z-z'| ≤ y-x) (μ) :
      ‖D (Real.exp (-z),j μ) - D (Real.exp (-z'),j μ)‖ ≤ ε/(R+1) :=
    h₁ _ (exp_unit hz) _ (exp_unit hz') ((exp_close hz hz').trans_lt (hzz.trans_lt hd₁)) _ (hjK μ)
  have hεR : ε/(R+1) ≤ ε := div_le_self hε.le (by linarith)
  have hεR' : ε/(R+1) * R ≤ ε := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hR1]
    nlinarith
  have hβc (z z' : ℝ) (hz : 0 ≤ z) (hz' : 0 ≤ z') (hzz : |z-z'| ≤ y-x) (μ) :
      |β (Real.exp (-z),j μ) - β (Real.exp (-z'),j μ)| ≤ ε := by
    have : β (Real.exp (-z),j μ) - β (Real.exp (-z'),j μ) =
        (D (Real.exp (-z),j μ) - D (Real.exp (-z'),j μ)) (j μ) := rfl
    rw [this,← Real.norm_eq_abs]
    exact (ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_mul (hDc z z' hz hz' hzz μ) (hR μ)
      (norm_nonneg _) (by positivity)).trans hεR')
  -- the part where the law moves
  have hsub' : Ioc x y ⊆ Ioc 0 T := Ioc_subset_Ioc hx0 hyT
  have e₂ : |((∫ μ, ψ (Real.exp (-x) • j μ) ∂(P y : Measure Cloud)) -
      ∫ μ, ψ (Real.exp (-x) • j μ) ∂(P x : Measure Cloud)) - ∫ τ in Ioc x y, kA τ| ≤
      ∫ τ in Ioc x y, ε * H τ := by
    have hψx : ContDiff ℝ 1 fun z : Fin m → ℝ => ψ (Real.exp (-x) • z) :=
      hψ.comp (contDiff_const_smul _)
    have hfd (z w : Fin m → ℝ) : fderiv ℝ (fun z : Fin m → ℝ => ψ (Real.exp (-x) • z)) z w =
        D (Real.exp (-x),z) w := by
      have h₁ : HasFDerivAt (fun z : Fin m → ℝ => Real.exp (-x) • z)
          (Real.exp (-x) • ContinuousLinearMap.id ℝ (Fin m → ℝ)) z := (hasFDerivAt_id z).const_smul (Real.exp (-x))
      have h₂ := ((hψ.differentiable (by simp) (Real.exp (-x) • z)).hasFDerivAt.comp z h₁).fderiv
      change fderiv ℝ (fun z : Fin m → ℝ => ψ (Real.exp (-x) • z)) z = _ at h₂
      rw [h₂]
      simp [D]
    have h₀ := heq _ hψx x y hx0 hxy
    simp only [hfd] at h₀
    rw [h₀,← integral_sub ((hAi x hx0).mono_set hsub') (hki.mono_set hsub'),← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((hHi.mono_set hsub').const_mul ε) ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub' hvi,ae_restrict_mem measurableSet_Ioc] with τ hτ hτ'
    have hτ0 : 0 ≤ τ := hx0.trans hτ'.1.le
    simp only [kA]
    rw [← integral_sub (hdom τ x hx0 hτ.1) (hdom τ τ hτ0 hτ.1),← hτ.2,← integral_const_mul]
    refine norm_integral_le_of_norm_le (hτ.1.norm.const_mul ε) (ae_of_all _ fun μ => ?_)
    have hdiff : D (Real.exp (-x),j μ) (v μ) - D (Real.exp (-τ),j μ) (v μ) =
        (D (Real.exp (-x),j μ) - D (Real.exp (-τ),j μ)) (v μ) := rfl
    rw [hdiff]
    refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      ((hDc x τ hx0 hτ0 ?_ μ).trans hεR) (norm_nonneg _))
    rw [abs_sub_comm,abs_of_nonneg (by linarith [hτ'.1])]
    linarith [hτ'.2]
  -- the part where the weight moves
  have hmv (μ : Cloud) : |ψ (Real.exp (-y) • j μ) - ψ (Real.exp (-x) • j μ) + (y-x) * β (Real.exp (-x),j μ)| ≤
      ε * (y-x) := by
    have hder (τ : ℝ) : HasDerivAt (fun τ => ψ (Real.exp (-τ) • j μ) + τ * β (Real.exp (-x),j μ))
        (-β (Real.exp (-τ),j μ) + β (Real.exp (-x),j μ)) τ := by
      have h₁ : HasDerivAt (fun τ : ℝ => Real.exp (-τ)) (-Real.exp (-τ)) τ := by
        simpa using (hasDerivAt_neg τ).exp
      have h₂ := (hψ.differentiable (by simp) (Real.exp (-τ) • j μ)).hasFDerivAt.comp_hasDerivAt τ
        (h₁.smul_const (j μ))
      have h₃ := h₂.add ((hasDerivAt_id τ).mul_const (β (Real.exp (-x),j μ)))
      refine h₃.congr_deriv ?_
      simp [β,D]
    have := norm_image_sub_le_of_norm_deriv_le_segment' (a := x) (b := y) (C := ε)
      (f := fun τ => ψ (Real.exp (-τ) • j μ) + τ * β (Real.exp (-x),j μ))
      (fun τ _ => (hder τ).hasDerivWithinAt) (fun τ hτ => by
        rw [Real.norm_eq_abs,neg_add_eq_sub]
        refine hβc x τ hx0 (hx0.trans hτ.1) ?_ μ
        rw [abs_sub_comm,abs_of_nonneg (by linarith [hτ.1])]
        linarith [hτ.2]) y ⟨hxy,le_rfl⟩
    rw [Real.norm_eq_abs] at this
    refine le_of_eq_of_le (congrArg _ ?_) this
    ring
  have hψi (z τ : ℝ) (hz : 0 ≤ z) : Integrable (fun μ => ψ (Real.exp (-z) • j μ)) (P τ : Measure Cloud) := by
    have hc : Continuous fun p : ℝ × (Fin m → ℝ) => ψ (p.1 • p.2) := hψ.continuous.comp (by fun_prop)
    obtain ⟨C,hC⟩ := ((isCompact_Icc (a := (0:ℝ)) (b := 1)).prod hK).exists_bound_of_continuousOn hc.continuousOn
    exact mean_int (hψ.continuous.comp (by fun_prop)) (fun μ => hC (Real.exp (-z),j μ) ⟨exp_unit hz,hjK μ⟩) _
  have e₁ : |(∫ μ, ψ (Real.exp (-y) • j μ) ∂(P y : Measure Cloud)) -
      (∫ μ, ψ (Real.exp (-x) • j μ) ∂(P y : Measure Cloud)) + (y-x) * B (Real.exp (-x),y)| ≤ ε * (y-x) := by
    simp only [B]
    have hd₀ : Integrable (fun μ => ψ (Real.exp (-y) • j μ) - ψ (Real.exp (-x) • j μ)) (P y : Measure Cloud) :=
      (hψi y y hy0).sub (hψi x y hx0)
    rw [← integral_const_mul,← integral_sub (hψi y y hy0) (hψi x y hx0),
      ← integral_add hd₀ ((hβi _ (exp_unit hx0) y).const_mul _),← Real.norm_eq_abs]
    exact (norm_integral_le_of_norm_le_const (ae_of_all _ hmv)).trans (by simp)
  have e₃ : |(y-x) * B (Real.exp (-x),y) - ∫ τ in Ioc x y, bb τ| ≤ (2*ε) * (y-x) := by
    have h₀ : (y-x) * B (Real.exp (-x),y) = ∫ _ in Ioc x y, B (Real.exp (-x),y) := by
      rw [setIntegral_const]
      simp [measureReal_def,Real.volume_Ioc,ENNReal.toReal_ofReal (by linarith : 0 ≤ y - x)]
    rw [h₀,← integral_sub (integrable_const _) (hbi x y hx0),← Real.norm_eq_abs]
    have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc x y) (C := 2*ε)
      (f := fun τ => B (Real.exp (-x),y) - bb τ) (by simp) (fun τ hτ => ?_)
    · refine this.trans (le_of_eq ?_)
      simp [measureReal_def,Real.volume_Ioc,ENNReal.toReal_ofReal (by linarith : 0 ≤ y - x)]
    · have hτ0 : 0 ≤ τ := hx0.trans hτ.1.le
      have hxτ : |x-τ| ≤ y-x := by
        rw [abs_sub_comm,abs_of_nonneg (by linarith [hτ.1])]
        linarith [hτ.2]
      have k₁ : |B (Real.exp (-x),y) - B (Real.exp (-τ),y)| ≤ ε := by
        simp only [B]
        rw [← integral_sub (hβi _ (exp_unit hx0) y) (hβi _ (exp_unit hτ0) y),← Real.norm_eq_abs]
        exact (norm_integral_le_of_norm_le_const (ae_of_all _ (hβc x τ hx0 hτ0 hxτ))).trans (by simp)
      have k₂ := h₂ (Real.exp (-τ),y) ⟨exp_unit hτ0,hy0,hyT⟩ (Real.exp (-τ),τ) ⟨exp_unit hτ0,hτ0,hτ.2.trans hyT⟩ (by
        rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg,Real.dist_eq,abs_of_nonneg (by linarith [hτ.2])]
        linarith [hτ.1])
      rw [Real.dist_eq] at k₂
      rw [Real.norm_eq_abs]
      have k₃ := abs_le.mp k₁
      have k₄ := abs_lt.mp k₂
      exact abs_le.mpr ⟨by simp only [bb]; linarith,by simp only [bb]; linarith⟩
  have hHxy : IntegrableOn (fun z => 3 + H z) (Ioc 0 y) :=
    (integrable_const _).add (hHi.mono_set (Ioc_subset_Ioc le_rfl hyT))
  have hmm : mm y - mm x = 3 * (y-x) + ∫ τ in Ioc x y, H τ := by
    simp only [mm]
    rw [hsplit hx0 hxy hHxy,integral_add (integrable_const _) (hHi.mono_set hsub'),setIntegral_const]
    simp [measureReal_def,Real.volume_Ioc,ENNReal.toReal_ofReal (by linarith : 0 ≤ y - x)]
    ring
  rw [hmm]
  rw [integral_const_mul] at e₂
  have k₁ := hsplit hx0 hxy (hki.mono_set (Ioc_subset_Ioc le_rfl hyT))
  have k₂ := hsplit hx0 hxy (hbi 0 y le_rfl)
  have a₁ := abs_le.mp e₁
  have a₂ := abs_le.mp e₂
  have a₃ := abs_le.mp e₃
  simp only [e,g]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end weighted

end Kinetic.Kac
end
