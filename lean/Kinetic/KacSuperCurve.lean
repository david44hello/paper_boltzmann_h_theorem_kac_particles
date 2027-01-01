module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacSuper
public import Kinetic.KacTimes

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac
open Weak

/-- The time interval from zero to infinity on the unit interval. -/
def clock (r : ℝ) : ℝ := 1 - Real.exp (-r)

theorem clock_zero : clock 0 = 0 := by simp [clock]
theorem clock_strict : StrictMono clock := fun a b h => by
  have : Real.exp (-b) < Real.exp (-a) := Real.exp_lt_exp.mpr (by linarith)
  simp only [clock]
  linarith
theorem clock_nn {r : ℝ} (h : 0 ≤ r) : 0 ≤ clock r := clock_zero ▸ clock_strict.monotone h
theorem clock_lt (r : ℝ) : clock r < 1 := by
  have := Real.exp_pos (-r)
  simp only [clock]
  linarith
theorem clock_one (r : ℝ) : 1 - clock r = Real.exp (-r) := by simp only [clock]; ring
theorem clock_log {s : ℝ} (h : s < 1) : clock (-Real.log (1-s)) = s := by
  rw [clock,neg_neg,Real.exp_log (by linarith)]
  ring
theorem log_clock (r : ℝ) : -Real.log (1 - clock r) = r := by rw [clock_one,Real.log_exp,neg_neg]
theorem clock_deriv (r : ℝ) : HasDerivAt clock (Real.exp (-r)) r := by
  exact (((hasDerivAt_neg r).exp).const_sub 1).congr_deriv (by ring)
theorem clock_cont : Continuous clock := by unfold clock; fun_prop
theorem log_nn {s : ℝ} (h : 0 ≤ s) (h' : s ≤ 1) : 0 ≤ -Real.log (1-s) := by
  have := Real.log_nonpos (by linarith : 0 ≤ 1-s) (by linarith)
  linarith

theorem clock_Ioc (a b : ℝ) : clock '' Ioc a b = Ioc (clock a) (clock b) := by
  ext s
  constructor
  · rintro ⟨r,hr,rfl⟩
    exact ⟨clock_strict hr.1,clock_strict.monotone hr.2⟩
  · intro hs
    have h₁ : s < 1 := hs.2.trans_lt (clock_lt b)
    refine ⟨-Real.log (1-s),⟨?_,?_⟩,clock_log h₁⟩
    · rw [← clock_strict.lt_iff_lt,clock_log h₁]
      exact hs.1
    · rw [← clock_strict.le_iff_le,clock_log h₁]
      exact hs.2

theorem clock_Ioi : clock '' Ioi 0 = Ioo 0 1 := by
  ext s
  constructor
  · rintro ⟨r,hr,rfl⟩
    exact ⟨by rw [← clock_zero]; exact clock_strict hr,clock_lt r⟩
  · intro hs
    refine ⟨-Real.log (1-s),?_,clock_log hs.2⟩
    rw [mem_Ioi,← clock_strict.lt_iff_lt,clock_log hs.2,clock_zero]
    exact hs.1

/-- The product rule for the growing weight. -/
theorem grown {a y : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t) (ha : IntegrableOn a (Ioc s t))
    (hy : ∀ r ∈ Icc s t, y r - y s = ∫ ρ in Ioc s r, a ρ) :
    Real.exp t * y t - Real.exp s * y s = ∫ ρ in Ioc s t, Real.exp ρ * (y ρ + a ρ) := by
  let w (x : ℝ) := y s + ∫ ρ in s..x, a ρ
  have hI : IntervalIntegrable a volume s t := (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).2 ha
  have he (x) (hx : x ∈ Icc s t) : w x = y x := by
    simp only [w]
    rw [intervalIntegral.integral_of_le hx.1,← hy x hx,add_sub_cancel]
  have hs : s ∈ uIcc s t := left_mem_uIcc
  have hw : AbsolutelyContinuousOnInterval w s t := by
    have hc : ContDiffOn ℝ 1 (fun _ : ℝ => y s) (uIcc s t) := contDiffOn_const
    exact hc.absolutelyContinuousOnInterval.add (hI.absolutelyContinuousOnInterval_intervalIntegral hs)
  have hE : AbsolutelyContinuousOnInterval Real.exp s t :=
    (Real.contDiff_exp.contDiffOn (n := 1)).absolutelyContinuousOnInterval
  have hh := hE.integral_deriv_mul_eq_sub hw
  rw [he t ⟨hst,le_rfl⟩,he s ⟨le_rfl,hst⟩,intervalIntegral.integral_of_le hst] at hh
  rw [← hh]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae hI.ae_hasDerivAt_integral] with r hr hdiff
  have hx : r ∈ uIcc s t := (uIcc_of_le hst).symm ▸ Ioc_subset_Icc_self hr
  have h₁ : deriv w r = a r := ((hdiff hx s hs).const_add (y s)).deriv
  rw [h₁,Real.deriv_exp,he r (Ioc_subset_Icc_self hr)]
  ring

/-- The averages of a sequence of tests. -/
def marks (χ : ℕ → Density) (μ : Cloud) : ℕ → ℝ := fun l => avg (χ l) μ

theorem mark_bound {φ : Density} {C : ℝ} (h : ∀ v, |φ v| ≤ C) (μ : Cloud) : |avg φ μ| ≤ C := by
  have := norm_integral_le_of_norm_le_const (μ := (μ : Measure Vel)) (f := φ) (C := C) (ae_of_all _ h)
  simpa [avg] using this

section inverse
variable {χ : ℕ → Density}

theorem marks_cont (hχ : ∀ j, IsTest (χ j)) : Continuous (marks χ) := by
  refine continuous_pi fun l => ?_
  obtain ⟨C,hC⟩ := test_bound (hχ l)
  exact avg_continuous (hχ l).1.continuous hC

theorem marks_inj (hχ : ∀ j, IsTest (χ j)) (hd : ∀ φ, IsTest φ → ∃ q : ℕ → ℕ, (∃ C, ∀ k v, |χ (q k) v| ≤ C) ∧
      ∀ v, Tendsto (fun k => χ (q k) v) atTop (𝓝 (φ v))) : Function.Injective (marks χ) := by
  intro μ ν h
  refine cloud_ext fun φ hφ => ?_
  obtain ⟨q,⟨C,hC⟩,hl⟩ := hd φ hφ
  have key (ρ : Cloud) : Tendsto (fun k => avg (χ (q k)) ρ) atTop (𝓝 (avg φ ρ)) :=
    tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun k => (test_measurable (hχ (q k))).aestronglyMeasurable) (integrable_const C)
      (fun k => ae_of_all _ (hC k)) (ae_of_all _ hl)
  refine tendsto_nhds_unique (key μ) ((key ν).congr fun k => ?_)
  exact (congrFun h (q k)).symm

/-- The coordinates have a measurable inverse on a compact set. -/
theorem exists_inverse (hχ : ∀ j, IsTest (χ j)) (hi : Function.Injective (marks χ)) {W : Set Cloud}
    (hW : IsCompact W) (hne : W.Nonempty) :
    ∃ I : (ℕ → ℝ) → Cloud, Measurable I ∧ ∀ μ ∈ W, I (marks χ μ) = μ := by
  have := isCompact_iff_compactSpace.mp hW
  have := hne.to_subtype
  have hc : Continuous fun μ : W => marks χ μ := (marks_cont hχ).comp continuous_subtype_val
  have he := (hc.isClosedEmbedding (hi.comp Subtype.val_injective)).measurableEmbedding
  exact ⟨fun x => (he.invFun x : Cloud),measurable_subtype_coe.comp he.measurable_invFun,
    fun μ hμ => congrArg Subtype.val (he.leftInverse_invFun ⟨μ,hμ⟩)⟩

end inverse

/-- The laws of the weighted coordinates on the unit interval. -/
def faded (P : ℝ → ProbabilityMeasure Cloud) (χ : ℕ → Density) (s : ℝ) : ProbabilityMeasure (ℕ → ℝ) :=
  (P (-Real.log (1-s))).map fun μ => (1-s) • marks χ μ

section faded
variable {P : ℝ → ProbabilityMeasure Cloud} {χ : ℕ → Density}

theorem faded_meas (hχ : ∀ j, IsTest (χ j)) (a : ℝ) : Measurable fun μ => a • marks χ μ :=
  ((marks_cont hχ).const_smul a).measurable

theorem faded_integral (hχ : ∀ j, IsTest (χ j)) {F : (ℕ → ℝ) → ℝ} (hF : Measurable F) (s : ℝ) :
    (∫ x, F x ∂(faded P χ s : Measure (ℕ → ℝ))) =
      ∫ μ, F ((1-s) • marks χ μ) ∂(P (-Real.log (1-s)) : Measure Cloud) := by
  rw [faded,ProbabilityMeasure.toMeasure_map,
    integral_map (faded_meas hχ _).aemeasurable hF.aestronglyMeasurable]

theorem faded_cont (hP : Continuous P) (hχ : ∀ j, IsTest (χ j)) : ContinuousOn (faded P χ) (Icc 0 1) := by
  choose C hC using fun l => test_bound (hχ l)
  let K : Set (ℕ → ℝ) := univ.pi fun l => Icc (-C l) (C l)
  have hK : IsCompact K := isCompact_univ_pi fun l => isCompact_Icc
  have hjK (μ) : marks χ μ ∈ K := fun l _ => abs_le.mp (mark_bound (hC l) μ)
  intro s hs
  rw [ContinuousWithinAt,ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro F
  have hF : Continuous fun p : ℝ × (ℕ → ℝ) => F (p.1 • p.2) := F.continuous.comp (by fun_prop)
  simp_rw [faded_integral hχ F.continuous.measurable]
  rcases hs.2.lt_or_eq with h|h
  · have hj := joint_mean hP (marks_cont hχ) hK hjK hF
    have hc : ContinuousWithinAt (fun s : ℝ => (1-s,-Real.log (1-s))) (Icc 0 1) s := by
      refine ContinuousAt.continuousWithinAt ?_
      have : ContinuousAt (fun s : ℝ => Real.log (1-s)) s :=
        ContinuousAt.log (by fun_prop) (by linarith)
      exact (by fun_prop : ContinuousAt (fun s : ℝ => 1-s) s).prodMk this.neg
    exact ContinuousWithinAt.comp (f := fun s : ℝ => (1-s,-Real.log (1-s))) (s := Icc 0 1) (x := s)
      (hj (1-s,-Real.log (1-s)) ⟨⟨by linarith,by linarith [hs.1]⟩,mem_univ _⟩) hc
      fun x hx => ⟨⟨by linarith [hx.2],by linarith [hx.1]⟩,mem_univ _⟩
  · subst h
    have h₀ : (∫ μ, F ((1-1:ℝ) • marks χ μ) ∂(P (-Real.log (1-1)) : Measure Cloud)) = F 0 := by simp
    rw [h₀,Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ,hδ,h⟩ := uniform_first hF hK (half_pos hε)
    refine ⟨δ,hδ,fun x hx hd => ?_⟩
    have hx1 : 1 - x ∈ Icc (0:ℝ) 1 := ⟨by linarith [hx.2],by linarith [hx.1]⟩
    have hb (μ) : ‖F ((1-x) • marks χ μ) - F 0‖ ≤ ε/2 := by
      have := h (1-x) hx1 0 ⟨le_rfl,zero_le_one⟩ (by
        rw [sub_zero,abs_of_nonneg hx1.1]
        rw [Real.dist_eq,abs_sub_comm,abs_of_nonneg hx1.1] at hd
        exact hd) _ (hjK μ)
      simpa only [zero_smul] using this
    have hi : Integrable (fun μ => F ((1-x) • marks χ μ)) (P (-Real.log (1-x)) : Measure Cloud) :=
      mean_int (f := fun μ => F ((1-x) • marks χ μ)) (F.continuous.comp ((marks_cont hχ).const_smul (1-x)))
        (fun μ => F.norm_coe_le_norm _) _
    have e : (∫ μ, F ((1-x) • marks χ μ) ∂(P (-Real.log (1-x)) : Measure Cloud)) - F 0 =
        ∫ μ, (F ((1-x) • marks χ μ) - F 0) ∂(P (-Real.log (1-x)) : Measure Cloud) := by
      rw [integral_sub hi (integrable_const _)]
      simp
    rw [dist_eq_norm,e]
    exact ((norm_integral_le_of_norm_le_const (ae_of_all _ hb)).trans (by simp)).trans_lt (half_lt_self hε)

end faded

section curves
variable {P : ℝ → ProbabilityMeasure Cloud} {χ : ℕ → Density} {q : ℕ → Cloud → ℝ} {W : Set Cloud}
  {I : (ℕ → ℝ) → Cloud}

/-- The velocity of the weighted coordinates. -/
def fadedField (q : ℕ → Cloud → ℝ) (I : (ℕ → ℝ) → Cloud) (s : ℝ) (y : ℕ → ℝ) (l : ℕ) : ℝ :=
  -((1-s)⁻¹ * y l) + q l (I ((1-s)⁻¹ • y))

theorem fadedField_meas (hI : Measurable I) (hq : ∀ l, Measurable (q l)) :
    Measurable (Function.uncurry (fadedField q I)) := by
  refine measurable_pi_iff.mpr fun l => ?_
  have h₁ : Measurable fun p : ℝ × (ℕ → ℝ) => (1-p.1)⁻¹ := (measurable_const.sub measurable_fst).inv
  have h₂ : Measurable fun p : ℝ × (ℕ → ℝ) => (1-p.1)⁻¹ • p.2 := h₁.smul measurable_snd
  exact (h₁.mul ((measurable_pi_apply l).comp measurable_snd)).neg.add ((hq l).comp (hI.comp h₂))

theorem fadedField_clock (hI : ∀ μ ∈ W, I (marks χ μ) = μ) {μ : Cloud} (hμ : μ ∈ W) (r : ℝ) (l : ℕ) :
    fadedField q I (clock r) (Real.exp (-r) • marks χ μ) l = q l μ - marks χ μ l := by
  have h : (Real.exp (-r))⁻¹ • Real.exp (-r) • marks χ μ = marks χ μ := by
    rw [smul_smul,inv_mul_cancel₀ (Real.exp_pos _).ne',one_smul]
  have h' : (Real.exp (-r))⁻¹ * (Real.exp (-r) • marks χ μ) l = marks χ μ l := congrFun h l
  rw [fadedField,clock_one,h',h,hI μ hμ]
  ring

theorem exp_meas : Measurable fun r : ℝ => ENNReal.ofReal (Real.exp (-r)) := by fun_prop

theorem exp_mass : (∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (Real.exp (-r))) < ⊤ := by
  have h := exp_neg_integrableOn_Ioi 0 (one_pos)
  simp only [neg_mul,one_mul] at h
  have := h.2
  rwa [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun r => (Real.exp_pos _).le)] at this

theorem image_lintegral (g : ℝ → ℝ≥0∞) : (∫⁻ s in Ioc 0 1, g s) =
    ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (Real.exp (-r)) * g (clock r) := by
  rw [← setLIntegral_congr (Ioo_ae_eq_Ioc (μ := volume)),← clock_Ioi,
    lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
      (fun r _ => (clock_deriv r).hasDerivWithinAt) clock_strict.injective.injOn]
  simp only [abs_of_pos (Real.exp_pos _)]

/-- The input of the superposition principle, and its result in the weighted coordinates. -/
theorem faded_curves (sp : Superposition) (hP : Continuous P) (hχ : ∀ j, IsTest (χ j))
    (hI : Measurable I) (hIW : ∀ μ ∈ W, I (marks χ μ) = μ)
    (hW : ∀ t ≥ 0, ∀ᵐ μ ∂(P t : Measure Cloud), μ ∈ W)
    (hq : ∀ l, Measurable (q l))
    (hint : ∀ l, (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (Real.exp (-t)) *
      ∫⁻ μ, ENNReal.ofReal |q l μ| ∂(P t : Measure Cloud)) < ⊤)
    (heq : ∀ (m : ℕ) (ψ : (Fin m → ℝ) → ℝ), ContDiff ℝ 1 ψ → ∀ s t, 0 ≤ s → s ≤ t →
      (∫ μ, ψ (fun i => avg (χ i) μ) ∂(P t : Measure Cloud)) -
        (∫ μ, ψ (fun i => avg (χ i) μ) ∂(P s : Measure Cloud)) =
        ∫ τ in Ioc s t, ∫ μ, fderiv ℝ ψ (fun i => avg (χ i) μ) (fun i => q i μ) ∂(P τ : Measure Cloud)) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (x : Ω → ℝ → ℕ → ℝ), IsProbabilityMeasure μ ∧
      (∀ ω, ContinuousOn (x ω) (Icc 0 1)) ∧ (∀ t ∈ Icc (0:ℝ) 1, Measurable fun ω => x ω t) ∧
      (∀ t ∈ Ioo (0:ℝ) 1, μ.map (fun ω => x ω t) = faded P χ t) ∧
      ∀ᵐ ω ∂μ, ∀ l, IntegrableOn (fun τ => fadedField q I τ (x ω τ) l) (Ioc 0 1) ∧
        ∀ s t, 0 ≤ s → s ≤ t → t ≤ 1 → x ω t l - x ω s l = ∫ τ in Ioc s t, fadedField q I τ (x ω τ) l := by
  choose C hC using fun l => test_bound (hχ l)
  have hcm := fadedField_meas hI hq
  have hcl (s : ℝ) (l : ℕ) : Measurable fun x => fadedField q I s x l :=
    (measurable_pi_apply l).comp (hcm.comp measurable_prodMk_left)
  have hqm (l : ℕ) : Measurable fun μ => ENNReal.ofReal |q l μ| := (hq l).norm.ennreal_ofReal
  have hκm := laws_measurable hP
  let κ : ProbabilityTheory.Kernel ℝ Cloud := ⟨fun t => P t,hκm⟩
  have hκp : ProbabilityTheory.IsMarkovKernel κ := ⟨fun t => (P t).2⟩
  have hflow (r : ℝ) : (faded P χ (clock r) : Measure (ℕ → ℝ)) =
      (P r : Measure Cloud).map fun μ => Real.exp (-r) • marks χ μ := by
    rw [faded,log_clock,clock_one]
    rfl
  refine sp 1 one_pos (faded P χ) (fadedField q I) (faded_cont hP hχ) hcm (fun l => ?_) ?_
  · -- each component is integrable
    rw [image_lintegral]
    have hle : ∀ r ∈ Ioi (0:ℝ), ENNReal.ofReal (Real.exp (-r)) *
        (∫⁻ x, ENNReal.ofReal |fadedField q I (clock r) x l| ∂(faded P χ (clock r) : Measure (ℕ → ℝ))) ≤
        ENNReal.ofReal (Real.exp (-r)) * ENNReal.ofReal (C l) + ENNReal.ofReal (Real.exp (-r)) *
          ∫⁻ μ, ENNReal.ofReal |q l μ| ∂(P r : Measure Cloud) := by
      intro r hr
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hcn : Measurable fun x => ENNReal.ofReal |fadedField q I (clock r) x l| :=
        (hcl _ l).norm.ennreal_ofReal
      rw [hflow,lintegral_map hcn (faded_meas hχ _)]
      calc _ ≤ ∫⁻ μ, (ENNReal.ofReal (C l) + ENNReal.ofReal |q l μ|) ∂(P r : Measure Cloud) := by
            refine lintegral_mono_ae ?_
            filter_upwards [hW r (le_of_lt hr)] with μ hμ
            rw [fadedField_clock hIW hμ,← ENNReal.ofReal_add ((abs_nonneg _).trans (hC l 0)) (abs_nonneg _)]
            refine ENNReal.ofReal_le_ofReal ((abs_sub _ _).trans ?_)
            have := mark_bound (hC l) μ
            simp only [marks]
            linarith
        _ = _ := by
            rw [lintegral_add_left measurable_const]
            simp
    refine (setLIntegral_mono' measurableSet_Ioi hle).trans_lt ?_
    rw [lintegral_add_left (exp_meas.mul_const _)]
    refine ENNReal.add_lt_top.mpr ⟨?_,hint l⟩
    rw [lintegral_mul_const _ exp_meas]
    exact ENNReal.mul_lt_top exp_mass ENNReal.ofReal_lt_top
  · -- the continuity equation
    rintro m ψ hψ ⟨M,hM⟩ s t hs hst ht
    let j (μ : Cloud) (i : Fin m) : ℝ := avg (χ i) μ
    let v (μ : Cloud) (i : Fin m) : ℝ := q i μ
    have hj : Continuous j := continuous_pi fun i => avg_continuous (hχ i).1.continuous (hC i)
    have hv : Measurable v := measurable_pi_iff.mpr fun i => hq i
    let R := ∑ i : Fin m, |C i|
    have hR0 : 0 ≤ R := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hR (μ) : ‖j μ‖ ≤ R := by
      refine (pi_norm_le_iff_of_nonneg hR0).mpr fun i => ?_
      refine ((mark_bound (hC i) μ).trans (le_abs_self _)).trans ?_
      exact Finset.single_le_sum (f := fun i : Fin m => |C i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0).1
    let S (r : ℝ) : ℝ≥0∞ := ∑ i : Fin m, ∫⁻ μ, ENNReal.ofReal |q i μ| ∂(P r : Measure Cloud)
    have hvS (r : ℝ) : (∫⁻ μ, ‖v μ‖ₑ ∂(P r : Measure Cloud)) ≤ S r := by
      simp only [S]
      rw [← lintegral_finsetSum (f := fun (i : Fin m) μ => ENNReal.ofReal |q i μ|) _ fun i _ => hqm i]
      refine lintegral_mono fun μ => ?_
      have h₁ : ‖v μ‖ ≤ ∑ i : Fin m, |q i μ| :=
        (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)).mpr fun i =>
          Finset.single_le_sum (f := fun i : Fin m => |q i μ|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
      rw [← ofReal_norm,← ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _]
      exact ENNReal.ofReal_le_ofReal h₁
    have hSl (l : ℕ) : Measurable fun r => ∫⁻ μ, ENNReal.ofReal |q l μ| ∂(P r : Measure Cloud) :=
      ((hqm l).comp measurable_snd).lintegral_kernel_prod_right' (κ := κ)
    have hSm : Measurable S := Finset.measurable_fun_sum _ fun i _ => hSl i
    have hSi : (∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (Real.exp (-r)) * S r) < ⊤ := by
      simp only [S,Finset.mul_sum]
      rw [lintegral_finsetSum (f := fun (i : Fin m) r => ENNReal.ofReal (Real.exp (-r)) *
        ∫⁻ μ, ENNReal.ofReal |q i μ| ∂(P r : Measure Cloud)) _ fun i _ => exp_meas.mul (hSl i)]
      exact ENNReal.sum_lt_top.mpr fun i _ => hint i
    have hfin (T : ℝ) : (∫⁻ t in Ioc 0 T, ∫⁻ μ, ‖v μ‖ₑ ∂(P t : Measure Cloud)) < ⊤ := by
      have h₁ : ∀ r ∈ Ioc 0 T, (∫⁻ μ, ‖v μ‖ₑ ∂(P r : Measure Cloud)) ≤
          ENNReal.ofReal (Real.exp T) * (ENNReal.ofReal (Real.exp (-r)) * S r) := by
        intro r hr
        rw [← mul_assoc,← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
        refine (hvS r).trans (le_mul_of_one_le_left (by positivity) ?_)
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by linarith [hr.2]))
      refine (setLIntegral_mono' measurableSet_Ioc h₁).trans_lt ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hss : Ioc 0 T ⊆ Ioi 0 := fun r hr => hr.1
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((lintegral_mono_set hss).trans_lt hSi)
    -- the means of the velocity on both time scales
    let inner (τ : ℝ) := ∫ x, fderiv ℝ ψ (fun i : Fin m => x i) (fun i : Fin m => fadedField q I τ x i)
      ∂(faded P χ τ : Measure (ℕ → ℝ))
    let G (p : ℝ × Cloud) : ℝ := fderiv ℝ ψ (Real.exp (-p.1) • j p.2) (Real.exp (-p.1) • (v p.2 - j p.2))
    have hdψ : Continuous (fderiv ℝ ψ) := hψ.continuous_fderiv (by simp)
    have hap : Continuous fun p : (Fin m → ℝ) × (Fin m → ℝ) => fderiv ℝ ψ p.1 p.2 := by fun_prop
    have hGm : Measurable G := by
      have h₁ : Measurable fun p : ℝ × Cloud => Real.exp (-p.1) • j p.2 :=
        (Real.measurable_exp.comp measurable_fst.neg).smul (hj.measurable.comp measurable_snd)
      have h₂ : Measurable fun p : ℝ × Cloud => Real.exp (-p.1) • (v p.2 - j p.2) :=
        (Real.measurable_exp.comp measurable_fst.neg).smul ((hv.sub hj.measurable).comp measurable_snd)
      exact hap.measurable.comp (h₁.prodMk h₂)
    have hinner (r : ℝ) (hr : 0 ≤ r) : |Real.exp (-r)| • inner (clock r) = ∫ μ, G (r,μ) ∂(P r : Measure Cloud) := by
      have hm : Measurable fun x : ℕ → ℝ => fderiv ℝ ψ (fun i : Fin m => x i)
          (fun i : Fin m => fadedField q I (clock r) x i) :=
        hap.measurable.comp ((measurable_pi_iff.mpr fun i => measurable_pi_apply _).prodMk
          (measurable_pi_iff.mpr fun i => hcl _ _))
      simp only [inner]
      rw [hflow,integral_map (faded_meas hχ _).aemeasurable hm.aestronglyMeasurable,← integral_smul]
      apply integral_congr_ae
      filter_upwards [hW r hr] with μ hμ
      simp only [G,map_smul,abs_of_pos (Real.exp_pos _)]
      congr 2
      funext i
      exact fadedField_clock hIW hμ r i
    have hinti : IntegrableOn inner (Ioc 0 1) := by
      rw [← integrableOn_congr_set_ae (Ioo_ae_eq_Ioc (μ := volume)),← clock_Ioi,
        integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
          (fun r _ => (clock_deriv r).hasDerivWithinAt) clock_strict.injective.injOn]
      have hGs : StronglyMeasurable fun r => ∫ μ, G (r,μ) ∂(P r : Measure Cloud) :=
        hGm.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)
      refine IntegrableOn.congr_fun (f := fun r => ∫ μ, G (r,μ) ∂(P r : Measure Cloud)) ?_
        (fun r hr => (hinner r (le_of_lt hr)).symm) measurableSet_Ioi
      refine ⟨hGs.aestronglyMeasurable,?_⟩
      have hle : ∀ r ∈ Ioi (0:ℝ), ‖∫ μ, G (r,μ) ∂(P r : Measure Cloud)‖ₑ ≤
          ENNReal.ofReal M * (ENNReal.ofReal (Real.exp (-r)) * S r) +
            ENNReal.ofReal M * (ENNReal.ofReal (Real.exp (-r)) * ENNReal.ofReal R) := by
        intro r hr
        refine (enorm_integral_le_lintegral_enorm _).trans ?_
        rw [← mul_add,← mul_add,← mul_assoc]
        calc _ ≤ ∫⁻ μ, ENNReal.ofReal M * ENNReal.ofReal (Real.exp (-r)) * (‖v μ‖ₑ + ENNReal.ofReal R)
              ∂(P r : Measure Cloud) := by
              refine lintegral_mono fun μ => ?_
              rw [← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_mul hM0,
                ← ENNReal.ofReal_add (norm_nonneg _) hR0,← ENNReal.ofReal_mul (by positivity)]
              refine ENNReal.ofReal_le_ofReal ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
              rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le,mul_assoc]
              refine mul_le_mul (hM _).2 (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
                (by positivity) hM0
              exact (norm_sub_le _ _).trans (add_le_add le_rfl (hR μ))
          _ = ENNReal.ofReal M * ENNReal.ofReal (Real.exp (-r)) *
              ((∫⁻ μ, ‖v μ‖ₑ ∂(P r : Measure Cloud)) + ENNReal.ofReal R) := by
              rw [lintegral_const_mul' _ _ (by finiteness),lintegral_add_right _ measurable_const]
              simp
          _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (hvS r) le_rfl) (by positivity)
      refine (setLIntegral_mono' measurableSet_Ioi hle).trans_lt ?_
      rw [lintegral_add_right _ ((exp_meas.mul_const _).const_mul _),
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hSi,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top exp_mass ENNReal.ofReal_lt_top)⟩
    have hψm : Measurable fun x : ℕ → ℝ => ψ fun i : Fin m => x i :=
      hψ.continuous.measurable.comp (measurable_pi_iff.mpr fun i => measurable_pi_apply _)
    let g (τ : ℝ) := ∫ x, ψ (fun i : Fin m => x i) ∂(faded P χ τ : Measure (ℕ → ℝ))
    have hgc : ContinuousOn g (Icc 0 1) := by
      have hb : Continuous fun x : ℕ → ℝ => ψ fun i : Fin m => x i := hψ.continuous.comp (by fun_prop)
      intro τ hτ
      exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (faded_cont hP hχ τ hτ))
        (BoundedContinuousFunction.ofNormedAddCommGroup _ hb M fun x => (hM _).1)
    have key (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < 1) : g y - g x = ∫ τ in Ioc x y, inner τ := by
      let r₁ := -Real.log (1-x)
      let r₂ := -Real.log (1-y)
      have hr₁ : clock r₁ = x := clock_log (hxy.trans_lt hy)
      have hr₂ : clock r₂ = y := clock_log hy
      have h₁ : 0 ≤ r₁ := log_nn hx (hxy.trans hy.le)
      have h₁₂ : r₁ ≤ r₂ := by rwa [← clock_strict.le_iff_le,hr₁,hr₂]
      have hw := (weighted_equation hP hj hR hv (hfin r₂) (heq m) hψ h₁ h₁₂ le_rfl).2
      have hg (r : ℝ) : g (clock r) = ∫ μ, ψ (Real.exp (-r) • j μ) ∂(P r : Measure Cloud) := by
        simp only [g]
        rw [hflow,integral_map (faded_meas hχ _).aemeasurable hψm.aestronglyMeasurable]
        rfl
      rw [← hr₁,← hr₂,hg,hg,hw,← clock_Ioc,integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc
        (fun r _ => (clock_deriv r).hasDerivWithinAt) clock_strict.injective.injOn]
      refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
      exact (hinner r (h₁.trans hr.1.le)).symm
    change g t - g s = ∫ τ in Ioc s t, inner τ
    rcases ht.lt_or_eq with h|h
    · exact key s t hs hst h
    rcases hst.eq_or_lt with h'|h'
    · subst h'
      simp
    subst h
    have hE : EqOn (fun y => g y - g s) (fun y => ∫ τ in Ioc s y, inner τ) (Ico s 1) :=
      fun y hy => key s y hs hy.1 hy.2
    have hcl₁ : ContinuousOn (fun y => g y - g s) (Icc s 1) :=
      (hgc.mono (Icc_subset_Icc hs le_rfl)).sub continuousOn_const
    have hcl₂ : ContinuousOn (fun y => ∫ τ in Ioc s y, inner τ) (Icc s 1) :=
      intervalIntegral.continuousOn_primitive ((integrableOn_Icc_iff_integrableOn_Ioc (μ := volume)).mpr
        (hinti.mono_set (Ioc_subset_Ioc hs le_rfl)))
    exact hE.of_subset_closure hcl₁ hcl₂ Ico_subset_Icc_self (by rw [closure_Ico h'.ne]) ⟨hst,le_rfl⟩

theorem faded_clock (r : ℝ) : (faded P χ (clock r) : Measure (ℕ → ℝ)) =
    (P r : Measure Cloud).map fun μ => Real.exp (-r) • marks χ μ := by
  rw [faded,log_clock,clock_one]
  rfl

end curves

/-- A velocity that is bounded by the production has the weighted bound. -/
theorem weighted_finite {P : ℝ → ProbabilityMeasure Cloud} {Q : Cloud → ℝ} {D : Cloud → ℝ≥0∞} {A : ℝ≥0∞}
    (hA : A ≠ ⊤) (h : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), (∫⁻ μ, ENNReal.ofReal |Q μ| ∂(P t : Measure Cloud)) ≤
      A + A * ∫⁻ μ, D μ ∂(P t : Measure Cloud))
    (hD : (∫⁻ t in Ioi (0:ℝ), ∫⁻ μ, D μ ∂(P t : Measure Cloud)) < ⊤) :
    (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (Real.exp (-t)) *
      ∫⁻ μ, ENNReal.ofReal |Q μ| ∂(P t : Measure Cloud)) < ⊤ := by
  have hle : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ENNReal.ofReal (Real.exp (-t)) *
      (∫⁻ μ, ENNReal.ofReal |Q μ| ∂(P t : Measure Cloud)) ≤
      ENNReal.ofReal (Real.exp (-t)) * A + A * ∫⁻ μ, D μ ∂(P t : Measure Cloud) := by
    filter_upwards [h,ae_restrict_mem measurableSet_Ioi] with t ht ht0
    refine (mul_le_mul_of_nonneg_left ht (by positivity)).trans ?_
    rw [mul_add]
    refine add_le_add le_rfl (mul_le_of_le_one_left (by positivity) ?_)
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (by linarith [show 0 < t from ht0]))
  refine (lintegral_mono_ae hle).trans_lt ?_
  rw [lintegral_add_left (exp_meas.mul_const _),lintegral_mul_const _ exp_meas,lintegral_const_mul' _ _ hA]
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top exp_mass hA.lt_top,ENNReal.mul_lt_top hA.lt_top hD⟩

/-- The measure on the curves, for laws that are continuous on the whole line. -/
theorem curves_line (sp : Superposition) {P : ℝ → ProbabilityMeasure Cloud} (hP : Continuous P)
    {μ₀ : Cloud} (h0 : (P 0 : Measure Cloud) = Measure.dirac μ₀) {E : ℝ}
    (hE : ∀ t ≥ 0, ∀ᵐ μ ∂(P t : Measure Cloud), warmth μ ≤ ENNReal.ofReal E)
    {χ : ℕ → Density} (hχ : ∀ j, IsTest (χ j))
    (hd : ∀ φ, IsTest φ → ∃ q : ℕ → ℕ, (∃ C, ∀ k v, |χ (q k) v| ≤ C) ∧
      ∀ v, Tendsto (fun k => χ (q k) v) atTop (𝓝 (φ v)))
    {q : ℕ → Cloud → ℝ} (hq : ∀ l, Measurable (q l))
    (hint : ∀ l, (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (Real.exp (-t)) *
      ∫⁻ μ, ENNReal.ofReal |q l μ| ∂(P t : Measure Cloud)) < ⊤)
    (heq : ∀ (m : ℕ) (ψ : (Fin m → ℝ) → ℝ), ContDiff ℝ 1 ψ → ∀ s t, 0 ≤ s → s ≤ t →
      (∫ μ, ψ (fun i => avg (χ i) μ) ∂(P t : Measure Cloud)) -
        (∫ μ, ψ (fun i => avg (χ i) μ) ∂(P s : Measure Cloud)) =
        ∫ τ in Ioc s t, ∫ μ, fderiv ℝ ψ (fun i => avg (χ i) μ) (fun i => q i μ) ∂(P τ : Measure Cloud)) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ρ : Measure Ω) (X : Ω → ℝ → Cloud), IsProbabilityMeasure ρ ∧
      Measurable (Function.uncurry X) ∧ (∀ t ≥ 0, ρ.map (fun ω => X ω t) = P t) ∧
      ∀ᵐ ω ∂ρ, X ω 0 = μ₀ ∧ (∀ t ≥ 0, warmth (X ω t) ≤ ENNReal.ofReal E) ∧
        ∀ l s t, 0 ≤ s → s ≤ t → IntegrableOn (fun τ => q l (X ω τ)) (Ioc s t) ∧
          avg (χ l) (X ω t) - avg (χ l) (X ω s) = ∫ τ in Ioc s t, q l (X ω τ) := by
  let W : Set Cloud := {μ | warmth μ ≤ ENNReal.ofReal E}
  have hWc : IsCompact W := warm_compact E
  have hWm : MeasurableSet W := hWc.isClosed.measurableSet
  have hWne : W.Nonempty := by
    have := hE 0 le_rfl
    exact ⟨_,(this.exists).choose_spec⟩
  have hinj := marks_inj hχ hd
  obtain ⟨I,hI,hIW⟩ := exists_inverse hχ hinj hWc hWne
  obtain ⟨Ω,mΩ,ρ,x,hρ,hxc,hxm,hxl,hode⟩ := faded_curves sp hP hχ hI hIW hE hq hint heq
  have hJW : IsClosed (marks χ '' W) := (hWc.image (marks_cont hχ)).isClosed
  -- the law at the time zero
  have hlaw0 : ρ.map (fun ω => x ω 0) = (faded P χ 0 : Measure (ℕ → ℝ)) := by
    have hm0 := hxm 0 ⟨le_rfl,zero_le_one⟩
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun F => ?_
    let s (k : ℕ) : ℝ := ((k:ℝ)+2)⁻¹
    have hs0 (k) : 0 < s k := by simp only [s]; positivity
    have hs1 (k) : s k < 1 := inv_lt_one_of_one_lt₀ (by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)])
    have hsl : Tendsto s atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have hsw : Tendsto s atTop (𝓝[Icc 0 1] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hsl,Eventually.of_forall fun k => ⟨(hs0 k).le,(hs1 k).le⟩⟩
    have h₁ : Tendsto (fun k => ∫ ω, F (x ω (s k)) ∂ρ) atTop (𝓝 (∫ ω, F (x ω 0) ∂ρ)) :=
      tendsto_integral_of_dominated_convergence (fun _ => ‖F‖)
        (fun k => (F.continuous.measurable.comp (hxm _ ⟨(hs0 k).le,(hs1 k).le⟩)).aestronglyMeasurable)
        (integrable_const _) (fun k => ae_of_all _ fun ω => F.norm_coe_le_norm _)
        (ae_of_all _ fun ω => (F.continuous.tendsto _).comp ((hxc ω 0 ⟨le_rfl,zero_le_one⟩).tendsto.comp hsw))
    have h₂ := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
      ((faded_cont hP hχ 0 ⟨le_rfl,zero_le_one⟩).tendsto.comp hsw)) F
    rw [integral_map hm0.aemeasurable F.continuous.measurable.aestronglyMeasurable]
    refine tendsto_nhds_unique h₁ (h₂.congr fun k => ?_)
    simp only [Function.comp_apply]
    rw [← hxl (s k) ⟨hs0 k,hs1 k⟩,integral_map (hxm _ ⟨(hs0 k).le,(hs1 k).le⟩).aemeasurable
      F.continuous.measurable.aestronglyMeasurable]
  have hlaw (t : ℝ) (ht : 0 ≤ t) : ρ.map (fun ω => x ω (clock t)) =
      (P t : Measure Cloud).map fun μ => Real.exp (-t) • marks χ μ := by
    rw [← faded_clock]
    rcases ht.eq_or_lt with h|h
    · rw [← h,clock_zero]
      exact hlaw0
    · exact hxl _ ⟨by rw [← clock_zero]; exact clock_strict h,clock_lt t⟩
  have hct (t : ℝ) (ht : 0 ≤ t) : clock t ∈ Icc (0:ℝ) 1 := ⟨clock_nn ht,(clock_lt t).le⟩
  -- the coordinates without the weight
  let h (ω : Ω) (t : ℝ) : ℕ → ℝ := Real.exp (max t 0) • x ω (clock (max t 0))
  have hhc (ω) : Continuous (h ω) := by
    have h₁ : Continuous fun t : ℝ => x ω (clock (max t 0)) :=
      (hxc ω).comp_continuous (clock_cont.comp (by fun_prop)) fun t => hct _ (le_max_right _ _)
    exact (by fun_prop : Continuous fun t : ℝ => Real.exp (max t 0)).smul h₁
  have hhm (t : ℝ) : Measurable fun ω => h ω t := by
    have h₁ : Measurable fun y : ℕ → ℝ => Real.exp (max t 0) • y := measurable_const_smul _
    exact h₁.comp (hxm _ (hct _ (le_max_right t 0)))
  have hhj : Measurable (Function.uncurry h) := by
    have := measurable_uncurry_of_continuous_of_measurable (u := fun t ω => h ω t) hhc hhm
    exact this.comp measurable_swap
  have hh (ω) {t : ℝ} (ht : 0 ≤ t) : h ω t = Real.exp t • x ω (clock t) := by
    simp only [h,max_eq_left ht]
  have hhl (t : ℝ) (ht : 0 ≤ t) : ρ.map (fun ω => h ω t) = (P t : Measure Cloud).map (marks χ) := by
    have h₁ : (fun ω => h ω t) = (fun y : ℕ → ℝ => Real.exp t • y) ∘ fun ω => x ω (clock t) :=
      funext fun ω => hh ω ht
    have h₂ : Measurable fun y : ℕ → ℝ => Real.exp t • y := measurable_const_smul _
    rw [h₁,← Measure.map_map h₂ (hxm _ (hct t ht)),hlaw t ht,Measure.map_map h₂ (faded_meas hχ _)]
    congr 1
    funext μ
    simp only [Function.comp_apply,smul_smul,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_smul]
  let X (ω : Ω) (t : ℝ) : Cloud := I (h ω t)
  have hXl (t : ℝ) (ht : 0 ≤ t) : ρ.map (fun ω => X ω t) = P t := by
    have h₁ : (fun ω => X ω t) = I ∘ fun ω => h ω t := rfl
    rw [h₁,← Measure.map_map hI (hhm t),hhl t ht,Measure.map_map hI (marks_cont hχ).measurable]
    refine (Measure.map_congr ?_).trans Measure.map_id
    filter_upwards [hE t ht] with μ hμ
    exact hIW μ hμ
  refine ⟨Ω,mΩ,ρ,X,hρ,hI.comp hhj,hXl,?_⟩
  have hrat : ∀ᵐ ω ∂ρ, ∀ k : ℚ, h ω k ∈ marks χ '' W := by
    refine ae_all_iff.mpr fun k => ?_
    have h₁ (ω) : h ω k = h ω (max (k:ℝ) 0) := by
      simp only [h,max_eq_left (le_max_right (k:ℝ) 0)]
    have h₂ : ∀ᵐ y ∂ρ.map (fun ω => h ω (max (k:ℝ) 0)), y ∈ marks χ '' W := by
      rw [hhl _ (le_max_right _ _)]
      refine (ae_map_iff (p := fun y => y ∈ marks χ '' W) (marks_cont hχ).measurable.aemeasurable
        hJW.measurableSet).mpr ?_
      filter_upwards [hE _ (le_max_right (k:ℝ) 0)] with μ hμ
      exact mem_image_of_mem _ hμ
    filter_upwards [(ae_map_iff (p := fun y => y ∈ marks χ '' W) (hhm _).aemeasurable
      hJW.measurableSet).mp h₂] with ω hω
    rwa [h₁]
  have hzero : ∀ᵐ ω ∂ρ, X ω 0 = μ₀ := by
    have h₁ : ∀ᵐ μ ∂ρ.map (fun ω => X ω 0), μ = μ₀ := by
      rw [hXl 0 le_rfl,h0,ae_dirac_iff (measurableSet_singleton μ₀)]
    exact (ae_map_iff (hI.comp (hhm 0)).aemeasurable (measurableSet_singleton μ₀)).mp h₁
  filter_upwards [hrat,hzero,hode] with ω hω hω0 hωode
  have hall (t : ℝ) : h ω t ∈ marks χ '' W :=
    isClosed_property Rat.denseRange_cast (hJW.preimage (hhc ω)) hω t
  have hX (t : ℝ) : X ω t ∈ W ∧ marks χ (X ω t) = h ω t := by
    obtain ⟨μ,hμ,he⟩ := hall t
    have h₁ : X ω t = μ := by
      simp only [X]
      rw [← he,hIW μ hμ]
    rw [h₁]
    exact ⟨hμ,he⟩
  refine ⟨hω0,fun t _ => (hX t).1,fun l s t hs hst => ?_⟩
  have ht := hs.trans hst
  let a (r : ℝ) := Real.exp (-r) * fadedField q I (clock r) (x ω (clock r)) l
  let y (r : ℝ) := x ω (clock r) l
  have hsub (r : ℝ) (hr : s ≤ r) : Ioc (clock s) (clock r) ⊆ Ioc 0 1 :=
    Ioc_subset_Ioc (clock_nn hs) (clock_lt r).le
  have ha : IntegrableOn a (Ioc s t) := by
    have h₁ := (hωode l).1.mono_set (hsub t hst)
    rw [← clock_Ioc,integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioc
      (fun r _ => (clock_deriv r).hasDerivWithinAt) clock_strict.injective.injOn] at h₁
    simpa only [abs_of_pos (Real.exp_pos _),smul_eq_mul] using h₁
  have hy (r : ℝ) (hr : r ∈ Icc s t) : y r - y s = ∫ ρ in Ioc s r, a ρ := by
    have h₁ := (hωode l).2 (clock s) (clock r) (clock_nn hs) (clock_strict.monotone hr.1) (clock_lt r).le
    rw [← clock_Ioc,integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc
      (fun r _ => (clock_deriv r).hasDerivWithinAt) clock_strict.injective.injOn] at h₁
    simpa only [abs_of_pos (Real.exp_pos _),smul_eq_mul] using h₁
  have hq' (r : ℝ) (hr : 0 ≤ r) : Real.exp r * (y r + a r) = q l (X ω r) := by
    have h₁ : (1 - clock r)⁻¹ = Real.exp r := by rw [clock_one,Real.exp_neg,inv_inv]
    have h₂ : Real.exp r * Real.exp (-r) = 1 := by rw [← Real.exp_add]; simp
    simp only [a,y,fadedField,h₁,X]
    rw [hh ω hr,mul_add,← mul_assoc,h₂]
    ring
  have hav (r : ℝ) (hr : 0 ≤ r) : avg (χ l) (X ω r) = Real.exp r * y r := by
    have h₁ := congrFun (hX r).2 l
    rw [hh ω hr] at h₁
    exact h₁
  have hyc : ContinuousOn y (Icc s t) := by
    have h₁ : ContinuousOn (fun r => x ω (clock r)) (Icc s t) :=
      (hxc ω).comp clock_cont.continuousOn fun r hr => hct r (hs.trans hr.1)
    exact (continuous_apply l).comp_continuousOn h₁
  have hi : IntegrableOn (fun r => Real.exp r * (y r + a r)) (Ioc s t) := by
    have h₁ : IntegrableOn (fun r => y r + a r) (Ioc s t) :=
      (hyc.integrableOn_Icc.mono_set Ioc_subset_Icc_self).add ha
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hst] at h₁ ⊢
    exact h₁.continuousOn_mul Real.continuous_exp.continuousOn
  have hcongr : EqOn (fun r => Real.exp r * (y r + a r)) (fun r => q l (X ω r)) (Ioc s t) :=
    fun r hr => hq' r (hs.trans hr.1.le)
  refine ⟨hi.congr_fun hcongr measurableSet_Ioc,?_⟩
  rw [hav t ht,hav s hs,grown hst ha hy]
  exact setIntegral_congr_fun measurableSet_Ioc hcongr

/-- Proposition 11.3. The laws of the clouds are the laws of random curves that solve the equation.
The integrability of the velocities is needed only with a weight that decays in time. -/
theorem random_curves (sp : Superposition) {P : ℝ → ProbabilityMeasure Cloud} (hP : ContinuousOn P (Ici 0))
    {μ₀ : Cloud} (h0 : (P 0 : Measure Cloud) = Measure.dirac μ₀) {E : ℝ}
    (hE : ∀ t ≥ 0, ∀ᵐ μ ∂(P t : Measure Cloud), warmth μ ≤ ENNReal.ofReal E)
    {χ : ℕ → Density} (hχ : ∀ j, IsTest (χ j))
    (hd : ∀ φ, IsTest φ → ∃ q : ℕ → ℕ, (∃ C, ∀ k v, |χ (q k) v| ≤ C) ∧
      ∀ v, Tendsto (fun k => χ (q k) v) atTop (𝓝 (φ v)))
    {q : ℕ → Cloud → ℝ} (hq : ∀ l, Measurable (q l))
    (hint : ∀ l, (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (Real.exp (-t)) *
      ∫⁻ μ, ENNReal.ofReal |q l μ| ∂(P t : Measure Cloud)) < ⊤)
    (heq : ∀ (m : ℕ) (ψ : (Fin m → ℝ) → ℝ), ContDiff ℝ 1 ψ → ∀ s t, 0 ≤ s → s ≤ t →
      (∫ μ, ψ (fun i => avg (χ i) μ) ∂(P t : Measure Cloud)) -
        (∫ μ, ψ (fun i => avg (χ i) μ) ∂(P s : Measure Cloud)) =
        ∫ τ in Ioc s t, ∫ μ, fderiv ℝ ψ (fun i => avg (χ i) μ) (fun i => q i μ) ∂(P τ : Measure Cloud)) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ρ : Measure Ω) (X : Ω → ℝ → Cloud), IsProbabilityMeasure ρ ∧
      Measurable (Function.uncurry X) ∧ (∀ t ≥ 0, ρ.map (fun ω => X ω t) = P t) ∧
      ∀ᵐ ω ∂ρ, X ω 0 = μ₀ ∧ (∀ t ≥ 0, warmth (X ω t) ≤ ENNReal.ofReal E) ∧
        ∀ l s t, 0 ≤ s → s ≤ t → IntegrableOn (fun τ => q l (X ω τ)) (Ioc s t) ∧
          avg (χ l) (X ω t) - avg (χ l) (X ω s) = ∫ τ in Ioc s t, q l (X ω τ) := by
  let P' (t : ℝ) := P (max t 0)
  have hP' : Continuous P' := hP.comp_continuous (by fun_prop) fun t => le_max_right _ _
  have he (t : ℝ) (ht : 0 ≤ t) : P' t = P t := by simp only [P',max_eq_left ht]
  obtain ⟨Ω,mΩ,ρ,X,h₁,h₂,h₃,h₄⟩ := curves_line sp hP' (μ₀ := μ₀) (by rw [he 0 le_rfl]; exact h0) (E := E)
    (fun t ht => by rw [he t ht]; exact hE t ht) hχ hd hq (fun l => by
      refine lt_of_eq_of_lt (setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_) (hint l)
      simp only [he t (le_of_lt ht)]) (fun m ψ hψ s t hs hst => by
      rw [he t (hs.trans hst),he s hs,heq m ψ hψ s t hs hst]
      refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ => ?_
      simp only [he τ (hs.trans hτ.1.le)])
  exact ⟨Ω,mΩ,ρ,X,h₁,h₂,fun t ht => (h₃ t ht).trans (by rw [he t ht]),h₄⟩

end Kinetic.Kac
end
