module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacGrazeError
public import Kinetic.KacGrazeMeas

@[expose] public section
noncomputable section
open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic.Kac
open Weak

variable {m : ℕ} {γ θ C E : ℝ} {b : ℕ → ℝ → ℝ} {u : Vel} {φ : Fin m → Density} {ψ : (Fin m → ℝ) → ℝ}
  {f : Density} {X : Pair → ℝ} {β : ℕ → ℝ → ℝ}

/-- The function of the pair in the limit of the cut part. -/
def swirl (γ : ℝ) (f : Density) (X : Pair → ℝ) (p : Pair) : ℝ := 4 * divX (cutField γ f X) p

/-- The right side of the Landau equation with a cut test. -/
def glide (γ : ℝ) (f : Density) (X : Pair → ℝ) (μ : Cloud) : ℝ := pairMean (swirl γ f X) μ / 2

theorem swirl_facts (hf : IsTest f) (h₁ : ContDiff ℝ ∞ X) (h₂ : HasCompactSupport X) (h₃ : tsupport X ⊆ offAxis)
    (γ : ℝ) : Measurable (swirl γ f X) ∧ ∃ A, 0 ≤ A ∧ ∀ p, |swirl γ f X p| ≤ A := by
  have hΨ : OffTest (cutField γ f X) := cutField_test hf.1 h₁ h₂ h₃
  obtain ⟨C,hC⟩ := divX_bound hΨ
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  refine ⟨(divX_cont hΨ).measurable.const_mul 4,4*C,by positivity,fun p => ?_⟩
  rw [swirl,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)]
  exact mul_le_mul_of_nonneg_left (hC p) (by norm_num)

theorem glide_eq (hf : IsTest f) (h₁ : ContDiff ℝ ∞ X) (h₂ : HasCompactSupport X) (h₃ : tsupport X ⊆ offAxis)
    {μ : Cloud} (hμ : (μ : Measure Vel) ≪ volume) : glide γ f X μ = -2 * ell (dens μ) (cutField γ f X) := by
  rw [glide,pairMean_dens hμ (swirl_facts hf h₁ h₂ h₃ γ).1,ell]
  simp only [swirl,mul_assoc]
  rw [integral_const_mul]
  ring

/-- The right sides of the Landau equation for clouds with a finite production and a bounded energy. -/
theorem landau_side (hl : -4 ≤ γ) (hu : γ < 0) (hf : IsTest f) {χ : ℕ → Pair → ℝ}
    (x₁ : ∀ M, ContDiff ℝ ∞ (χ M)) (x₂ : ∀ M, HasCompactSupport (χ M)) (x₃ : ∀ M, tsupport (χ M) ⊆ offAxis)
    (x₄ : ∀ M z, χ M z ∈ Icc (0:ℝ) 1) (x₅ : ∀ z ∈ offAxis, Tendsto (fun M => χ M z) atTop (𝓝 1)) (E : ℝ) :
    ∃ A, 0 ≤ A ∧ ∀ μ : Cloud, (μ : Measure Vel) ≪ volume → warmth μ ≤ ENNReal.ofReal E →
      productionL γ (dens μ) < ⊤ →
      |pairing γ .landau f (dens μ)| ≤ A * Real.sqrt (productionL γ (dens μ)).toReal ∧
      (∀ M, |glide γ f (χ M) μ| ≤ A * Real.sqrt (productionL γ (dens μ)).toReal) ∧
      Tendsto (fun M => glide γ f (χ M) μ) atTop (𝓝 (pairing γ .landau f (dens μ))) := by
  obtain ⟨K,hK,hgr⟩ := testL_growth hl hu hf 1 zero_lt_one
  let Mm := 1+|E|
  let w := K * Mm^2 + 5*Mm^2
  have hw0 : 0 ≤ w := by positivity
  refine ⟨2 * Real.sqrt w,by positivity,fun μ hμ hE hD => ?_⟩
  have hwarm : warmth μ < ⊤ := hE.trans_lt ENNReal.ofReal_lt_top
  obtain ⟨ha,hmass,hen⟩ := dens_state hμ hwarm
  have ht : Tame Mm (fun _ => Mm) (dens μ) := by
    refine tame_trivial ha ?_
    rw [hmass,hen]
    refine add_le_add le_rfl ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hE).trans ?_)
    rw [ENNReal.toReal_ofReal']
    exact max_le (le_abs_self E) (abs_nonneg E)
  have h := landau_flux hl hu hf ha hD (θ := fun _ => 1) measurable_const (fun _ => zero_le_one) fun _ => le_rfl
  simp only [one_mul] at h
  obtain ⟨hi,hle⟩ := h
  let I (z : Pair) : ℝ := inner ℝ ((-(‖z.2‖ ^ γ)) • selected (dens μ) z) (testL f z)
  have hW : (∫ z, Weak.testWeight γ f (fun _ => 1) z * binaryDensity (dens μ) z) ≤ w := by
    have hi₁ := (binary_integrable ha.2.2.1).const_mul K
    have hi₂ := (binary_moment ha).1
    have hle : (∫ z, Weak.testWeight γ f (fun _ => 1) z * binaryDensity (dens μ) z) ≤
        ∫ z : Pair, (K * binaryDensity (dens μ) z + ‖z.2‖^2 * binaryDensity (dens μ) z) := by
      refine integral_mono_of_nonneg (ae_of_all _ fun z => mul_nonneg (mul_nonneg (sq_nonneg _)
        (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (sq_nonneg _))) (binary_nn ha z))
        (hi₁.add hi₂) (ae_of_all _ fun z => ?_)
      have := mul_le_mul_of_nonneg_right (hgr z) (binary_nn ha z)
      simp only [Weak.testWeight,one_pow,one_mul] at this ⊢
      linarith
    refine hle.trans ?_
    rw [integral_add hi₁ hi₂,integral_const_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (mass_square ht) hK) (moment_le ht)
  let R := Real.sqrt w * Real.sqrt (productionL γ (dens μ)).toReal
  have hR0 : 0 ≤ R := by positivity
  have hIle : (∫ z, |I z|) ≤ R := by
    refine hle.trans ?_
    have h₂ : Real.sqrt ((productionL γ (dens μ)).toReal/2) ≤ Real.sqrt (productionL γ (dens μ)).toReal :=
      Real.sqrt_le_sqrt (by linarith [ENNReal.toReal_nonneg (a := productionL γ (dens μ))])
    simp only [R]
    rw [mul_comm (Real.sqrt w)]
    exact mul_le_mul h₂ (Real.sqrt_le_sqrt hW) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hcut (M) : glide γ f (χ M) μ = 2 * ∫ z, χ M z * I z := by
    rw [glide_eq hf (x₁ M) (x₂ M) (x₃ M) hμ,← cut_pairing hl hu hf.1 ha hD (x₁ M) (x₂ M) (x₃ M) (x₄ M)]
  have hbd (v : Pair → ℝ) (hv : ∀ z, v z ∈ Icc (0:ℝ) 1) : |2 * ∫ z, v z * I z| ≤ 2 * Real.sqrt w *
      Real.sqrt (productionL γ (dens μ)).toReal := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have h₁ : |∫ z, v z * I z| ≤ ∫ z, |I z| := by
      rw [← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le hi.abs (ae_of_all _ fun z => ?_)
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hv z).1]
      exact mul_le_of_le_one_left (abs_nonneg _) (hv z).2
    have := h₁.trans hIle
    simp only [R] at this
    linarith
  refine ⟨?_,fun M => ?_,?_⟩
  · have := hbd (fun _ => 1) fun _ => ⟨zero_le_one,le_rfl⟩
    simp only [one_mul] at this
    exact this
  · rw [hcut]
    exact hbd _ (x₄ M)
  · simp only [hcut]
    refine Tendsto.const_mul 2 ?_
    refine tendsto_integral_of_dominated_convergence (fun z => |I z|)
      (fun M => (x₁ M).continuous.aestronglyMeasurable.mul hi.aestronglyMeasurable) hi.abs
      (fun M => ae_of_all _ fun z => ?_) (pair_norm_pos.mono fun z hz => ?_)
    · rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (x₄ M z).1]
      exact mul_le_of_le_one_left (abs_nonneg _) (x₄ M z).2
    · have := (x₅ z (norm_pos_iff.mp hz)).mul_const (I z)
      rwa [one_mul] at this

theorem heavy_real {F : Pair → ℝ} (hF : Measurable F) (h0 : ∀ p, 0 ≤ F p) {n : ℕ} {Q : Law (n+2)}
    (hQ : SymmetricProb Q) {ε : ℝ} (hε : 0 ≤ ε) (h : heavy F Q ≤ ENNReal.ofReal ε) :
    (∫ x : Pair × State n, F x.1 * Q (join x.1 x.2) ∂(volume : Measure Pair).prod volume) ≤ ε := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => mul_nonneg (h0 _) (hQ.2.1 _))
    ((hF.comp measurable_fst).mul (hQ.1.comp join_meas)).aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal hε (le_trans (le_of_eq ?_) h)
  refine lintegral_congr fun x => ?_
  rw [ENNReal.ofReal_mul (h0 _)]

/-- The first order term has one bound. -/
theorem lead_bound (hψ : ContDiff ℝ 1 ψ) (hφ : ∀ i, IsTest (φ i)) (hβ : Graze.Grazing β) (h₁ : ContDiff ℝ ∞ X)
    (h₂ : HasCompactSupport X) (h₃ : tsupport X ⊆ offAxis) (γ : ℝ) : ∃ A, ∀ (k n : ℕ) (Q : Law (n+2)),
      SymmetricProb Q → |grazeLead γ β ψ φ X k Q| ≤ A := by
  choose A hA hAb using fun i => Graze.cutMean_bound (γ := γ) hβ (hφ i) h₁ h₂ h₃
  choose c hc using slope_bdd hψ hφ
  refine ⟨(∑ i, c i * A i)/2,fun k n Q hQ => ?_⟩
  rw [grazeLead,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_))
    (by norm_num)
  have hc0 : 0 ≤ c i := (abs_nonneg _).trans (hc i (cloud (0 : State (0+2))))
  have := norm_integral_le_of_norm_le (f := fun x : Pair × State n => slope ψ φ i (cloud (join x.1 x.2)) *
    Graze.cutMean γ β (φ i) X k x.1 * Q (join x.1 x.2)) ((join_int hQ).const_mul (c i * A i))
    (ae_of_all _ fun x => ?_)
  · rw [Real.norm_eq_abs,integral_const_mul] at this
    have e : (∫ x : Pair × State n, Q (join x.1 x.2) ∂(volume : Measure Pair).prod volume) = 1 := by
      have h₂ := integral_map (μ := (volume : Measure Pair).prod (volume : Measure (State n)))
        join_preserving.measurable.aemeasurable (f := Q) hQ.1.aestronglyMeasurable
      rw [join_preserving.map_eq] at h₂
      exact h₂.symm.trans hQ.2.2.2.1
    rwa [e,mul_one] at this
  · have h0 : 0 ≤ Q (join x.1 x.2) := hQ.2.1 _
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg h0,abs_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hc i _) (hAb i k _) (abs_nonneg _) hc0) h0

/-- The limit of the first order terms along a grazing sequence. -/
theorem lead_limit (hψ : ContDiff ℝ 1 ψ) (hφ : ∀ i, IsTest (φ i)) (hθ : 0 < θ) (hβ : Graze.Grazing β)
    (h₁ : ContDiff ℝ ∞ X) (h₂ : HasCompactSupport X) (h₃ : tsupport X ⊆ offAxis)
    (h₄ : ∀ c k l : Vel, ‖l‖ = ‖k‖ → X (c,l) = X (c,k)) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {Q : ∀ k, Law (n k + 2)} (hQ : ∀ k, Sober (maxwellian 1 u θ) C (Q k)) {R : ProbabilityMeasure Cloud}
    (h : Tendsto (fun k => cloudLaw (Q k)) atTop (𝓝 R)) :
    Tendsto (fun k => grazeLead γ β ψ φ X k (Q k)) atTop
      (𝓝 (∫ μ, fderiv ℝ ψ (means φ μ) (fun i => glide γ (φ i) X μ) ∂(R : Measure Cloud))) := by
  have he : (∫ μ, fderiv ℝ ψ (means φ μ) (fun i => glide γ (φ i) X μ) ∂(R : Measure Cloud)) =
      (∑ i, ∫ μ, slope ψ φ i μ * pairMean (swirl γ (φ i) X) μ ∂(R : Measure Cloud))/2 := by
    simp_rw [slope_sum]
    rw [integral_finsetSum _ fun i _ => ?_,Finset.sum_div]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [← integral_div]
      refine integral_congr_ae (ae_of_all _ fun μ => ?_)
      dsimp only [glide]
      ring
    · obtain ⟨hm,a,ha0,ha⟩ := swirl_facts (hφ i) h₁ h₂ h₃ γ
      obtain ⟨c,hc⟩ := slope_bdd hψ hφ i
      refine Integrable.of_bound ((((pairMean_meas hm).div_const 2).mul
        (slope_cont hψ hφ i).measurable).aestronglyMeasurable) (a/2 * c) (ae_of_all _ fun μ => ?_)
      rw [Real.norm_eq_abs,abs_mul,glide,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      exact mul_le_mul (div_le_div_of_nonneg_right (pairMean_bound ha μ) (by norm_num)) (hc μ) (abs_nonneg _)
        (by positivity)
  rw [he]
  refine Tendsto.div_const (tendsto_finsetSum _ fun i _ => ?_) 2
  obtain ⟨hm,a,ha0,ha⟩ := swirl_facts (hφ i) h₁ h₂ h₃ γ
  obtain ⟨A,hA,hAb⟩ := Graze.cutMean_bound (γ := γ) hβ (hφ i) h₁ h₂ h₃
  obtain ⟨c,hc⟩ := slope_bdd hψ hφ i
  have hcm (k) := Graze.cutMean_meas (γ := γ) hβ (hφ i) h₁.continuous.measurable k
  have hlim := pair_limit hθ hn (fun k => (hQ k).sym) (fun k => (hQ k).level.1) h (slope_cont hψ hφ i)
    ⟨c,hc⟩ hm ⟨a,ha⟩
  let F (k : ℕ) (p : Pair) : ℝ := |Graze.cutMean γ β (φ i) X k p - swirl γ (φ i) X p|
  have hFm (k) : Measurable (F k) := ((hcm k).sub hm).abs
  have hF0 : ∀ᵐ p : Pair, Tendsto (fun k => F k p) atTop (𝓝 0) := by
    filter_upwards [pair_norm_pos] with p hp
    have := ((Graze.cutMean_limit (γ := γ) hβ (hφ i) h₁ h₂ h₃ h₄ (norm_pos_iff.mp hp)).sub_const
      (swirl γ (φ i) X p)).abs
    have h₀ : |4 * divX (cutField γ (φ i) X) p - swirl γ (φ i) X p| = 0 := by simp [swirl]
    rw [h₀] at this
    exact this
  have hvan := fun {ε : ℝ} (hε : 0 < ε) => sober_vanish u hθ C hFm (fun δ hδ => ⟨A+a,by positivity,fun k p => by
    have h₁ : F k p ≤ A + a := (abs_sub _ _).trans (add_le_add (hAb k p) (ha p))
    have h₂ : 0 ≤ δ * ‖p.2‖^2 := by positivity
    linarith⟩) hF0 hε
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc (cloud (0 : State (0+2))))
  have hdiff : Tendsto (fun k => (∫ x : Pair × State (n k), slope ψ φ i (cloud (join x.1 x.2)) *
      Graze.cutMean γ β (φ i) X k x.1 * Q k (join x.1 x.2) ∂(volume : Measure Pair).prod volume) -
      ∫ x : Pair × State (n k), slope ψ φ i (cloud (join x.1 x.2)) * swirl γ (φ i) X x.1 * Q k (join x.1 x.2)
        ∂(volume : Measure Pair).prod volume) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hvan (show 0 < ε/(c+1) by positivity)] with k hk
    have hsm : Measurable (fun x : Pair × State (n k) => slope ψ φ i (cloud (join x.1 x.2))) :=
      ((slope_cont hψ hφ i).measurable.comp cloud_meas).comp join_meas
    have hj := join_int (hQ k).sym
    have hint {G : Pair → ℝ} (hG : Measurable G) {a : ℝ} (ha : ∀ p, |G p| ≤ a) :
        Integrable (fun x : Pair × State (n k) => slope ψ φ i (cloud (join x.1 x.2)) * G x.1 * Q k (join x.1 x.2))
          ((volume : Measure Pair).prod volume) :=
      hj.bdd_mul (c := c*a) (hsm.mul (hG.comp measurable_fst)).aestronglyMeasurable (ae_of_all _ fun x => by
        rw [norm_mul]
        exact mul_le_mul (hc _) (ha _) (abs_nonneg _) hc0)
    rw [Real.dist_eq,sub_zero,← integral_sub (hint (hcm k) (hAb k)) (hint hm ha)]
    have hFi : Integrable (fun x : Pair × State (n k) => F k x.1 * Q k (join x.1 x.2))
        ((volume : Measure Pair).prod volume) :=
      hj.bdd_mul (c := A+a) ((hFm k).comp measurable_fst).aestronglyMeasurable (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs,abs_abs]
        exact (abs_sub _ _).trans (add_le_add (hAb k _) (ha _)))
    have h₅ := norm_integral_le_of_norm_le (f := fun x : Pair × State (n k) => slope ψ φ i (cloud (join x.1 x.2)) *
      Graze.cutMean γ β (φ i) X k x.1 * Q k (join x.1 x.2) - slope ψ φ i (cloud (join x.1 x.2)) *
      swirl γ (φ i) X x.1 * Q k (join x.1 x.2)) (hFi.const_mul c) (ae_of_all _ fun x => ?_)
    · rw [Real.norm_eq_abs,integral_const_mul] at h₅
      have h₆ := heavy_real (hFm k) (fun p => abs_nonneg _) (hQ k).sym (by positivity) (hk (n k) (Q k) (hQ k))
      refine (h₅.trans (mul_le_mul_of_nonneg_left h₆ hc0)).trans_lt ?_
      rw [mul_div_assoc',div_lt_iff₀ (by positivity)]
      nlinarith
    · have h0 : 0 ≤ Q k (join x.1 x.2) := (hQ k).sym.2.1 _
      have hx : slope ψ φ i (cloud (join x.1 x.2)) * Graze.cutMean γ β (φ i) X k x.1 * Q k (join x.1 x.2) -
          slope ψ φ i (cloud (join x.1 x.2)) * swirl γ (φ i) X x.1 * Q k (join x.1 x.2) =
          slope ψ φ i (cloud (join x.1 x.2)) * ((Graze.cutMean γ β (φ i) X k x.1 - swirl γ (φ i) X x.1) *
            Q k (join x.1 x.2)) := by ring
      rw [hx,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg h0]
      exact mul_le_mul_of_nonneg_right (hc _) (mul_nonneg (abs_nonneg _) h0)
  have := hdiff.add hlim
  simpa using this

theorem lead_meas (hψ : ContDiff ℝ 1 ψ) (hφ : ∀ i, IsTest (φ i)) (hβ : Graze.Grazing β) (h₁ : ContDiff ℝ ∞ X)
    (γ : ℝ) (k : ℕ) {n : ℕ} {P : ℝ → Law (n+2)} (hP : Measurable (Function.uncurry P)) :
    Measurable (fun τ => grazeLead γ β ψ φ X k (P τ)) := by
  refine (Finset.measurable_sum _ fun i _ => ?_).div_const 2
  have hj : Measurable (fun x : ℝ × (Pair × State n) => join x.2.1 x.2.2) := join_meas.comp measurable_snd
  have hm : Measurable (fun x : ℝ × (Pair × State n) => slope ψ φ i (cloud (join x.2.1 x.2.2)) *
      Graze.cutMean γ β (φ i) X k x.2.1 * P x.1 (join x.2.1 x.2.2)) :=
    ((((slope_cont hψ hφ i).measurable.comp cloud_meas).comp hj).mul
      ((Graze.cutMean_meas hβ (hφ i) h₁.continuous.measurable k).comp (measurable_fst.comp measurable_snd))).mul
      (hP.comp (measurable_fst.prodMk hj))
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure Pair).prod volume)).measurable

end Kinetic.Kac
end
