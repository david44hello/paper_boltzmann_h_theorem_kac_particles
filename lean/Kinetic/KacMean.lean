module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacBlock

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac
variable {n : ℕ}

/-- The mean of a function of the center and the relative velocity over all pairs of a cloud. -/
def pairMean (G : Pair → ℝ) (μ : Cloud) : ℝ :=
  ∫ x : Vel × Vel, G ((1/2:ℝ) • (x.1 + x.2), x.1 - x.2) ∂((μ : Measure Vel).prod (μ : Measure Vel))

theorem pairMean_duo (G : Pair → ℝ) (μ : Cloud) :
    pairMean G μ = ∫ x : Vel × Vel, G (duo x.1 x.2) ∂((μ : Measure Vel).prod (μ : Measure Vel)) := rfl

def twoKernel : ProbabilityTheory.Kernel Cloud (Vel × Vel) := ProbabilityTheory.Kernel.prod selfKernel selfKernel

theorem twoKernel_eq (μ : Cloud) : twoKernel μ = (μ : Measure Vel).prod (μ : Measure Vel) :=
  ProbabilityTheory.Kernel.prod_apply _ _ _

instance : ProbabilityTheory.IsMarkovKernel twoKernel := by unfold twoKernel; infer_instance

theorem pairMean_meas {G : Pair → ℝ} (hG : Measurable G) : Measurable (pairMean G) := by
  have h := ((hG.comp duo_meas).stronglyMeasurable.integral_kernel (κ := twoKernel)).measurable
  simp only [twoKernel_eq] at h
  exact h

theorem pairMean_dens {μ : Cloud} (h : (μ : Measure Vel) ≪ volume) {G : Pair → ℝ} (hG : Measurable G) :
    pairMean G μ = ∫ p, G p * binaryDensity (dens μ) p := by
  have hm := (dens_one μ).ennreal_ofReal
  rw [pairMean_duo,Weak.binary_velocity]
  conv_lhs => rw [dens_spec h]
  have hm2 : Measurable (fun z : Vel × Vel => ENNReal.ofReal (dens μ z.1) * ENNReal.ofReal (dens μ z.2)) :=
    (hm.comp measurable_fst).mul (hm.comp measurable_snd)
  rw [densityLaw,prod_withDensity hm hm,integral_withDensity_eq_integral_toReal_smul hm2
    (ae_of_all _ fun z => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (dens_nn μ _),smul_eq_mul]
  rw [mul_comm]
  rfl

theorem pairMean_int {G : Pair → ℝ} (hG : Measurable G) {c : ℝ} (hc : ∀ p, |G p| ≤ c) (μ : Cloud) :
    Integrable (fun x : Vel × Vel => G (duo x.1 x.2)) ((μ : Measure Vel).prod (μ : Measure Vel)) :=
  Integrable.of_bound (hG.comp duo_meas).aestronglyMeasurable c (ae_of_all _ fun x => hc _)

theorem pairMean_bdd {G : Pair → ℝ} {c : ℝ} (hc : ∀ p, |G p| ≤ c) (μ : Cloud) : |pairMean G μ| ≤ c := by
  have := norm_integral_le_of_norm_le_const (μ := (μ : Measure Vel).prod (μ : Measure Vel))
    (f := fun x : Vel × Vel => G (duo x.1 x.2)) (ae_of_all _ fun x => hc _)
  rw [probReal_univ,mul_one] at this
  exact this

theorem pairMean_cont {G : Pair → ℝ} (hG : Continuous G) {c : ℝ} (hc : ∀ p, |G p| ≤ c) : Continuous (pairMean G) := by
  have h₁ : Continuous (fun μ : Cloud => μ.prod μ) :=
    ProbabilityMeasure.continuous_prod.comp (continuous_id.prodMk continuous_id)
  exact ProbabilityMeasure.continuous_iff_forall_continuous_integral.1 h₁
    (BoundedContinuousFunction.ofNormedAddCommGroup (fun x : Vel × Vel => G (duo x.1 x.2)) (hG.comp duo_cont) c fun x => hc _)

theorem pairMean_cloud {G : Pair → ℝ} (hG : Measurable G) {c : ℝ} (hc : ∀ p, |G p| ≤ c) (V : State (n+2)) :
    pairMean G (cloud V) = (∑ i, ∑ j, G (duo (V i) (V j))) / (((n+2 : ℕ) : ℝ))^2 := by
  rw [pairMean_duo,integral_prod _ (pairMean_int hG hc _)]
  have h (φ : Density) := avg_cloud φ V
  unfold avg at h
  rw [h]
  simp_rw [h (fun w => G (duo _ w))]
  rw [← Finset.sum_div,div_div,sq]

/-! ### Symmetry -/

theorem cloud_reorder (V : State (n+2)) (π : Equiv.Perm (Fin (n+2))) : cloud (V ∘ π) = cloud V := by
  refine Subtype.ext ?_
  change empirical (V ∘ π) = empirical V
  unfold empirical
  congr 1
  exact Equiv.sum_comp π (fun i => Measure.dirac (V i))

theorem perm_real {N : ℕ} {Q : Law N} (hQ : SymmetricProb Q) (π : Equiv.Perm (Fin N)) (F : State N → ℝ) :
    (∫ V, F (V ∘ π) * Q V) = ∫ V, F V * Q V := by
  have hp := perm_volume (N := N) π
  have he : MeasurableEmbedding (fun V : State N => V ∘ π) :=
    (MeasurableEquiv.piCongrLeft (fun _ : Fin N => Vel) π).symm.measurableEmbedding
  rw [← hp.integral_comp he (fun V => F V * Q V)]
  refine integral_congr_ae ?_
  filter_upwards [hQ.2.2.2.2 π] with V hV
  rw [hV]

/-- The mean over the first pair and the mean over all pairs differ by the order of one over the number. -/
theorem first_pair {Q : Law (n+2)} (hQ : SymmetricProb Q) {χ : Cloud → ℝ} (hχ : Measurable χ) {a : ℝ}
    (ha : ∀ μ, |χ μ| ≤ a) {G : Pair → ℝ} (hG : Measurable G) {c : ℝ} (hc : ∀ p, |G p| ≤ c) :
    |(∫ V, χ (cloud V) * G (duo (V 0) (V 1)) * Q V) - ∫ V, χ (cloud V) * pairMean G (cloud V) * Q V| ≤
      2*(a*c)/((n+2 : ℕ) : ℝ) := by
  let N : ℝ := ((n+2 : ℕ) : ℝ)
  have hN : 0 < N := by simp only [N]; positivity
  have ha0 : 0 ≤ a := (abs_nonneg _).trans (ha (cloud (n := 0) 0))
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc 0)
  have hF (i j : Fin (n+2)) : Measurable (fun V : State (n+2) => χ (cloud V) * G (duo (V i) (V j))) :=
    (hχ.comp cloud_meas).mul (hG.comp (duo_place i j))
  have hFb (i j : Fin (n+2)) (V : State (n+2)) : |χ (cloud V) * G (duo (V i) (V j))| ≤ a*c := by
    rw [abs_mul]; exact mul_le_mul (ha _) (hc _) (abs_nonneg _) ha0
  have hi (i j : Fin (n+2)) : Integrable (fun V => χ (cloud V) * G (duo (V i) (V j)) * Q V) :=
    hQ.2.2.1.bdd_mul (c := a*c) (hF i j).aestronglyMeasurable (ae_of_all _ (hFb i j))
  let t (i j : Fin (n+2)) := ∫ V, χ (cloud V) * G (duo (V i) (V j)) * Q V
  have ht (i j) : |t i j| ≤ a*c := by
    have h₁ := norm_integral_le_of_norm_le (μ := (volume : Measure (State (n+2))))
      (f := fun V => χ (cloud V) * G (duo (V i) (V j)) * Q V) (hQ.2.2.1.const_mul (a*c)) (ae_of_all _ fun V => by
        rw [norm_mul,Real.norm_of_nonneg (hQ.2.1 V)]
        exact mul_le_mul_of_nonneg_right (hFb i j V) (hQ.2.1 V))
    rw [integral_const_mul,hQ.2.2.2.1,mul_one] at h₁
    exact h₁
  have hoff (i j) (h : i ≠ j) : t i j = t 0 1 := by
    obtain ⟨π,h0,h1⟩ := perm_two h
    have h₁ := perm_real hQ π (fun V => χ (cloud V) * G (duo (V 0) (V 1)))
    simp only [cloud_reorder,Function.comp_apply,h0,h1] at h₁
    exact h₁
  have hs : (∫ V, χ (cloud V) * pairMean G (cloud V) * Q V) = (∑ i, ∑ j, t i j) / N^2 := by
    have e (V : State (n+2)) : χ (cloud V) * pairMean G (cloud V) * Q V =
        (∑ i, ∑ j, χ (cloud V) * G (duo (V i) (V j)) * Q V) / N^2 := by
      rw [pairMean_cloud hG hc]
      simp only [Finset.mul_sum,Finset.sum_mul,mul_div_assoc',div_mul_eq_mul_div]
      rfl
    simp_rw [e]
    rw [integral_div,integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j)]
    congr 1
    exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => hi i j
  have hrow (i) : (∑ j, t i j) = N * t 0 1 + (t i i - t 0 1) := by
    have e (j) : t i j = t 0 1 + if i = j then t i i - t 0 1 else 0 := by
      by_cases h : i = j
      · rw [if_pos h,h]; ring
      · rw [if_neg h,add_zero,hoff i j h]
    rw [Finset.sum_congr rfl fun j _ => e j,Finset.sum_add_distrib,Finset.sum_ite_eq]
    simp [N]
  have hall : (∑ i, ∑ j, t i j) = N^2 * t 0 1 + ∑ i, (t i i - t 0 1) := by
    rw [Finset.sum_congr rfl fun i _ => hrow i,Finset.sum_add_distrib]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    change N * (N * t 0 1) + _ = _
    ring
  have hd : |∑ i, (t i i - t 0 1)| ≤ N * (2*(a*c)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => (?_ : _ ≤ 2*(a*c))).trans (by simp [N]))
    have h₁ := abs_le.mp (ht i i)
    have h₂ := abs_le.mp (ht 0 1)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  change |t 0 1 - _| ≤ 2*(a*c)/N
  rw [hs,hall]
  have e : t 0 1 - (N^2 * t 0 1 + ∑ i, (t i i - t 0 1)) / N^2 = -((∑ i, (t i i - t 0 1)) / N^2) := by
    field_simp
    ring
  rw [e,abs_neg,abs_div,abs_of_pos (by positivity : 0 < N^2),div_le_div_iff₀ (by positivity) hN]
  calc |∑ i, (t i i - t 0 1)| * N ≤ N * (2*(a*c)) * N := mul_le_mul_of_nonneg_right hd hN.le
    _ = _ := by ring

theorem first_join {Q : Law (n+2)} (hQ : SymmetricProb Q) {χ : Cloud → ℝ} (hχ : Measurable χ)
    {G : Pair → ℝ} (hG : Measurable G) : (∫ q : Pair × State n, χ (cloud (join q.1 q.2)) * G q.1 * Q (join q.1 q.2)
      ∂(volume : Measure Pair).prod volume) = ∫ V, χ (cloud V) * G (duo (V 0) (V 1)) * Q V := by
  have hF : Measurable (fun V : State (n+2) => χ (cloud V) * G (duo (V 0) (V 1)) * Q V) :=
    ((hχ.comp cloud_meas).mul (hG.comp (duo_place 0 1))).mul hQ.1
  rw [← join_preserving.map_eq,integral_map join_meas.aemeasurable hF.aestronglyMeasurable]
  simp only [duo_join]

/-! ### The limit -/

section limit
variable {u : Vel} {θ C : ℝ} {n : ℕ → ℕ} {Q : ∀ k, Law (n k + 2)} {R : ProbabilityMeasure Cloud} {χ : Cloud → ℝ}

theorem law_limit (hs : ∀ k, SymmetricProb (Q k))
    (h : Tendsto (fun k => cloudLaw (Q k)) atTop (𝓝 R)) {Ψ : Cloud → ℝ} (hΨ : Continuous Ψ) {a : ℝ} (ha : ∀ μ, |Ψ μ| ≤ a) :
    Tendsto (fun k => ∫ V, Ψ (cloud V) * Q k V) atTop (𝓝 (∫ μ, Ψ μ ∂(R : Measure Cloud))) := by
  have h₁ := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h
    (BoundedContinuousFunction.ofNormedAddCommGroup Ψ hΨ a ha)
  refine h₁.congr fun k => ?_
  change ∫ μ, Ψ μ ∂(cloudLaw (Q k) : Measure Cloud) = _
  rw [cloudLaw_integral (hs k) hΨ.measurable]
  exact integral_congr_ae (ae_of_all _ fun V => mul_comm _ _)

theorem pair_limit_cont (hn : Tendsto n atTop atTop) (hs : ∀ k, SymmetricProb (Q k))
    (h : Tendsto (fun k => cloudLaw (Q k)) atTop (𝓝 R)) (hχ : Continuous χ) {a : ℝ} (ha : ∀ μ, |χ μ| ≤ a)
    {G : Pair → ℝ} (hG : Continuous G) {c : ℝ} (hc : ∀ p, |G p| ≤ c) :
    Tendsto (fun k => ∫ V, χ (cloud V) * G (duo (V 0) (V 1)) * Q k V) atTop
      (𝓝 (∫ μ, χ μ * pairMean G μ ∂(R : Measure Cloud))) := by
  have ha0 : 0 ≤ a := (abs_nonneg _).trans (ha (cloud (n := 0) 0))
  have hcont : Continuous (fun μ => χ μ * pairMean G μ) := hχ.mul (pairMean_cont hG hc)
  have h₁ := law_limit hs h hcont (a := a*c) fun μ => by
    rw [abs_mul]; exact mul_le_mul (ha _) (pairMean_bdd hc _) (abs_nonneg _) ha0
  have h₂ : Tendsto (fun k => (∫ V, χ (cloud V) * G (duo (V 0) (V 1)) * Q k V) -
      ∫ V, χ (cloud V) * pairMean G (cloud V) * Q k V) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k => first_pair (hs k) hχ.measurable ha hG.measurable hc) ?_
    refine Tendsto.const_div_atTop ?_ _
    exact tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun k => Nat.le_add_right _ _) hn)
  have h₃ := h₂.add h₁
  simpa only [sub_add_cancel,zero_add] using h₃

/-- The two-particle reference law. -/
def refPair (g : Density) : Measure Pair := volume.withDensity fun p => ENNReal.ofReal (binaryDensity g p)

/-- Few pairs lie in a small open set in the limit too. -/
theorem limit_small (hθ : 0 < θ) (hn : Tendsto n atTop atTop) (hs : ∀ k, SymmetricProb (Q k))
    (h : Tendsto (fun k => cloudLaw (Q k)) atTop (𝓝 R)) {U : Set Pair} (hU : IsOpen U) {ε : ℝ} (hε : 0 ≤ ε)
    (hsm : ∀ k, (∫⁻ q : Pair × State (n k) in U ×ˢ univ, ENNReal.ofReal (Q k (join q.1 q.2)) ∂(volume : Measure Pair).prod volume) ≤
        ENNReal.ofReal ε) :
    (∫⁻ μ, ENNReal.ofReal (pairMean (U.indicator fun _ => 1) μ) ∂(R : Measure Cloud)) ≤ ENNReal.ofReal ε := by
  have hF : IsClosed Uᶜ := hU.isClosed_compl
  let f (m : ℕ) (p : Pair) : ℝ := 1 - (hF.apprSeq m p : ℝ)
  have hfc (m) : Continuous (f m) := continuous_const.sub (NNReal.continuous_coe.comp (hF.apprSeq m).continuous)
  have hf1 (m p) : (hF.apprSeq m p : ℝ) ≤ 1 := by exact_mod_cast HasOuterApproxClosed.apprSeq_apply_le_one hF m p
  have hf0 (m p) : 0 ≤ f m p ∧ f m p ≤ 1 := ⟨by linarith [hf1 m p],by
    have : (0:ℝ) ≤ hF.apprSeq m p := NNReal.coe_nonneg _
    simp only [f]; linarith⟩
  have hfb (m p) : |f m p| ≤ 1 := abs_le.mpr ⟨by linarith [(hf0 m p).1],(hf0 m p).2⟩
  have hfU (m p) (hp : p ∉ U) : f m p = 0 := by
    simp only [f]
    rw [HasOuterApproxClosed.apprSeq_apply_eq_one hF m hp]
    simp
  let I : Pair → ℝ := U.indicator fun _ => 1
  have hIm : Measurable I := measurable_const.indicator hU.measurableSet
  have hlim (p) : Tendsto (fun m => f m p) atTop (𝓝 (I p)) := by
    have h₁ := (tendsto_pi_nhds.mp (HasOuterApproxClosed.tendsto_apprSeq hF)) p
    have h₂ := (NNReal.continuous_coe.tendsto _).comp h₁
    have h₃ := h₂.const_sub 1
    refine h₃.congr' (Eventually.of_forall fun m => rfl) |>.trans (le_of_eq ?_)
    congr 1
    by_cases hp : p ∈ U
    · simp [I,hp]
    · simp [I,hp]
  have hone (m) : (∫⁻ μ, ENNReal.ofReal (pairMean (f m) μ) ∂(R : Measure Cloud)) ≤ ENNReal.ofReal ε := by
    have hp0 (μ) : 0 ≤ pairMean (f m) μ := integral_nonneg fun x => (hf0 m _).1
    rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.of_bound (pairMean_meas (hfc m).measurable).aestronglyMeasurable 1
      (ae_of_all _ (pairMean_bdd (hfb m)))) (ae_of_all _ hp0)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hl := pair_limit_cont hn hs h (χ := fun _ => 1) continuous_const (a := 1) (by simp) (hfc m) (hfb m)
    simp only [one_mul] at hl
    refine le_of_tendsto hl (Eventually.of_forall fun k => ?_)
    have e := first_join (hs k) (χ := fun _ => 1) measurable_const (hfc m).measurable
    simp only [one_mul] at e
    rw [← e]
    have hq0 (q : Pair × State (n k)) : 0 ≤ f m q.1 * Q k (join q.1 q.2) := mul_nonneg (hf0 m _).1 ((hs k).2.1 _)
    have hqm : Measurable (fun q : Pair × State (n k) => f m q.1 * Q k (join q.1 q.2)) :=
      ((hfc m).measurable.comp measurable_fst).mul ((hs k).1.comp join_meas)
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hq0) hqm.aestronglyMeasurable]
    refine ENNReal.toReal_le_of_le_ofReal hε (le_trans ?_ (hsm k))
    rw [← lintegral_indicator (hU.measurableSet.prod MeasurableSet.univ)]
    refine lintegral_mono fun q => ?_
    by_cases hp : q.1 ∈ U
    · rw [indicator_of_mem (show q ∈ U ×ˢ univ from ⟨hp,mem_univ _⟩)]
      exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left ((hs k).2.1 _) (hf0 m _).2)
    · rw [hfU m _ hp,zero_mul,ENNReal.ofReal_zero]; exact bot_le
  have hpt (μ : Cloud) : Tendsto (fun m => ENNReal.ofReal (pairMean (f m) μ)) atTop (𝓝 (ENNReal.ofReal (pairMean I μ))) := by
    refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
    exact tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun m => ((hfc m).measurable.comp duo_meas).aestronglyMeasurable) (integrable_const _)
      (fun m => ae_of_all _ fun x => hfb m _) (ae_of_all _ fun x => hlim _)
  calc (∫⁻ μ, ENNReal.ofReal (pairMean I μ) ∂(R : Measure Cloud))
      = ∫⁻ μ, liminf (fun m => ENNReal.ofReal (pairMean (f m) μ)) atTop ∂(R : Measure Cloud) :=
        lintegral_congr fun μ => (hpt μ).liminf_eq.symm
    _ ≤ liminf (fun m => ∫⁻ μ, ENNReal.ofReal (pairMean (f m) μ) ∂(R : Measure Cloud)) atTop :=
        lintegral_liminf_le fun m => (pairMean_meas (hfc m).measurable).ennreal_ofReal
    _ ≤ liminf (fun _ : ℕ => ENNReal.ofReal ε) atTop := liminf_le_liminf (Eventually.of_forall hone)
    _ = _ := liminf_const _

theorem small_real {n : ℕ} {Q : Law (n+2)} (hQ : SymmetricProb Q) {A : Set Pair} (hA : MeasurableSet A) {ε : ℝ} (hε : 0 ≤ ε)
    (h : (∫⁻ q : Pair × State n in A ×ˢ univ, ENNReal.ofReal (Q (join q.1 q.2)) ∂(volume : Measure Pair).prod volume) ≤
      ENNReal.ofReal ε) : (∫ V, A.indicator (fun _ => (1:ℝ)) (duo (V 0) (V 1)) * Q V) ≤ ε := by
  let I : Pair → ℝ := A.indicator fun _ => 1
  have hIm : Measurable I := measurable_const.indicator hA
  have hI0 (p) : 0 ≤ I p := indicator_nonneg (fun _ _ => zero_le_one) p
  rw [lawOf_real hQ (F := fun V => I (duo (V 0) (V 1))) (hIm.comp (duo_place 0 1)) (fun V => hI0 _),
    pair_join hQ.1 (F := fun p => ENNReal.ofReal (I p)) hIm.ennreal_ofReal]
  refine ENNReal.toReal_le_of_le_ofReal hε (le_trans (le_of_eq ?_) h)
  rw [← lintegral_indicator (hA.prod MeasurableSet.univ)]
  refine lintegral_congr fun q => ?_
  by_cases hp : q.1 ∈ A
  · rw [indicator_of_mem (show q ∈ A ×ˢ univ from ⟨hp,mem_univ _⟩),show I q.1 = 1 from indicator_of_mem hp _]
    simp
  · rw [indicator_of_notMem (show q ∉ A ×ˢ univ from fun h' => hp h'.1),show I q.1 = 0 from indicator_of_notMem hp _]
    simp

theorem refPair_prob (u : Vel) {θ : ℝ} (hθ : 0 < θ) : IsProbabilityMeasure (refPair (maxwellian 1 u θ)) := by
  obtain ⟨hg,hg1,hgp⟩ := maxwell_state u hθ
  constructor
  rw [refPair,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  have hgone : (∫⁻ v, ENNReal.ofReal (maxwellian 1 u θ v)) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hg.2.2.1 (ae_of_all _ fun v => (hgp v).le)]
    change ENNReal.ofReal (mass _) = 1
    rw [hg1,ENNReal.ofReal_one]
  have := spot_product hg.1 (fun v => (hgp v).le) hgone (h := fun _ => 1) measurable_const 2
  simp only [Finset.prod_const_one,one_mul,show 2/2 = 1 by norm_num,pow_one] at this
  rw [← this,← ofReal_integral_eq_lintegral_ofReal (tensor_law (N := 2) hg hg1).1
    (ae_of_all _ fun V => (tensor_gt hgp V).le),(tensor_law (N := 2) hg hg1).2,ENNReal.ofReal_one]

/-- A bounded function of the pair is close to a continuous one outside a small open set. -/
theorem pair_approx (u : Vel) (hθ : 0 < θ) {G : Pair → ℝ} (hG : Measurable G) {c : ℝ} (hc : ∀ p, |G p| ≤ c)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) : ∃ (H : Pair → ℝ) (U : Set Pair), Continuous H ∧ (∀ p, |H p| ≤ c) ∧ IsOpen U ∧
      (∫⁻ p in U, ENNReal.ofReal (binaryDensity (maxwellian 1 u θ) p)) ≤ ENNReal.ofReal η ∧
      ∀ p, |G p - H p| ≤ ε + 2*c * U.indicator (fun _ => 1) p := by
  have := refPair_prob u hθ
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc 0)
  obtain ⟨w,hw,hwi⟩ := (Integrable.of_bound (μ := refPair (maxwellian 1 u θ)) hG.aestronglyMeasurable c
    (ae_of_all _ hc)).exists_boundedContinuous_integral_sub_le (show 0 < ε*(η/2) by positivity)
  let H (p : Pair) := max (-c) (min c (w p))
  have hHc : Continuous H := continuous_const.max (continuous_const.min w.continuous)
  have hHb (p) : |H p| ≤ c := abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
  have hnear (p) : |G p - H p| ≤ |G p - w p| := by
    have hg := abs_le.mp (hc p)
    simp only [H]
    rcases le_total (w p) c with h₁ | h₁
    · rw [min_eq_right h₁]
      rcases le_total (-c) (w p) with h₂ | h₂
      · rw [max_eq_right h₂]
      · rw [max_eq_left h₂,abs_of_nonneg (by linarith),abs_of_nonneg (by linarith)]; linarith
    · rw [min_eq_left h₁,max_eq_right (by linarith),abs_of_nonpos (by linarith),abs_of_nonpos (by linarith)]; linarith
  let A := {p | ε ≤ |G p - H p|}
  have hd : Integrable (fun p => |G p - w p|) (refPair (maxwellian 1 u θ)) :=
    ((Integrable.of_bound hG.aestronglyMeasurable c (ae_of_all _ hc)).sub hwi).abs
  have hA : refPair (maxwellian 1 u θ) A < ENNReal.ofReal η := by
    have h₁ := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun p => abs_nonneg _) hd ε
    have h₂ : (refPair (maxwellian 1 u θ)).real {p | ε ≤ |G p - w p|} ≤ η/2 :=
      le_of_mul_le_mul_left (h₁.trans hw) hε
    have hsub : A ⊆ {p | ε ≤ |G p - w p|} := fun p (hp : ε ≤ |G p - H p|) => hp.trans (hnear p)
    refine lt_of_le_of_lt (measure_mono hsub) ?_
    rw [← ENNReal.ofReal_toReal (measure_ne_top (refPair (maxwellian 1 u θ)) {p | ε ≤ |G p - w p|})]
    exact (ENNReal.ofReal_lt_ofReal_iff hη).mpr (lt_of_le_of_lt h₂ (by linarith))
  obtain ⟨U,hAU,hU,hUη⟩ := A.exists_isOpen_lt_of_lt _ hA
  refine ⟨H,U,hHc,hHb,hU,?_,fun p => ?_⟩
  · rw [← withDensity_apply _ hU.measurableSet]
    exact hUη.le
  · by_cases hp : p ∈ U
    · rw [indicator_of_mem hp,mul_one]
      have h₁ := abs_le.mp (hc p)
      have h₂ := abs_le.mp (hHb p)
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    · rw [indicator_of_notMem hp,mul_zero,add_zero]
      exact (not_le.mp fun h => hp (hAU h)).le

/-- The limit of the means over the first pair, for bounded measurable functions of the pair. -/
theorem pair_limit {u : Vel} {θ : ℝ} (hθ : 0 < θ) {C : ℝ} {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {Q : ∀ k, Law (n k + 2)} (hs : ∀ k, SymmetricProb (Q k))
    (hr : ∀ k, relativeN (Q k) (maxwellian 1 u θ) ≤ ENNReal.ofReal C)
    {R : ProbabilityMeasure Cloud} (h : Tendsto (fun k => cloudLaw (Q k)) atTop (𝓝 R))
    {χ : Cloud → ℝ} (hχ : Continuous χ) (hχb : ∃ c, ∀ μ, |χ μ| ≤ c)
    {G : Pair → ℝ} (hG : Measurable G) (hGb : ∃ c, ∀ p, |G p| ≤ c) :
    Tendsto (fun k => ∫ q : Pair × State (n k), χ (cloud (join q.1 q.2)) * G q.1 * Q k (join q.1 q.2)
      ∂(volume : Measure Pair).prod volume) atTop
      (𝓝 (∫ μ, χ μ * pairMean G μ ∂(R : Measure Cloud))) := by
  obtain ⟨a,ha⟩ := hχb
  obtain ⟨c,hc⟩ := hGb
  have ha0 : 0 ≤ a := (abs_nonneg _).trans (ha (cloud (n := 0) 0))
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc 0)
  simp_rw [first_join (hs _) hχ.measurable hG]
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  let e := ε/(4*((a+1)*(1+2*c)))
  have he : 0 < e := by positivity
  have hea : a*(e+2*c*e) ≤ ε/4 := by
    have h₁ : (a+1)*(e+2*c*e) = ε/4 := by simp only [e]; field_simp
    nlinarith [mul_nonneg hc0 he.le]
  obtain ⟨η,hη,hsm⟩ := pair_small (u := u) hθ C he
  obtain ⟨H,U,hHc,hHb,hU,hUη,hGH⟩ := pair_approx u hθ hG hc he hη
  let I : Pair → ℝ := U.indicator fun _ => 1
  have hIm : Measurable I := measurable_const.indicator hU.measurableSet
  have hI1 (p) : |I p| ≤ 1 := by
    by_cases hp : p ∈ U
    · rw [show I p = 1 from indicator_of_mem hp _,abs_one]
    · rw [show I p = 0 from indicator_of_notMem hp _,abs_zero]; exact zero_le_one
  have hk (k) := small_real (hs k) hU.measurableSet he.le (hsm _ (Q k) (hs k) (hr k) U hU.measurableSet hUη)
  have hR : (∫ μ, pairMean I μ ∂(R : Measure Cloud)) ≤ e := by
    have h₁ := limit_small hθ hn hs h hU he.le fun k => hsm _ (Q k) (hs k) (hr k) U hU.measurableSet hUη
    rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.of_bound (pairMean_meas hIm).aestronglyMeasurable 1
      (ae_of_all _ (pairMean_bdd hI1))) (ae_of_all _ fun μ => integral_nonneg fun x => indicator_nonneg (fun _ _ => zero_le_one) _)] at h₁
    exact (ENNReal.ofReal_le_ofReal_iff he.le).mp h₁
  have bq (k) {F : Pair → ℝ} (hF : Measurable F) {d : ℝ} (hd : ∀ p, |F p| ≤ d) :
      Integrable (fun V => χ (cloud V) * F (duo (V 0) (V 1)) * Q k V) :=
    (hs k).2.2.1.bdd_mul (c := a*d) (((hχ.measurable.comp cloud_meas).mul (hF.comp (duo_place 0 1))).aestronglyMeasurable)
      (ae_of_all _ fun V => by rw [norm_mul]; exact mul_le_mul (ha _) (hd _) (abs_nonneg _) ha0)
  have hE (k) : |(∫ V, χ (cloud V) * G (duo (V 0) (V 1)) * Q k V) -
      ∫ V, χ (cloud V) * H (duo (V 0) (V 1)) * Q k V| ≤ ε/4 := by
    rw [← integral_sub (bq k hG hc) (bq k hHc.measurable hHb)]
    have iI : Integrable (fun V => I (duo (V 0) (V 1)) * Q k V) :=
      (hs k).2.2.1.bdd_mul (c := 1) (hIm.comp (duo_place 0 1)).aestronglyMeasurable (ae_of_all _ fun V => hI1 _)
    have hb := norm_integral_le_of_norm_le (μ := (volume : Measure (State (n k + 2))))
      (f := fun V => χ (cloud V) * G (duo (V 0) (V 1)) * Q k V - χ (cloud V) * H (duo (V 0) (V 1)) * Q k V)
      (g := fun V => a*e * Q k V + a*(2*c) * (I (duo (V 0) (V 1)) * Q k V))
      (((hs k).2.2.1.const_mul _).add (iI.const_mul _)) (ae_of_all _ fun V => by
        rw [show χ (cloud V) * G (duo (V 0) (V 1)) * Q k V - χ (cloud V) * H (duo (V 0) (V 1)) * Q k V =
          χ (cloud V) * (G (duo (V 0) (V 1)) - H (duo (V 0) (V 1))) * Q k V by ring,norm_mul,norm_mul,
          Real.norm_of_nonneg ((hs k).2.1 V)]
        have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul (ha (cloud V)) (hGH (duo (V 0) (V 1))) (abs_nonneg _) ha0) ((hs k).2.1 V)
        refine h₁.trans (le_of_eq ?_)
        change a * (e + 2*c * I _) * Q k V = _
        ring)
    refine hb.trans ?_
    rw [integral_add ((hs k).2.2.1.const_mul _) (iI.const_mul _),integral_const_mul,integral_const_mul,(hs k).2.2.2.1]
    have := mul_le_mul_of_nonneg_left (hk k) (show 0 ≤ a*(2*c) by positivity)
    calc a*e*1 + a*(2*c) * ∫ V, I (duo (V 0) (V 1)) * Q k V ≤ a*e*1 + a*(2*c)*e := add_le_add le_rfl this
      _ = a*(e+2*c*e) := by ring
      _ ≤ _ := hea
  have bR {F : Pair → ℝ} (hF : Measurable F) {d : ℝ} (hd : ∀ p, |F p| ≤ d) :
      Integrable (fun μ => χ μ * pairMean F μ) (R : Measure Cloud) :=
    Integrable.of_bound ((hχ.measurable.mul (pairMean_meas hF)).aestronglyMeasurable) (a*d) (ae_of_all _ fun μ => by
      rw [norm_mul]; exact mul_le_mul (ha _) (pairMean_bdd hd _) (abs_nonneg _) ha0)
  have hL : |(∫ μ, χ μ * pairMean G μ ∂(R : Measure Cloud)) - ∫ μ, χ μ * pairMean H μ ∂(R : Measure Cloud)| ≤ ε/4 := by
    rw [← integral_sub (bR hG hc) (bR hHc.measurable hHb)]
    have iI : Integrable (pairMean I) (R : Measure Cloud) :=
      Integrable.of_bound (pairMean_meas hIm).aestronglyMeasurable 1 (ae_of_all _ (pairMean_bdd hI1))
    have hpt (μ : Cloud) : |pairMean G μ - pairMean H μ| ≤ e + 2*c * pairMean I μ := by
      rw [pairMean_duo,pairMean_duo,← integral_sub (pairMean_int hG hc μ) (pairMean_int hHc.measurable hHb μ)]
      have := norm_integral_le_of_norm_le (μ := (μ : Measure Vel).prod (μ : Measure Vel))
        (f := fun x : Vel × Vel => G (duo x.1 x.2) - H (duo x.1 x.2)) (g := fun x => e + 2*c * I (duo x.1 x.2))
        ((integrable_const _).add ((pairMean_int hIm hI1 μ).const_mul _)) (ae_of_all _ fun x => hGH _)
      rw [integral_add (integrable_const _) ((pairMean_int hIm hI1 μ).const_mul _),integral_const_mul] at this
      simpa [pairMean_duo] using this
    have hb := norm_integral_le_of_norm_le (μ := (R : Measure Cloud))
      (f := fun μ => χ μ * pairMean G μ - χ μ * pairMean H μ) (g := fun μ => a*e + a*(2*c) * pairMean I μ)
      ((integrable_const _).add (iI.const_mul _)) (ae_of_all _ fun μ => by
        rw [← mul_sub,norm_mul]
        refine (mul_le_mul (ha μ) (hpt μ) (abs_nonneg _) ha0).trans (le_of_eq (by ring)))
    refine hb.trans ?_
    rw [integral_add (integrable_const _) (iI.const_mul _),integral_const_mul (a*(2*c)) (pairMean I)]
    have := mul_le_mul_of_nonneg_left hR (show 0 ≤ a*(2*c) by positivity)
    simp only [integral_const,probReal_univ,one_smul]
    calc a*e + a*(2*c) * ∫ μ, pairMean I μ ∂(R : Measure Cloud) ≤ a*e + a*(2*c)*e := add_le_add le_rfl this
      _ = a*(e+2*c*e) := by ring
      _ ≤ _ := hea
  obtain ⟨K,hK⟩ := Metric.tendsto_atTop.mp (pair_limit_cont hn hs h hχ ha hHc hHb) (ε/4) (by positivity)
  refine ⟨K,fun k hk' => ?_⟩
  have h₁ := hK k hk'
  rw [Real.dist_eq] at h₁ ⊢
  have h₂ := abs_le.mp (hE k)
  have h₃ := abs_le.mp hL
  have h₄ := abs_lt.mp h₁
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

end limit

end Kinetic.Kac
end
