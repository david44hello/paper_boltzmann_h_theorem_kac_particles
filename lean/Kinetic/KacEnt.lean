module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacMean

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac
variable {n : ℕ}

/-! ### A countable family of continuous functions with compact support -/

theorem uniform_bumps : ∃ χ : ℕ → Density, (∀ j, Continuous (χ j) ∧ HasCompactSupport (χ j)) ∧
    ∀ φ : Density, Continuous φ → HasCompactSupport φ → ∀ ε > 0, ∃ j, ∀ v, |χ j v - φ v| ≤ ε := by
  let S (N : ℕ) : Set C(Vel, ℝ) := {f | HasCompactSupport f ∧ ∀ v, (N:ℝ) < ‖v‖ → f v = 0}
  have h0 (N) : (S N).Nonempty := ⟨0,HasCompactSupport.zero,fun v _ => rfl⟩
  have hd (N) : ∃ u : ℕ → S N, DenseRange u := by
    have := (h0 N).to_subtype
    exact TopologicalSpace.exists_dense_seq (S N)
  choose u hu using hd
  refine ⟨fun j => (u j.unpair.1 j.unpair.2 : C(Vel, ℝ)),fun j => ⟨(u _ _).1.continuous,(u _ _).2.1⟩,
    fun φ hφ hφc ε hε => ?_⟩
  obtain ⟨R,hR⟩ := hφc.isCompact.isBounded.exists_norm_le
  obtain ⟨N,hN⟩ := exists_nat_ge R
  let f : S N := ⟨⟨φ,hφ⟩,hφc,fun v hv => by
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

def bumps : ℕ → Density := Classical.choose uniform_bumps
theorem bumps_cont (j : ℕ) : Continuous (bumps j) := ((Classical.choose_spec uniform_bumps).1 j).1
theorem bumps_bdd (j : ℕ) : ∃ C, ∀ v, |bumps j v| ≤ C :=
  ((Classical.choose_spec uniform_bumps).1 j).2.exists_bound_of_continuous (bumps_cont j)
theorem bumps_near {φ : Density} (hφ : Continuous φ) (hc : HasCompactSupport φ) {ε : ℝ} (hε : 0 < ε) :
    ∃ j, ∀ v, |bumps j v - φ v| ≤ ε := (Classical.choose_spec uniform_bumps).2 φ hφ hc ε hε

/-! ### The dual form of the relative entropy -/

/-- The dual functional of the relative entropy. -/
def gain (g φ : Density) (μ : Cloud) : ℝ := avg φ μ - ∫ v, (Real.exp (φ v) - 1) * g v

/-- The relative entropy of a cloud, as a supremum. -/
def rough (g : Density) (μ : Cloud) : ℝ≥0∞ := ⨆ j, ENNReal.ofReal (gain g (bumps j) μ)

theorem gain_cont (g : Density) (j : ℕ) : Continuous (gain g (bumps j)) := by
  obtain ⟨C,hC⟩ := bumps_bdd j
  exact (avg_continuous (bumps_cont j) hC).sub continuous_const

theorem rough_meas (g : Density) : Measurable (rough g) :=
  Measurable.iSup fun j => (gain_cont g j).measurable.ennreal_ofReal

/-- The largest of the first dual functionals and zero. -/
def topGain (g : Density) (m : ℕ) (μ : Cloud) : ℝ :=
  max 0 ((Finset.range (m+1)).sup' ⟨0,by simp⟩ fun j => gain g (bumps j) μ)

theorem exp_int {g : Density} (hg : Integrable g) {φ : Density} (hφ : Measurable φ) {c : ℝ} (hc : ∀ v, |φ v| ≤ c) :
    Integrable (fun v => (Real.exp (φ v) - 1) * g v) :=
  hg.bdd_mul (c := Real.exp c + 1) ((hφ.exp.sub_const 1).aestronglyMeasurable) (ae_of_all _ fun x => by
    have h₁ := Real.exp_le_exp.mpr (abs_le.mp (hc x)).2
    have h₂ := Real.exp_pos (φ x)
    exact abs_le.mpr ⟨by linarith [Real.exp_pos c],by linarith⟩)

section particles
variable {g : Density} (hg : Admissible g) (h1 : mass g = 1) (hp : ∀ v, 0 < g v)
include hg h1 hp

/-- The exponential moment of the sum over all particles is at most one. -/
theorem sum_moment {φ : Density} (hφ : Measurable φ) {c : ℝ} (hc : ∀ v, |φ v| ≤ c) (N : ℕ) :
    Integrable (fun V : State N => Real.exp (∑ i, (φ (V i) - ∫ v, (Real.exp (φ v) - 1) * g v)) * tensor g N V) ∧
    (∫ V : State N, Real.exp (∑ i, (φ (V i) - ∫ v, (Real.exp (φ v) - 1) * g v)) * tensor g N V) ≤ 1 := by
  let a := ∫ v, (Real.exp (φ v) - 1) * g v
  have he (V : State N) : Real.exp (∑ i, (φ (V i) - a)) * tensor g N V =
      ∏ i, (Real.exp (φ (V i) - a) * g (V i)) := by
    rw [Real.exp_sum,tensor,← Finset.prod_mul_distrib]
  have hi : Integrable (fun v => Real.exp (φ v - a) * g v) :=
    hg.2.2.1.bdd_mul (c := Real.exp (c - a)) ((hφ.sub_const a).exp.aestronglyMeasurable) (ae_of_all _ fun v => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hc v)).2]))
  have hi2 : Integrable (fun v => Real.exp (φ v) * g v) :=
    hg.2.2.1.bdd_mul (c := Real.exp c) (hφ.exp.aestronglyMeasurable) (ae_of_all _ fun v => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (abs_le.mp (hc v)).2)
  have hone : (∫ v, Real.exp (φ v - a) * g v) ≤ 1 := by
    have h₁ : (∫ v, Real.exp (φ v - a) * g v) = Real.exp (-a) * ∫ v, Real.exp (φ v) * g v := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun v => ?_)
      change Real.exp (φ v - a) * g v = Real.exp (-a) * (Real.exp (φ v) * g v)
      rw [sub_eq_neg_add,Real.exp_add]; ring
    have h₂ : (∫ v, Real.exp (φ v) * g v) = 1 + a := by
      have : a = (∫ v, Real.exp (φ v) * g v) - ∫ v, g v := by
        rw [← integral_sub hi2 hg.2.2.1]
        exact integral_congr_ae (ae_of_all _ fun v => by ring)
      rw [this]
      change _ = 1 + (_ - mass g)
      rw [h1]; ring
    rw [h₁,h₂,← le_div_iff₀' (Real.exp_pos _),Real.exp_neg,div_inv_eq_mul,one_mul,add_comm]
    exact Real.add_one_le_exp a
  have h0 : 0 ≤ ∫ v, Real.exp (φ v - a) * g v := integral_nonneg fun v => mul_nonneg (Real.exp_pos _).le (hp v).le
  constructor
  · refine Integrable.congr ?_ (ae_of_all _ fun V => (he V).symm)
    exact Integrable.fintype_prod (fun _ => hi)
  · change (∫ V : State N, Real.exp (∑ i, (φ (V i) - a)) * tensor g N V) ≤ 1
    rw [integral_congr_ae (ae_of_all _ he)]
    have := integral_fintype_prod_volume_eq_prod (𝕜 := ℝ) (fun _ : Fin N => fun v => Real.exp (φ v - a) * g v)
    rw [this]
    rw [Finset.prod_const]
    exact pow_le_one₀ h0 hone

omit hg h1 hp in
/-- The largest of the first dual functionals and zero. -/
theorem top_facts (m : ℕ) : Continuous (topGain g m) ∧ (∀ μ, 0 ≤ topGain g m μ) ∧ (∃ d, ∀ μ, topGain g m μ ≤ d) ∧
    (∀ μ, topGain g m μ = 0 ∨ ∃ j ∈ Finset.range (m+1), topGain g m μ = gain g (bumps j) μ) ∧
    ∀ j ∈ Finset.range (m+1), ∀ μ, gain g (bumps j) μ ≤ topGain g m μ := by
  have hne : (Finset.range (m+1)).Nonempty := ⟨0,by simp⟩
  choose d hd using bumps_bdd
  refine ⟨continuous_const.max (Continuous.finset_sup'_apply hne fun j _ => gain_cont g j),
    fun μ => le_max_left _ _,⟨∑ j ∈ Finset.range (m+1), (|d j| + |∫ v, (Real.exp (bumps j v) - 1) * g v|),fun μ => ?_⟩,
    fun μ => ?_,fun j hj μ => (Finset.le_sup' (fun j => gain g (bumps j) μ) hj).trans (le_max_right _ _)⟩
  · refine max_le (Finset.sum_nonneg fun j _ => by positivity) (Finset.sup'_le _ _ fun j hj => ?_)
    refine le_trans ?_ (Finset.single_le_sum (f := fun j => |d j| + |∫ v, (Real.exp (bumps j v) - 1) * g v|)
      (fun j _ => by positivity) hj)
    have h₁ : avg (bumps j) μ ≤ |d j| := by
      have := norm_integral_le_of_norm_le_const (μ := (μ : Measure Vel)) (f := bumps j) (ae_of_all _ (hd j))
      rw [probReal_univ,mul_one] at this
      exact (le_abs_self _).trans (this.trans (le_abs_self _))
    have h₂ := neg_abs_le (∫ v, (Real.exp (bumps j v) - 1) * g v)
    unfold gain
    linarith
  · obtain ⟨j,hj,he⟩ := Finset.exists_mem_eq_sup' hne (fun j => gain g (bumps j) μ)
    unfold topGain
    rcases le_total ((Finset.range (m+1)).sup' ⟨0,by simp⟩ fun j => gain g (bumps j) μ) 0 with h | h
    · exact Or.inl (max_eq_left h)
    · exact Or.inr ⟨j,hj,(max_eq_right h).trans he⟩

/-- The largest of finitely many dual functionals, tested with the particles. -/
theorem max_entropy {Q : Law (n+2)} (hQ : SymmetricProb Q) (m : ℕ) :
    ENNReal.ofReal (∫ V, topGain g m (cloud V) * Q V) ≤
      relativeN Q g + ENNReal.ofReal ((m+1)/((n+2 : ℕ) : ℝ)) := by
  by_cases htop : relativeN Q g = ⊤
  · rw [htop]; simp
  let N : ℝ := ((n+2 : ℕ) : ℝ)
  have hN : 0 < N := by simp only [N]; positivity
  let C := (relativeN Q g).toReal
  have hC : 0 ≤ C := ENNReal.toReal_nonneg
  have hr : relativeN Q g = ENNReal.ofReal C := (ENNReal.ofReal_toReal htop).symm
  have htot := total_relative (g := g) (Nat.succ_pos _) hC hr.le
  obtain ⟨hYc,hY0,⟨d,hYd⟩,hYe,_⟩ := top_facts (g := g) m
  let Φ (V : State (n+2)) : ℝ := N * topGain g m (cloud V)
  have hΦm : Measurable Φ := (hYc.measurable.comp cloud_meas).const_mul N
  have hΦb (V) : |Φ V| ≤ N*d := by
    rw [abs_of_nonneg (mul_nonneg hN.le (hY0 _))]
    exact mul_le_mul_of_nonneg_left (hYd _) hN.le
  let E (j : ℕ) (V : State (n+2)) := Real.exp (∑ i, (bumps j (V i) - ∫ v, (Real.exp (bumps j v) - 1) * g v)) * tensor g (n+2) V
  have hE (j) : Integrable (E j) ∧ (∫ V, E j V) ≤ 1 := by
    obtain ⟨c,hc⟩ := bumps_bdd j
    exact sum_moment hg h1 hp (bumps_cont j).measurable hc (n+2)
  have hsum (j : ℕ) (V : State (n+2)) : N * gain g (bumps j) (cloud V) =
      ∑ i, (bumps j (V i) - ∫ v, (Real.exp (bumps j v) - 1) * g v) := by
    rw [gain,avg_cloud,mul_sub,mul_div_cancel₀ _ hN.ne',Finset.sum_sub_distrib]
    simp [N]
  have hG0 (V : State (n+2)) : 0 ≤ tensor g (n+2) V := (tensor_gt hp V).le
  have hpt (V) : (Real.exp (Φ V) - 1) * tensor g (n+2) V ≤ ∑ j ∈ Finset.range (m+1), E j V := by
    have hEn (j) : 0 ≤ E j V := mul_nonneg (Real.exp_pos _).le (hG0 V)
    rcases hYe (cloud V) with h | ⟨j,hj,h⟩
    · simp only [Φ,h,mul_zero,Real.exp_zero,sub_self,zero_mul]
      exact Finset.sum_nonneg fun j _ => hEn j
    · refine le_trans ?_ (Finset.single_le_sum (fun j _ => hEn j) hj)
      refine mul_le_mul_of_nonneg_right ?_ (hG0 V)
      simp only [Φ,h,hsum]
      linarith
  obtain ⟨iG,mG⟩ := tensor_law (N := n+2) hg h1
  have hmain := gibbs hQ.2.2.1 iG hQ.1 (tensor_measurable hg.1) hQ.2.1 (tensor_gt hp) (by positivity) htot hΦm hΦb
  have hexp : (∫ V, (Real.exp (Φ V) - 1) * tensor g (n+2) V) ≤ m+1 := by
    refine (integral_mono_of_nonneg (ae_of_all _ fun V => mul_nonneg ?_ (hG0 V))
      (integrable_finsetSum _ fun j _ => (hE j).1) (ae_of_all _ hpt)).trans ?_
    · have := Real.one_le_exp (mul_nonneg hN.le (hY0 (cloud V)))
      change 0 ≤ Real.exp (N * topGain g m (cloud V)) - 1
      linarith
    · rw [integral_finsetSum _ fun j _ => (hE j).1]
      refine (Finset.sum_le_sum fun j _ => (hE j).2).trans (le_of_eq ?_)
      simp
  have hlast : (∫ V, topGain g m (cloud V) * Q V) ≤ C + (m+1)/N := by
    have e : (∫ V, Φ V * Q V) = N * ∫ V, topGain g m (cloud V) * Q V := by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun V => mul_assoc _ _ _)
    rw [e] at hmain
    have h₁ : N * (∫ V, topGain g m (cloud V) * Q V) ≤ N * (C + (m+1)/N) := by
      have : N * (C + (m+1)/N) = C*N + (m+1) := by field_simp
      rw [this]
      exact hmain.trans (add_le_add le_rfl hexp)
    exact le_of_mul_le_mul_left h₁ hN
  rw [hr,← ENNReal.ofReal_add hC (by positivity)]
  exact ENNReal.ofReal_le_ofReal hlast

end particles

theorem top_sup (g : Density) (μ : Cloud) : (⨆ m, ENNReal.ofReal (topGain g m μ)) = rough g μ := by
  refine le_antisymm (iSup_le fun m => ?_) (iSup_le fun j => ?_)
  · rcases (top_facts (g := g) m).2.2.2.1 μ with h | ⟨j,_,h⟩
    · rw [h,ENNReal.ofReal_zero]; exact bot_le
    · rw [h]; exact le_iSup (fun j => ENNReal.ofReal (gain g (bumps j) μ)) j
  · exact le_iSup_of_le j (ENNReal.ofReal_le_ofReal ((top_facts (g := g) j).2.2.2.2 j (by simp) μ))

theorem top_mono (g : Density) (μ : Cloud) : Monotone fun m => ENNReal.ofReal (topGain g m μ) := by
  intro m m' h
  refine ENNReal.ofReal_le_ofReal ?_
  rcases (top_facts (g := g) m).2.2.2.1 μ with e | ⟨j,hj,e⟩
  · rw [e]; exact (top_facts (g := g) m').2.1 μ
  · rw [e]
    exact (top_facts (g := g) m').2.2.2.2 j (Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)) μ

/-- Proposition 10.1(a) for the dual form of the relative entropy. -/
theorem entropy_lower_dual {u : Vel} {θ : ℝ} (hθ : 0 < θ) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {Q : ∀ k, Law (n k + 2)} (hs : ∀ k, SymmetricProb (Q k)) {R : ProbabilityMeasure Cloud}
    (h : Tendsto (fun k => cloudLaw (Q k)) atTop (𝓝 R)) :
    (∫⁻ μ, rough (maxwellian 1 u θ) μ ∂(R : Measure Cloud)) ≤ liminf (fun k => relativeN (Q k) (maxwellian 1 u θ)) atTop := by
  let g := maxwellian 1 u θ
  obtain ⟨hg,h1,hp⟩ := maxwell_state u hθ
  have hm (m : ℕ) : (∫⁻ μ, ENNReal.ofReal (topGain g m μ) ∂(R : Measure Cloud)) ≤
      liminf (fun k => relativeN (Q k) g) atTop := by
    obtain ⟨hYc,hY0,⟨d,hYd⟩,_,_⟩ := top_facts (g := g) m
    have hb (μ) : |topGain g m μ| ≤ d := by rw [abs_of_nonneg (hY0 μ)]; exact hYd μ
    rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.of_bound hYc.aestronglyMeasurable d (ae_of_all _ hb)) (ae_of_all _ hY0)]
    have hl := (ENNReal.continuous_ofReal.tendsto _).comp (law_limit hs h hYc hb)
    have hz : Tendsto (fun k => ENNReal.ofReal ((m+1)/((n k+2 : ℕ) : ℝ))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      refine (ENNReal.continuous_ofReal.tendsto _).comp (Tendsto.const_div_atTop ?_ _)
      exact tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun k => Nat.le_add_right _ _) hn)
    calc _ = liminf (fun k => ENNReal.ofReal (∫ V, topGain g m (cloud V) * Q k V)) atTop := hl.liminf_eq.symm
      _ ≤ liminf (fun k => relativeN (Q k) g + ENNReal.ofReal ((m+1)/((n k+2 : ℕ) : ℝ))) atTop :=
        liminf_le_liminf (Eventually.of_forall fun k => max_entropy hg h1 hp (hs k) m)
      _ = _ := ENNReal.liminf_add_of_right_tendsto_zero hz _
  calc (∫⁻ μ, rough g μ ∂(R : Measure Cloud)) = ∫⁻ μ, ⨆ m, ENNReal.ofReal (topGain g m μ) ∂(R : Measure Cloud) :=
        lintegral_congr fun μ => (top_sup g μ).symm
    _ = ⨆ m, ∫⁻ μ, ENNReal.ofReal (topGain g m μ) ∂(R : Measure Cloud) :=
        lintegral_iSup (fun m => (top_facts m).1.measurable.ennreal_ofReal) (fun m m' h μ => top_mono g μ h)
    _ ≤ _ := iSup_le hm

end Kinetic.Kac
end
