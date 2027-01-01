module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.SuperLimitBase

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Super

variable {T : ℝ} {ν : ℝ → ProbabilityMeasure (ℕ → ℝ)} {c : ℝ → (ℕ → ℝ) → ℕ → ℝ} {s t ε : ℝ}
  {M : ℕ → ℕ} {G : ∀ i, ℝ × (Fin (M i) → ℝ) → ℝ}
  {Ω : ℕ → Type} {mΩ : ∀ n, MeasurableSpace (Ω n)} {ρ : ∀ n, Measure (Ω n)} {X V : ∀ n, Ω n → ℝ → ℕ → ℝ}

/-! ### The values at the rational times -/

/-- All coordinates at all rational times. -/
abbrev Grid := ℚ × ℕ → ℝ

def grid (T : ℝ) (x : ℝ → ℕ → ℝ) : Grid := fun q => x (hold T q.1) q.2

/-- The state at one rational time. -/
def row (r : ℚ) (z : Grid) : ℕ → ℝ := fun l => z (r,l)

theorem row_cont (r : ℚ) : Continuous (row r) := continuous_pi fun _ => continuous_apply _
theorem row_grid (r : ℚ) (x : ℝ → ℕ → ℝ) : row r (grid T x) = x (hold T r) := rfl

/-- All approximating systems together. -/
def Swarms (T : ℝ) (ν : ℝ → ProbabilityMeasure (ℕ → ℝ)) (c : ℝ → (ℕ → ℝ) → ℕ → ℝ) (M : ℕ → ℕ)
    (G : ∀ i, ℝ × (Fin (M i) → ℝ) → ℝ) {Ω : ℕ → Type} {mΩ : ∀ n, MeasurableSpace (Ω n)} (ρ : ∀ n, Measure (Ω n))
    (X V : ∀ n, Ω n → ℝ → ℕ → ℝ) : Prop := ∀ n, Swarm T ν c M G n (ρ n) (X n) (V n)

theorem Swarm.at_meas {n : ℕ} {Ω : Type} [MeasurableSpace Ω] {ρ : Measure Ω} {X V : Ω → ℝ → ℕ → ℝ} (W : Swarm T ν c M G n ρ X V)
    (t : ℝ) : Measurable (fun ω => X ω t) := W.xmeas.comp measurable_prodMk_right

theorem Swarm.grid_meas {n : ℕ} {Ω : Type} [MeasurableSpace Ω] {ρ : Measure Ω} {X V : Ω → ℝ → ℕ → ℝ} (W : Swarm T ν c M G n ρ X V) :
    Measurable (fun ω => grid T (X ω)) :=
  measurable_pi_iff.mpr fun q => (measurable_pi_apply q.2).comp (W.at_meas _)

def Swarms.law (W : Swarms T ν c M G ρ X V) (n : ℕ) : ProbabilityMeasure Grid :=
  ⟨(ρ n).map (fun ω => grid T (X n ω)),by
    letI := (W n).prob
    infer_instance⟩

theorem Swarms.law_integral (W : Swarms T ν c M G ρ X V) (n : ℕ) {f : Grid → ℝ} (hf : Measurable f) :
    (∫ z, f z ∂(W.law n : Measure Grid)) = ∫ ω, f (grid T (X n ω)) ∂ρ n :=
  integral_map (W n).grid_meas.aemeasurable hf.aestronglyMeasurable

/-- Convergence of the laws at one time. -/
theorem Swarms.tends (W : Swarms T ν c M G ρ X V) (ht : t ∈ Icc 0 T) (K : ℕ) {φ : (Fin K → ℝ) → ℝ} {C : ℝ}
    (hC : ∀ y, |φ y| ≤ C) {L : ℝ≥0} (hL : LipschitzWith L φ) :
    Tendsto (fun n => ∫ ω, φ (first K (X n ω t)) ∂ρ n) atTop (𝓝 (∫ x, φ (first K x) ∂(ν t : Measure (ℕ → ℝ)))) := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  let D : ℝ := C + L + 1
  have hD : 0 < D := by have := L.coe_nonneg; positivity
  have hk : ∀ᶠ n : ℕ in atTop, |(∫ ω, φ (first K (X n ω t)) ∂ρ n) - ∫ x, φ (first K x) ∂(ν t : Measure (ℕ → ℝ))| ≤ D * (1/((n:ℝ)+1)) := by
    filter_upwards [eventually_ge_atTop K] with n hn
    have h := (W n).law t ht K hn (fun y => D⁻¹ * φ y) (fun y => by
      rw [abs_mul,abs_of_pos (inv_pos.mpr hD),inv_mul_le_iff₀ hD,mul_one]
      refine (hC y).trans ?_
      have := L.coe_nonneg
      simp only [D]; linarith) (by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      rw [NNReal.coe_one,one_mul,Real.dist_eq,← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr hD),inv_mul_le_iff₀ hD]
      have h₁ := hL.dist_le_mul x y
      rw [Real.dist_eq] at h₁
      refine h₁.trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
      simp only [D]; linarith)
    rw [integral_const_mul,integral_const_mul,← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr hD),inv_mul_le_iff₀ hD] at h
    exact h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hk ?_
  have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul D
  rwa [mul_zero] at this

/-- One coordinate at one time does not escape. -/
theorem Swarms.tight_one (W : Swarms T ν c M G ρ X V) (ht : t ∈ Icc 0 T) (l : ℕ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ n, ρ n {ω | R < |X n ω t l|} ≤ ε := by
  let E := Fin (l+1) → ℝ
  have hm (n) : Measurable (fun ω => first (l+1) (X n ω t)) := (first_cont _).measurable.comp ((W n).at_meas t)
  let P (n : ℕ) : ProbabilityMeasure E := ⟨(ρ n).map (fun ω => first (l+1) (X n ω t)),by
    letI := (W n).prob
    infer_instance⟩
  let P₀ : ProbabilityMeasure E := ⟨(ν t : Measure (ℕ → ℝ)).map (first (l+1)),inferInstance⟩
  have hl : Tendsto P atTop (𝓝 P₀) := by
    refine tendsto_iff_forall_lipschitz_integral_tendsto.mpr fun f hf hL => ?_
    obtain ⟨C,hC⟩ := hf
    obtain ⟨L,hL⟩ := hL
    have hb (y) : |f y| ≤ |f 0| + C := by
      have := hC y 0
      rw [Real.dist_eq] at this
      have h₂ := abs_sub_abs_le_abs_sub (f y) (f 0)
      linarith
    have h := W.tends ht (l+1) hb hL
    have e₀ : (∫ y, f y ∂(P₀ : Measure E)) = ∫ x, f (first (l+1) x) ∂(ν t : Measure (ℕ → ℝ)) :=
      integral_map (first_cont _).measurable.aemeasurable hL.continuous.measurable.aestronglyMeasurable
    have e (n) : (∫ y, f y ∂(P n : Measure E)) = ∫ ω, f (first (l+1) (X n ω t)) ∂ρ n :=
      integral_map (hm n).aemeasurable hL.continuous.measurable.aestronglyMeasurable
    rw [e₀]
    exact h.congr fun n => (e n).symm
  have hc : IsCompact (closure (range P)) := hl.isCompact_insert_range.closure_of_subset (subset_insert _ _)
  have ht := isTightMeasureSet_of_isCompact_closure hc
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at ht
  obtain ⟨K,hK,hK'⟩ := ht ε hε
  obtain ⟨R,hR⟩ := hK.isBounded.exists_norm_le
  refine ⟨R,fun n => ?_⟩
  refine le_trans ?_ (hK' _ ⟨P n,mem_range_self n,rfl⟩)
  change _ ≤ (ρ n).map (fun ω => first (l+1) (X n ω t)) Kᶜ
  rw [Measure.map_apply (hm n) hK.measurableSet.compl]
  refine measure_mono fun ω hω hin => ?_
  have h₁ := (norm_le_pi_norm (first (l+1) (X n ω t)) ⟨l,Nat.lt_succ_self l⟩).trans (hR _ hin)
  exact absurd hω (not_lt.mpr h₁)

/-- A subsequence for which the laws of the values at the rational times converge. -/
theorem Swarms.extract (W : Swarms T ν c M G ρ X V) (hT : 0 ≤ T) :
    ∃ (P : ProbabilityMeasure Grid) (p : ℕ → ℕ), StrictMono p ∧ Tendsto (fun n => W.law (p n)) atTop (𝓝 P) := by
  have ht : IsTightMeasureSet {((Q : ProbabilityMeasure Grid) : Measure Grid) | Q ∈ range W.law} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    obtain ⟨e,he,hs⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' (ℚ × ℕ)
    choose R hR using fun q : ℚ × ℕ => W.tight_one (hold_mem hT q.1) q.2 (he q)
    refine ⟨univ.pi fun q => Metric.closedBall 0 (R q),isCompact_univ_pi fun q => isCompact_closedBall _ _,?_⟩
    rintro _ ⟨_,⟨n,rfl⟩,rfl⟩
    have hcl : MeasurableSet (univ.pi fun q : ℚ × ℕ => Metric.closedBall (0:ℝ) (R q)) :=
      (isCompact_univ_pi fun q => isCompact_closedBall _ _).measurableSet
    change (ρ n).map (fun ω => grid T (X n ω)) _ ≤ ε
    rw [Measure.map_apply (W n).grid_meas hcl.compl]
    refine ((measure_mono fun ω hω => ?_).trans ((measure_iUnion_le fun q : ℚ × ℕ => {ω | R q < |X n ω (hold T q.1) q.2|}).trans
      (ENNReal.tsum_le_tsum fun q => hR q n))).trans hs.le
    by_contra hno
    refine hω fun q _ => ?_
    rw [Metric.mem_closedBall,dist_zero_right]
    by_contra hq
    exact hno (mem_iUnion.mpr ⟨q,not_le.mp hq⟩)
  obtain ⟨P,-,p,hp,hl⟩ := (isCompact_closure_of_isTightMeasureSet ht).tendsto_subseq (x := W.law) fun n => subset_closure (mem_range_self n)
  exact ⟨P,p,hp,hl⟩

variable {P : ProbabilityMeasure Grid} {p : ℕ → ℕ}

theorem Swarms.mean_limit (W : Swarms T ν c M G ρ X V) (hl : Tendsto (fun n => W.law (p n)) atTop (𝓝 P)) {f : Grid → ℝ}
    (hf : Continuous f) {C : ℝ} (hC : ∀ z, |f z| ≤ C) :
    Tendsto (fun n => ∫ ω, f (grid T (X (p n) ω)) ∂ρ (p n)) atTop (𝓝 (∫ z, f z ∂(P : Measure Grid))) := by
  have := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hl (BoundedContinuousFunction.ofNormedAddCommGroup f hf C hC)
  exact this.congr fun n => W.law_integral (p n) hf.measurable

/-- The law at each rational time. -/
theorem Swarms.row_law (W : Swarms T ν c M G ρ X V) (hT : 0 ≤ T) (hp : StrictMono p)
    (hl : Tendsto (fun n => W.law (p n)) atTop (𝓝 P)) (r : ℚ) :
    (P : Measure Grid).map (row r) = (ν (hold T r) : Measure (ℕ → ℝ)) := by
  have hrm : Measurable (row r) := (row_cont r).measurable
  have key (K : ℕ) : ((P : Measure Grid).map (row r)).map (first K) = (ν (hold T r) : Measure (ℕ → ℝ)).map (first K) := by
    have hfm : Measurable (first K) := (first_cont K).measurable
    let Q₁ : ProbabilityMeasure (Fin K → ℝ) := ⟨((P : Measure Grid).map (row r)).map (first K),inferInstance⟩
    let Q₂ : ProbabilityMeasure (Fin K → ℝ) := ⟨(ν (hold T r) : Measure (ℕ → ℝ)).map (first K),inferInstance⟩
    have h : Tendsto (fun _ : ℕ => Q₁) atTop (𝓝 Q₂) := by
      refine tendsto_iff_forall_lipschitz_integral_tendsto.mpr fun f hf hL => ?_
      obtain ⟨C,hC⟩ := hf
      obtain ⟨L,hL⟩ := hL
      have hb (y) : |f y| ≤ |f 0| + C := by
        have := hC y 0
        rw [Real.dist_eq] at this
        have h₂ := abs_sub_abs_le_abs_sub (f y) (f 0)
        linarith
      have h₁ := (W.tends (hold_mem hT r) K hb hL).comp hp.tendsto_atTop
      have h₂ := W.mean_limit hl (f := fun z => f (first K (row r z))) (hL.continuous.comp ((first_cont K).comp (row_cont r))) (fun z => hb _)
      have h₃ := tendsto_nhds_unique h₂ h₁
      have e₁ : (∫ y, f y ∂(Q₁ : Measure (Fin K → ℝ))) = ∫ z, f (first K (row r z)) ∂(P : Measure Grid) := by
        change (∫ y, f y ∂((P : Measure Grid).map (row r)).map (first K)) = _
        rw [integral_map hfm.aemeasurable hL.continuous.measurable.aestronglyMeasurable]
        exact integral_map (f := fun x => f (first K x)) hrm.aemeasurable (hL.continuous.measurable.comp hfm).aestronglyMeasurable
      have e₂ : (∫ y, f y ∂(Q₂ : Measure (Fin K → ℝ))) = ∫ x, f (first K x) ∂(ν (hold T r) : Measure (ℕ → ℝ)) :=
        integral_map hfm.aemeasurable hL.continuous.measurable.aestronglyMeasurable
      rw [e₁,e₂,h₃]
      exact tendsto_const_nhds
    exact congrArg (fun Q : ProbabilityMeasure (Fin K → ℝ) => (Q : Measure (Fin K → ℝ))) (tendsto_nhds_unique tendsto_const_nhds h)
  let F (I : Finset ℕ) : Measure (∀ i : I, ℝ) := (ν (hold T r) : Measure (ℕ → ℝ)).map I.restrict
  have hIm (I : Finset ℕ) : Measurable (I.restrict : (ℕ → ℝ) → (I → ℝ)) := Finset.measurable_restrict I
  have hfin (I) : IsFiniteMeasure (F I) := Measure.isFiniteMeasure_map _ _
  refine IsProjectiveLimit.unique (P := F) (fun I => ?_) (fun I => rfl)
  let K := I.sup id + 1
  have hK (i : I) : (i:ℕ) < K := Nat.lt_succ_of_le (Finset.le_sup (f := id) i.2)
  let h (y : Fin K → ℝ) : I → ℝ := fun i => y ⟨i,hK i⟩
  have hh : Measurable h := measurable_pi_iff.mpr fun i => measurable_pi_apply _
  have e : (I.restrict : (ℕ → ℝ) → (I → ℝ)) = h ∘ first K := rfl
  change _ = (ν (hold T r) : Measure (ℕ → ℝ)).map I.restrict
  rw [e,← Measure.map_map hh (first_cont K).measurable,← Measure.map_map hh (first_cont K).measurable,key K]

/-- Bounds for the means pass to the limit. -/
theorem Swarms.mean_le (W : Swarms T ν c M G ρ X V) (hl : Tendsto (fun n => W.law (p n)) atTop (𝓝 P)) (hp : StrictMono p) {f : Grid → ℝ}
    (hf : Continuous f) {C : ℝ} (hC : ∀ z, |f z| ≤ C) {a : ℝ} (h : ∀ δ > (0:ℝ), ∀ᶠ n in atTop, (∫ ω, f (grid T (X n ω)) ∂ρ n) ≤ a + δ) :
    (∫ z, f z ∂(P : Measure Grid)) ≤ a := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  exact le_of_tendsto (W.mean_limit hl hf hC) (hp.tendsto_atTop.eventually (h δ hδ))

end Kinetic.Super
end
