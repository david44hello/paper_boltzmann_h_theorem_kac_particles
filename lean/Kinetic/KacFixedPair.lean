module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacFixedForm

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac.Fixed
open Flow

/-! The jumps of all pairs of particles. -/

variable {n : ℕ} {B : Kernel}

theorem sphere_one : IsProbabilityMeasure sphereLaw := ⟨sphere_univ⟩

/-- The states with a direction. -/
def mixed (n : ℕ) : Measure (State (n+2) × Direction) := (volume : Measure (State (n+2))).prod sphereLaw

theorem mixed_sigma : SigmaFinite (mixed n) := by
  haveI := sphere_one
  haveI : SFinite sphereLaw := inferInstance
  haveI : SigmaFinite sphereLaw := IsFiniteMeasure.toSigmaFinite _
  unfold mixed; exact Measure.prod.instSigmaFinite

def hop (i j : Fin (n+2)) (x : State (n+2) × Direction) : State (n+2) := jumpState i j x.1 x.2

theorem hop_meas (i j : Fin (n+2)) : Measurable (hop (n := n) i j) := jump_meas i j

/-- The rate of the pair `i,j`. -/
def pace (B : Kernel) (i j : Fin (n+2)) (x : State (n+2) × Direction) : ℝ := B (x.1 i - x.1 j) x.2

theorem pace_meas (hB : Mild B) (i j : Fin (n+2)) : Measurable (pace (n := n) B i j) :=
  hB.meas.comp (by fun_prop : Measurable fun x : State (n+2) × Direction => (x.1 i - x.1 j,x.2))

theorem hop_inv {i j : Fin (n+2)} (h : i ≠ j) (x : State (n+2) × Direction) : inv (hop i j x) = inv x.1 := by
  have := particle_jump_inv i j h x.1 x.2
  exact Prod.ext this.1 this.2

/-- The exchange for the first pair. -/
theorem trade_first (hB : Mild B) {Φ : State (n+2) × State (n+2) → ℝ≥0∞} (hΦ : Measurable Φ) :
    (∫⁻ x, ENNReal.ofReal (pace B 0 1 x) * Φ (x.1,hop 0 1 x) ∂mixed n) = ∫⁻ x, ENNReal.ofReal (pace B 0 1 x) * Φ (hop 0 1 x,x.1) ∂mixed n := by
  have hs := state_preserving (n := n)
  have hd (p : Pair) (W : State n) : join p W 0 - join p W 1 = p.2 := by
    change p.1 + (1/2:ℝ) • p.2 - (p.1 - (1/2:ℝ) • p.2) = p.2
    module
  have m₁ : Measurable fun x : State (n+2) × Direction => ENNReal.ofReal (pace B 0 1 x) * Φ (x.1,hop 0 1 x) :=
    (pace_meas hB 0 1).ennreal_ofReal.mul (hΦ.comp (measurable_fst.prodMk (hop_meas 0 1)))
  have m₂ : Measurable fun x : State (n+2) × Direction => ENNReal.ofReal (pace B 0 1 x) * Φ (hop 0 1 x,x.1) :=
    (pace_meas hB 0 1).ennreal_ofReal.mul (hΦ.comp ((hop_meas 0 1).prodMk measurable_fst))
  have e₁ := hs.lintegral_comp m₁
  have e₂ := hs.lintegral_comp m₂
  have e₃ := (exchange_preserving (n := n)).lintegral_comp (m₂.comp hs.measurable)
  unfold mixed
  rw [← e₁,← e₂]
  refine Eq.trans (lintegral_congr fun q => ?_) e₃
  simp only [Function.comp_apply,pace,hop,hd,jump_join]
  have hr := hB.reverse q.1
  unfold rateAt at hr
  rw [hr]
  simp only [reverseCollision,norm_direction_scaled,restore_direction]

theorem relabel_preserving (π : Equiv.Perm (Fin (n+2))) :
    MeasurePreserving (fun x : State (n+2) × Direction => (x.1 ∘ π,x.2)) (mixed n) (mixed n) := by
  haveI := sphere_one
  exact (perm_preserving π).prod (MeasurePreserving.id _)

/-- The exchange for each pair. -/
theorem trade (hB : Mild B) {i j : Fin (n+2)} (h : i ≠ j) {Φ : State (n+2) × State (n+2) → ℝ≥0∞} (hΦ : Measurable Φ) :
    (∫⁻ x, ENNReal.ofReal (pace B i j x) * Φ (x.1,hop i j x) ∂mixed n) = ∫⁻ x, ENNReal.ofReal (pace B i j x) * Φ (hop i j x,x.1) ∂mixed n := by
  obtain ⟨π,rfl,rfl⟩ := pair_perm h
  have hq := relabel_preserving (n := n) π
  have hback : Measurable fun z : State (n+2) × State (n+2) => ((z.1 ∘ π.symm,z.2 ∘ π.symm) : State (n+2) × State (n+2)) :=
    ((perm_preserving π.symm).measurable.comp measurable_fst).prodMk ((perm_preserving π.symm).measurable.comp measurable_snd)
  let Ψ (z : State (n+2) × State (n+2)) : ℝ≥0∞ := Φ (z.1 ∘ π.symm,z.2 ∘ π.symm)
  have hΨ : Measurable Ψ := hΦ.comp hback
  have hh (x : State (n+2) × Direction) : hop 0 1 (x.1 ∘ π,x.2) = hop (π 0) (π 1) x ∘ π := (jump_perm π x.1 x.2).symm
  have hc (V : State (n+2)) : (V ∘ π) ∘ π.symm = V := by funext l; simp
  have m₁ : Measurable fun x : State (n+2) × Direction => ENNReal.ofReal (pace B 0 1 x) * Ψ (x.1,hop 0 1 x) :=
    (pace_meas hB 0 1).ennreal_ofReal.mul (hΨ.comp (measurable_fst.prodMk (hop_meas 0 1)))
  have m₂ : Measurable fun x : State (n+2) × Direction => ENNReal.ofReal (pace B 0 1 x) * Ψ (hop 0 1 x,x.1) :=
    (pace_meas hB 0 1).ennreal_ofReal.mul (hΨ.comp ((hop_meas 0 1).prodMk measurable_fst))
  have e₁ := hq.lintegral_comp m₁
  have e₂ := hq.lintegral_comp m₂
  simp only [hh,Ψ,hc] at e₁ e₂
  exact e₁.trans ((trade_first hB hΨ).trans e₂.symm)

/-- The jumps of one pair. -/
def pairLaw (B : Kernel) (i j : Fin (n+2)) : Measure (State (n+2) × State (n+2)) :=
  ((mixed n).withDensity fun x => ENNReal.ofReal (pace B i j x)).map fun x => (x.1,hop i j x)

theorem move_meas (i j : Fin (n+2)) : Measurable fun x : State (n+2) × Direction => (x.1,hop i j x) := measurable_fst.prodMk (hop_meas i j)

theorem pair_lintegral (hB : Mild B) (i j : Fin (n+2)) {Φ : State (n+2) × State (n+2) → ℝ≥0∞} (hΦ : Measurable Φ) :
    (∫⁻ z, Φ z ∂pairLaw B i j) = ∫⁻ x, ENNReal.ofReal (pace B i j x) * Φ (x.1,hop i j x) ∂mixed n := by
  unfold pairLaw
  rw [lintegral_map hΦ (move_meas i j)]
  exact lintegral_withDensity_eq_lintegral_mul _ (pace_meas hB i j).ennreal_ofReal (hΦ.comp (move_meas i j))

theorem pair_sym (hB : Mild B) {i j : Fin (n+2)} (h : i ≠ j) : (pairLaw B i j).map Prod.swap = pairLaw B i j := by
  ext S hS
  have hm : Measurable (S.indicator (1 : State (n+2) × State (n+2) → ℝ≥0∞)) := measurable_one.indicator hS
  have e := pair_lintegral hB i j (hm.comp measurable_swap)
  simp only [Function.comp_apply] at e
  rw [← lintegral_indicator_one hS,← lintegral_indicator_one hS,lintegral_map hm measurable_swap,e,pair_lintegral hB i j hm,trade hB h hm]
  rfl

theorem fiber_lintegral {f : State (n+2) → ℝ≥0∞} (hf : Measurable f) : (∫⁻ x, f x.1 ∂mixed n) = ∫⁻ V, f V := by
  haveI := sphere_one
  exact (measurePreserving_fst (μ := (volume : Measure (State (n+2)))) (ν := sphereLaw)).lintegral_comp hf

theorem pair_fst (hB : Mild B) (i j : Fin (n+2)) {β : ℝ≥0} (hβ : ∀ k σ, B k σ ≤ β) :
    (pairLaw B i j).map Prod.fst ≤ (β : ℝ≥0∞) • (volume : Measure (State (n+2))) := by
  refine Measure.le_iff.mpr fun S hS => ?_
  have hm : Measurable (S.indicator (1 : State (n+2) → ℝ≥0∞)) := measurable_one.indicator hS
  have e := pair_lintegral hB i j (hm.comp measurable_fst)
  simp only [Function.comp_apply] at e
  have e' := lintegral_const_mul (μ := mixed n) (β:ℝ≥0∞) (hm.comp measurable_fst)
  simp only [Function.comp_apply] at e'
  rw [← lintegral_indicator_one hS,lintegral_map hm measurable_fst,e,Measure.smul_apply,
    ← lintegral_indicator_one hS,smul_eq_mul,← fiber_lintegral hm,← e']
  refine lintegral_mono fun x => mul_le_mul_left ?_ _
  rw [← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal (hβ _ _)

theorem pair_mono {B' : Kernel} (hB : Mild B) (hB' : Mild B') (h : ∀ k σ, B k σ ≤ B' k σ) (i j : Fin (n+2)) : pairLaw B i j ≤ pairLaw B' i j := by
  refine Measure.le_iff.mpr fun S hS => ?_
  have hm : Measurable (S.indicator (1 : State (n+2) × State (n+2) → ℝ≥0∞)) := measurable_one.indicator hS
  rw [← lintegral_indicator_one hS,← lintegral_indicator_one hS,pair_lintegral hB i j hm,pair_lintegral hB' i j hm]
  exact lintegral_mono fun x => mul_le_mul_left (ENNReal.ofReal_le_ofReal (h _ _)) _

theorem pair_ae {i j : Fin (n+2)} (h : i ≠ j) : ∀ᵐ z ∂pairLaw B i j, inv z.2 = inv z.1 := by
  unfold pairLaw
  have hm : MeasurableSet {z : State (n+2) × State (n+2) | inv z.2 = inv z.1} :=
    measurableSet_eq_fun (inv_meas.comp measurable_snd) (inv_meas.comp measurable_fst)
  rw [ae_map_iff (move_meas i j).aemeasurable hm]
  exact ae_of_all _ fun x => hop_inv h x

/-- The factor in front of the sum over the pairs. -/
def front (n : ℕ) : ℝ≥0 := ((n+1 : ℕ) : ℝ≥0)⁻¹

/-- The jumps of all pairs. -/
def jumpLaw (B : Kernel) : Measure (State (n+2) × State (n+2)) :=
  front n • ∑ i, ∑ j, if i < j then pairLaw B i j else 0

theorem jump_apply (S : Set (State (n+2) × State (n+2))) :
    (jumpLaw B : Measure (State (n+2) × State (n+2))) S = front n * ∑ i, ∑ j, if i < j then pairLaw B i j S else 0 := by
  unfold jumpLaw
  rw [Measure.smul_apply,Measure.finsetSum_apply]
  simp_rw [Measure.finsetSum_apply]
  rw [ENNReal.smul_def,smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> rfl

theorem jump_swap (hB : Mild B) : ∃ Λ, Swap (volume : Measure (State (n+2))) (jumpLaw B) Λ := by
  obtain ⟨C,hC⟩ := hB.bdd
  let β : ℝ≥0 := Real.toNNReal C
  have hβ (k σ) : B k σ ≤ β := (hC k σ).trans (Real.le_coe_toNNReal C)
  refine ⟨front n * ∑ _i : Fin (n+2), ∑ _j : Fin (n+2), β,?_,?_⟩
  · ext S hS
    rw [Measure.map_apply measurable_swap hS,jump_apply,jump_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h
    · rw [← Measure.map_apply measurable_swap hS,pair_sym hB h.ne]
    · rfl
  · refine Measure.le_iff.mpr fun S hS => ?_
    rw [Measure.map_apply measurable_fst hS,jump_apply,Measure.smul_apply,smul_eq_mul,ENNReal.coe_mul,mul_assoc]
    refine mul_le_mul_right ?_ _
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs with h
    · have := Measure.le_iff.mp (pair_fst hB i j hβ) S hS
      rwa [Measure.map_apply measurable_fst hS] at this
    · exact zero_le

theorem jump_mono {B' : Kernel} (hB : Mild B) (hB' : Mild B') (h : ∀ k σ, B k σ ≤ B' k σ) : (jumpLaw B : Measure (State (n+2) × State (n+2))) ≤ jumpLaw B' := by
  refine Measure.le_iff.mpr fun S hS => ?_
  rw [jump_apply,jump_apply]
  refine mul_le_mul_right (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_) _
  split_ifs
  · exact Measure.le_iff.mp (pair_mono hB hB' h i j) S hS
  · exact le_rfl

theorem jump_ae : ∀ᵐ z ∂(jumpLaw B : Measure (State (n+2) × State (n+2))), inv z.2 = inv z.1 := by
  rw [ae_iff,jump_apply]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_)
  split_ifs with h
  · exact ae_iff.mp (pair_ae h.ne)
  · rfl

/-- A collision preserves the measure on the states. -/
theorem hop_preserving {i j : Fin (n+2)} (h : i ≠ j) : MeasurePreserving (hop (n := n) i j) (mixed n) volume := by
  have h1 : Mild (fun _ _ => 1 : Kernel) := ⟨measurable_const,fun _ _ => zero_le_one,⟨1,fun _ _ => le_rfl⟩,fun _ => rfl⟩
  refine ⟨hop_meas i j,?_⟩
  ext S hS
  have hm : Measurable (S.indicator (1 : State (n+2) → ℝ≥0∞)) := measurable_one.indicator hS
  rw [← lintegral_indicator_one hS,← lintegral_indicator_one hS,lintegral_map hm (hop_meas i j)]
  have := trade h1 h (hm.comp measurable_fst)
  simp only [pace,ENNReal.ofReal_one,one_mul,Function.comp_apply] at this
  rw [← this,fiber_lintegral hm]

end Kinetic.Kac.Fixed
end
