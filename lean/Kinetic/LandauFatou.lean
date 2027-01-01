module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.LandauTestFlow
public import Kinetic.TurnChain
public import Kinetic.WeightedTest
public import Kinetic.QuadraticComponent

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic


theorem width_right : Tendsto reciprocalWidth atTop (𝓝[>] (0:ℝ)) :=
  tendsto_nhdsWithin_iff.mpr ⟨reciprocalWidth_limit,Eventually.of_forall reciprocalWidth_pos⟩

theorem uniform_fatou {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F : ℕ → X → ℝ≥0∞} {f : X → ℝ≥0∞} {C : ℝ≥0∞}
    (hm : ∀ n, Measurable (F n))
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (hb : ∀ n, (∫⁻ x, F n x ∂μ) ≤ C) :
    (∫⁻ x, f x ∂μ) ≤ C := by
  have h : ∀ᵐ x ∂μ, liminf (fun n => F n x) atTop = f x := ht.mono fun _ e => e.liminf_eq
  rw [← lintegral_congr_ae h]
  exact (lintegral_liminf_le hm).trans ((liminf_le_liminf (Eventually.of_forall hb)).trans_eq
    (tendsto_const_nhds (x := C)).liminf_eq)

theorem real_uniform_fatou {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F : ℕ → X → ℝ} {f : X → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hm : ∀ n, Measurable (F n)) (hp : ∀ n x, 0 ≤ F n x)
    (ht : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (hb : ∀ n, Integrable (F n) μ ∧ (∫ x, F n x ∂μ) ≤ C) :
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ C := by
  have hf : Measurable f := measurable_of_tendsto_metrizable hm (tendsto_pi_nhds.mpr ht)
  have hn (x) : 0 ≤ f x := ge_of_tendsto' (ht x) (fun n => hp n x)
  have he : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal C := by
    refine uniform_fatou (fun n => (hm n).ennreal_ofReal)
      (ae_of_all _ fun x => ENNReal.continuous_ofReal.continuousAt.tendsto.comp (ht x)) ?_
    intro n
    rw [← ofReal_integral_eq_lintegral_ofReal (hb n).1 (ae_of_all _ (hp n))]
    exact ENNReal.ofReal_le_ofReal (hb n).2
  have hi : Integrable f μ := by
    refine ⟨hf.aestronglyMeasurable,lt_of_le_of_lt ?_ (he.trans_lt ENNReal.ofReal_lt_top)⟩
    apply lintegral_mono
    intro x
    dsimp only
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hn x)]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn)] at he
  exact ⟨hi,(ENNReal.ofReal_le_ofReal_iff hC).mp he⟩

theorem gaussian_component_meas {δ : ℝ} (hd : 0 < δ) (i : Fin 3) :
    Measurable (fun p : Pair × Vel => testL (gaussianTest δ p.2) p.1 i) := by
  obtain ⟨R,hR,hr,_⟩ := tangent_rotations i
  let F (n : ℕ) (p : Pair × Vel) :=
    testDifference (R (reciprocalWidth n)) (gaussianTest δ p.2) p.1 / reciprocalWidth n
  have hm (n) : Measurable (F n) := by
    have h := (R (reciprocalWidth n)).continuous.measurable
    unfold F testDifference pairTest gaussianTest gVel
    fun_prop
  apply measurable_of_tendsto_metrizable hm
  apply tendsto_pi_nhds.mpr
  intro p
  exact (rotation_test_derivative (gaussian_approx hd p.2).1 i R hR hr p.1).comp width_right

def angularWeight (δ : ℝ) (z : Pair) (i : Fin 3) (v : Vel) :=
  velocityLog v * |testL (gaussianTest δ v) z i|

theorem gaussian_angular_bound {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z i, Integrable (angularWeight δ z i) ∧
      (∫ v, angularWeight δ z i v) ≤ K * arcWeight z := by
  obtain ⟨K,hK,h⟩ := gaussian_weighted_test hd hu
  refine ⟨K,hK,?_⟩
  intro z i
  obtain ⟨R,hR,hr,hm⟩ := tangent_rotations i
  let F (n : ℕ) (v : Vel) := testWeight δ (R (reciprocalWidth n)) z v / reciprocalWidth n
  refine real_uniform_fatou (F := F) (mul_nonneg hK (arcWeight_nonneg _))
    (fun n => (testWeight_meas δ _ z).div_const _) (fun n v =>
      div_nonneg (testWeight_nonneg _ _ _ _) (reciprocalWidth_pos n).le) ?_ ?_
  · intro v
    have h₀ := (rotation_test_derivative (gaussian_approx hd v).1 i R hR hr z).comp width_right
    refine Tendsto.congr' ?_ (h₀.abs.const_mul (velocityLog v))
    filter_upwards with n
    dsimp only [Function.comp_def,F,testWeight,testDifference]
    rw [abs_div,abs_of_pos (reciprocalWidth_pos n),mul_div_assoc]
    rfl
  · intro n
    have hmove := hm (reciprocalWidth n) z.2
    rw [abs_of_pos (reciprocalWidth_pos n)] at hmove
    obtain ⟨hi,hb⟩ := h _ (reciprocalWidth_pos n).le _ z hmove
    refine ⟨hi.div_const _,?_⟩
    unfold F
    rw [integral_div,div_le_iff₀ (reciprocalWidth_pos n)]
    exact hb.trans_eq (by ring)

end Kinetic
end
