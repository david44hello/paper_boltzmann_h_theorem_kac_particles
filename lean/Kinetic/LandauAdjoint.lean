module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.LandauFatou

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic


def angularAgainst (V : CurrentL) (δ : ℝ) (L : Path) (i : Fin 3) (p : (ℝ × Pair) × Vel) :=
  V p.1.1 p.1.2 i * (L p.1.1 p.2 * testL (gaussianTest δ p.2) p.1.2 i)

def angularAdjoint (δ : ℝ) (L : Density) (i : Fin 3) (z : Pair) :=
  ∫ v, L v * testL (gaussianTest δ v) z i

def pairAdjoint (δ : ℝ) (L : Density) (U : Pair → ℝ) (i : Fin 3) :=
  ∫ z, U z * angularAdjoint δ L i z

section
variable {s t δ C : ℝ} {V : CurrentL} {L : Path}

theorem component_measurable {X : Type*} [MeasurableSpace X] {F : X → Vel}
    (h : Measurable F) (i : Fin 3) : Measurable (fun x => F x i) :=
  (EuclideanSpace.proj i : Vel →L[ℝ] ℝ).continuous.measurable.comp h

theorem angular_against_integrable (hd : 0 < δ) (hu : δ ≤ 1)
    (hv : Measurable (Function.uncurry V))
    (hw : Integrable (arcCurrent V) ((volume.restrict (Ioc s t)).prod volume))
    (hl : Measurable (Function.uncurry L)) (hc : 0 ≤ C)
    (h : ∀ τ ∈ Ioc s t, ∀ v, |L τ v| ≤ C * velocityLog v) (i : Fin 3) :
    Integrable (angularAgainst V δ L i) (((volume.restrict (Ioc s t)).prod volume).prod volume) := by
  obtain ⟨K,hK,hb⟩ := gaussian_angular_bound hd hu
  have hm : Measurable (angularAgainst V δ L i) := by
    have h₁ := (component_measurable hv i).comp
      (show Measurable (fun p : (ℝ × Pair) × Vel => p.1) by fun_prop)
    have h₂ := hl.comp (show Measurable (fun p : (ℝ × Pair) × Vel => (p.1.1,p.2)) by fun_prop)
    have h₃ := (gaussian_component_meas hd i).comp
      (show Measurable (fun p : (ℝ × Pair) × Vel => (p.1.2,p.2)) by fun_prop)
    exact h₁.mul (h₂.mul h₃)
  have hs : ∀ᵐ p ∂(volume.restrict (Ioc s t)).prod (volume : Measure Pair),
      Integrable (fun v => angularAgainst V δ L i (p,v)) ∧
      ‖∫ v, ‖angularAgainst V δ L i (p,v)‖‖ ≤ C*K*arcCurrent V p := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem measurableSet_Ioc)] with p hp
    obtain ⟨hi,he⟩ := hb p.2 i
    have h₁ (v) : ‖angularAgainst V δ L i (p,v)‖ ≤
        (‖V p.1 p.2‖ * C) * angularWeight δ p.2 i v := by
      unfold angularAgainst angularWeight
      rw [norm_mul,norm_mul,Real.norm_eq_abs (L p.1 v),
        Real.norm_eq_abs (testL (gaussianTest δ v) p.2 i)]
      exact (mul_le_mul (PiLp.norm_apply_le (V p.1 p.2) i)
        (mul_le_mul_of_nonneg_right (h _ hp v) (abs_nonneg _))
        (by positivity) (norm_nonneg _)).trans_eq (by ring)
    have h₂ := hi.const_mul (‖V p.1 p.2‖ * C)
    have hj := h₂.mono' (hm.comp measurable_prodMk_left).aestronglyMeasurable (ae_of_all _ h₁)
    refine ⟨hj,?_⟩
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    refine (integral_mono hj.norm h₂ h₁).trans ?_
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ ‖V p.1 p.2‖ * C)).trans_eq
      (by unfold arcCurrent; ring)
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  exact ⟨hs.mono fun _ e => e.1, (hw.const_mul (C*K)).mono'
    hm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable (hs.mono fun _ e => e.2)⟩

theorem angular_against_integral
    (hi : ∀ i, Integrable (angularAgainst V δ L i)
      (((volume.restrict (Ioc s t)).prod volume).prod volume)) :
    Integrable (fun p : ℝ × Vel => L p.1 p.2 * gaussianL δ V p.1 p.2)
      ((volume.restrict (Ioc s t)).prod volume) ∧
    (∫ τ in Ioc s t, ∫ v, L τ v * gaussianL δ V τ v) =
      2 * ∑ i : Fin 3, ∫ τ in Ioc s t, pairAdjoint δ (L τ) (fun z => V τ z i) i := by
  have hsum := integrable_finsetSum Finset.univ (f := angularAgainst V δ L)
    (fun i _ => hi i)
  obtain ⟨hj,he⟩ := integrate_swap_last hsum
  have hx : (fun p : ℝ × Vel => L p.1 p.2 * gaussianL δ V p.1 p.2) =
      fun p => 2 * ∫ z : Pair, ∑ i, angularAgainst V δ L i ((p.1,z),p.2) := by
    funext p
    rw [gaussianL,mul_left_comm,← integral_const_mul]
    congr 1
    apply integral_congr_ae
    filter_upwards with z
    simp only [flowL,inner_sum,Finset.mul_sum,angularAgainst]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  have hI : Integrable (fun p : ℝ × Vel => L p.1 p.2 * gaussianL δ V p.1 p.2)
      ((volume.restrict (Ioc s t)).prod volume) := by
    rw [hx]
    exact hj.const_mul _
  refine ⟨hI,(integral_prod _ hI).symm.trans ?_⟩
  rw [hx,integral_const_mul,he,integral_finsetSum _ (fun i _ => hi i)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_prod _ (hi i),integral_prod _ (hi i).integral_prod_left]
  simp only [pairAdjoint,angularAdjoint,angularAgainst,integral_const_mul]
end

end Kinetic
end
