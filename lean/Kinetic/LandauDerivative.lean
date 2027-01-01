module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.LandauWeak

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic


def kernelDerivative (δ : ℝ) (i : Fin 3) (x z : Pair) :=
  gCenter δ (x.1-z.1) *
    (-(inner ℝ (x.2-z.2) (tangent i x.2)) / (2*δ^2) * gRel δ (x.2-z.2))

def angularSmooth (δ : ℝ) (i : Fin 3) (F : Pair → ℝ) (x : Pair) :=
  ∫ z, kernelDerivative δ i x z * F z

theorem measurable_angularSmooth {X : Type*} [MeasurableSpace X] {F : X → Pair → ℝ}
    (hm : Measurable (Function.uncurry F)) (δ : ℝ) (i : Fin 3) :
    Measurable (fun p : X × Pair => angularSmooth δ i (F p.1) p.2) := by
  have ht : Measurable (tangent i) := by
    have hh (j) : Measurable (fun k : Vel => k j) := component_measurable measurable_id j
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).measurable.comp
      (f := fun k j => tangent i k j)
    apply measurable_pi_lambda
    intro j
    fin_cases i <;> fin_cases j <;> simp [tangent] <;> first | exact hh _ | exact (hh _).neg | exact measurable_const
  have h₁ : Measurable (fun y : (X × Pair) × Pair => kernelDerivative δ i y.1.2 y.2) := by
    unfold kernelDerivative gCenter gRel
    fun_prop
  have h₂ := hm.comp (show Measurable (fun y : (X × Pair) × Pair => (y.1.1,y.2)) by fun_prop)
  exact (h₁.mul h₂).stronglyMeasurable.integral_prod_right'.measurable

theorem angular_derivative_of_bounds {δ : ℝ} (hd : 0 < δ)
    (hl : ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : Vel, |gRel δ x - gRel δ y| ≤ C * ‖x-y‖)
    (hg : ∀ {q : ℝ → Vel} {v : Vel}, HasDerivAt q v 0 →
      HasDerivAt (fun t => gRel δ (q t)) (-(inner ℝ (q 0) v) / (2*δ^2) * gRel δ (q 0)) 0)
    {F : Pair → ℝ} (hf : Integrable F) (i : Fin 3)
    (R : ℝ → Vel ≃ₗᵢ[ℝ] Vel) (hR : ∀ v, R 0 v = v)
    (hr : ∀ v t, HasDerivAt (fun u => R u v) (tangent i (R t v)) t)
    (hm : ∀ t v, ‖v - R t v‖ ≤ |t| * ‖v‖) (x : Pair) :
    HasDerivAt (fun t => pairSmoothed δ F (turn (R t) x)) (angularSmooth δ i F x) 0 := by
  obtain ⟨C,hC,hL⟩ := hl
  let A := (Real.pi * δ^2)^(-3/2:ℝ)
  have ha : 0 ≤ A := by unfold A; positivity
  let K (t : ℝ) (z : Pair) := gCenter δ (x.1-z.1) * gRel δ (R t x.2 - z.2) * F z
  have hK t : Integrable (K t) := pair_integrable hf hd x.1 (R t x.2) false
  have hder (z : Pair) : HasDerivAt (fun t => K t z) (kernelDerivative δ i x z * F z) 0 := by
    have h₁ := (hr x.2 0).sub_const z.2
    have h₂ := ((hg h₁).const_mul (gCenter δ (x.1-z.1))).mul_const (F z)
    simp only [hR] at h₂
    exact h₂
  let D (t : ℝ) (z : Pair) := (K t z - K 0 z) / t
  have hi t : Integrable (D t) := ((hK t).sub (hK 0)).div_const t
  have hb (t : ℝ) (ht : t ≠ 0) (z : Pair) :
      ‖D t z‖ ≤ (A*C*‖x.2‖) * ‖F z‖ := by
    unfold D K
    rw [hR, ← sub_mul, ← mul_sub, norm_div, norm_mul, norm_mul,
      Real.norm_of_nonneg (center_bound hd _).1.le, Real.norm_eq_abs,Real.norm_eq_abs t,
      div_le_iff₀ (abs_pos.mpr ht)]
    have hq := hL (R t x.2-z.2) (x.2-z.2)
    rw [sub_sub_sub_cancel_right, norm_sub_rev] at hq
    have hq' := hq.trans (mul_le_mul_of_nonneg_left (hm t x.2) hC)
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul (center_bound hd _).2 hq' (abs_nonneg _) ha) (norm_nonneg _)).trans_eq
        (by unfold A; ring)
  have hh (z : Pair) : Tendsto (fun t => D t z) (𝓝[≠] 0) (𝓝 (kernelDerivative δ i x z * F z)) := by
    simpa only [D,zero_add,smul_eq_mul,← div_eq_inv_mul] using (hder z).tendsto_slope_zero
  have h := tendsto_integral_filter_of_dominated_convergence
    (F := D) (fun z => (A*C*‖x.2‖) * ‖F z‖) (Eventually.of_forall fun t => (hi t).aestronglyMeasurable)
    ((show ∀ᶠ t in 𝓝[≠] (0:ℝ), t ≠ 0 from self_mem_nhdsWithin).mono fun t ht => ae_of_all _ (hb t ht)) (hf.norm.const_mul _)
    (ae_of_all _ hh)
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  refine h.congr' (Eventually.of_forall fun t => ?_)
  dsimp only [D]
  rw [integral_div, integral_sub (hK t) (hK 0), zero_add,smul_eq_mul,← div_eq_inv_mul]
  rfl

end Kinetic
end
