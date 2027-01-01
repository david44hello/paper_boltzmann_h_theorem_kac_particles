module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.SteadyPolynomial

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Rest

/-- A quadratic polynomial of this form that is not zero vanishes only on a null set. -/
theorem poly_zeros {p : Coeff} (hp : p ≠ 0) : volume {x : Vel | poly p x = 0} = 0 := by
  obtain ⟨c,b,a⟩ := p
  by_cases ha : a = 0
  · subst ha
    by_cases hb : b = 0
    · subst hb
      have hc : c ≠ 0 := by
        rintro rfl
        exact hp rfl
      have he : {x : Vel | poly (c,0,0) x = 0} = ∅ := by
        ext x
        simp [poly,hc]
      rw [he,measure_empty]
    · by_cases hx : ∃ x₀ : Vel, poly (c,b,0) x₀ = 0
      · obtain ⟨x₀,h₀⟩ := hx
        let W : Submodule ℝ Vel := LinearMap.ker (innerSL ℝ b).toLinearMap
        have hW : W ≠ ⊤ := by
          intro ht
          have hm : b ∈ W := ht ▸ Submodule.mem_top
          have hz : inner ℝ b b = 0 := by simpa [W] using hm
          exact hb (inner_self_eq_zero.mp hz)
        have hs : {x : Vel | poly (c,b,0) x = 0} = (fun x => x - x₀) ⁻¹' (W : Set Vel) := by
          ext x
          simp only [poly,zero_mul,add_zero] at h₀
          simp only [poly,zero_mul,add_zero,mem_setOf_eq,mem_preimage,W,SetLike.mem_coe,
            LinearMap.mem_ker,ContinuousLinearMap.coe_coe,innerSL_apply_apply,inner_sub_right]
          constructor <;> intro h <;> linarith
        rw [hs,(measurePreserving_sub_right volume x₀).measure_preimage
          W.closed_of_finiteDimensional.measurableSet.nullMeasurableSet]
        exact Measure.addHaar_submodule volume W hW
      · have he : {x : Vel | poly (c,b,0) x = 0} = ∅ := by
          ext x
          simp only [mem_setOf_eq,mem_empty_iff_false,iff_false]
          exact fun h => hx ⟨x,h⟩
        rw [he,measure_empty]
  · let x₀ : Vel := -((1/(2*a)) • b)
    let q := ‖x₀‖^2 - c/a
    have hs : {x : Vel | poly (c,b,a) x = 0} ⊆ Metric.sphere x₀ (Real.sqrt q) := by
      intro x hx
      simp only [mem_setOf_eq,poly] at hx
      have hn : ‖x-x₀‖^2 = q := by
        have he : ‖x-x₀‖^2 = ‖x‖^2 + (1/a) * inner ℝ b x + ‖x₀‖^2 := by
          rw [norm_sub_sq_real]
          have hi : inner ℝ x x₀ = -((1/(2*a)) * inner ℝ b x) := by
            rw [real_inner_comm]
            simp only [x₀,inner_neg_left,real_inner_smul_left]
          rw [hi]
          field_simp
          ring
        rw [he]
        have hc : c/a + (1/a) * inner ℝ b x + ‖x‖^2 = 0 := by
          field_simp
          linarith
        unfold q
        linarith
      rw [mem_sphere_iff_norm,← hn,Real.sqrt_sq (norm_nonneg _)]
    exact measure_mono_null hs (Measure.addHaar_sphere volume _ _)

/-- Evaluation of the polynomials on a set, with the topology of pointwise convergence. -/
def evalOn (S : Set Vel) : Coeff →ₗ[ℝ] (S → ℝ) where
  toFun p x := poly p x
  map_add' p q := by
    ext x
    simp only [poly,Prod.fst_add,Prod.snd_add,inner_add_left,Pi.add_apply]
    ring
  map_smul' r p := by
    ext x
    simp only [poly,Prod.smul_fst,Prod.smul_snd,real_inner_smul_left,Pi.smul_apply,smul_eq_mul,
      RingHom.id_apply]
    ring

/-- Pointwise convergence on a set of positive measure gives convergence of the coefficients. -/
theorem poly_limit {S : Set Vel} (hS : volume S ≠ 0) {p : ℕ → Coeff} {g : S → ℝ}
    (h : ∀ x : S, Tendsto (fun n => poly (p n) x) atTop (𝓝 (g x))) :
    ∃ q, Tendsto p atTop (𝓝 q) := by
  have hk : LinearMap.ker (evalOn S) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro q hq
    by_contra hn
    apply hS
    refine measure_mono_null (fun x hx => ?_) (poly_zeros hn)
    exact congrFun hq ⟨x,hx⟩
  have he : Topology.IsClosedEmbedding (evalOn S) :=
    LinearMap.isClosedEmbedding_of_injective hk
  have ht : Tendsto (fun n => evalOn S (p n)) atTop (𝓝 g) := tendsto_pi_nhds.mpr h
  have hg : g ∈ range (evalOn S) :=
    he.isClosed_range.mem_of_tendsto ht (Eventually.of_forall fun n => mem_range_self _)
  obtain ⟨q,rfl⟩ := hg
  exact ⟨q,(he.isInducing.tendsto_nhds_iff).mpr ht⟩

theorem poly_continuous (x : Vel) : Continuous fun p : Coeff => poly p x := by
  unfold poly
  fun_prop

/-- An integrable exponential of such a polynomial is a Maxwellian. -/
theorem exp_poly_maxwell {p : Coeff} (h : Integrable (fun x : Vel => Real.exp (poly p x))) :
    ∃ m > (0:ℝ), ∃ u, ∃ θ > (0:ℝ), (fun x => Real.exp (poly p x)) = maxwellian m u θ := by
  obtain ⟨c,b,a⟩ := p
  have ha : a < 0 := by
    by_contra! hn
    have hi := h.add h.comp_neg
    have hc : Integrable (fun _ : Vel => 2 * Real.exp c) := by
      refine hi.mono' aestronglyMeasurable_const (Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      simp only [Pi.add_apply,poly,inner_neg_right,norm_neg]
      have h₁ := Real.add_one_le_exp (inner ℝ b x)
      have h₂ := Real.add_one_le_exp (-inner ℝ b x)
      have h₃ : 1 ≤ Real.exp (a*‖x‖^2) := Real.one_le_exp (by positivity)
      rw [Real.exp_add,Real.exp_add,Real.exp_add,Real.exp_add]
      have hs : 2 ≤ Real.exp (inner ℝ b x) + Real.exp (-inner ℝ b x) := by linarith
      calc 2 * Real.exp c ≤ (Real.exp (inner ℝ b x) + Real.exp (-inner ℝ b x)) * Real.exp c := by
            gcongr
        _ ≤ (Real.exp (inner ℝ b x) + Real.exp (-inner ℝ b x)) * Real.exp c *
            Real.exp (a*‖x‖^2) := le_mul_of_one_le_right (by positivity) h₃
        _ = _ := by ring
    rw [integrable_const_iff] at hc
    rcases hc with hc|hc
    · exact absurd hc (by positivity)
    · exact (measure_ne_top volume (univ : Set Vel)) (measure_univ_of_isAddLeftInvariant _)
  let θ := -1/(2*a)
  have hθ : 0 < θ := div_pos_of_neg_of_neg (by norm_num) (by linarith)
  let u := θ • b
  let C := (2 * Real.pi * θ) ^ (-3/2 : ℝ)
  have hC : 0 < C := by unfold C; positivity
  refine ⟨Real.exp (c + ‖u‖^2/(2*θ)) / C,by positivity,u,θ,hθ,?_⟩
  ext x
  change _ = Real.exp (c + ‖u‖^2/(2*θ)) / C * C * Real.exp (-‖x-u‖^2/(2*θ))
  rw [div_mul_cancel₀ _ hC.ne',← Real.exp_add]
  congr 1
  have hi : inner ℝ x u = θ * inner ℝ b x := by
    rw [real_inner_comm]
    simp only [u,real_inner_smul_left]
  rw [norm_sub_sq_real,hi]
  simp only [poly]
  have he : a = -1/(2*θ) := by
    unfold θ
    field_simp
  rw [he]
  field_simp
  ring

end Rest

end Kinetic
end
