module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.SpinCosts
public import Kinetic.FoldIntegral

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic


theorem folded_meas {b : ℝ → ℝ} (hb : Measurable b) : Measurable (folded b) :=
  Measurable.ite (measurableSet_le measurable_id measurable_const)
    (hb.add (hb.comp (measurable_const.sub measurable_id))) measurable_const

theorem folded_nonneg {b : ℝ → ℝ} (hb : Angular b) {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) :
    0 ≤ folded b θ := by
  unfold folded
  split
  · exact add_nonneg (hb.2.1 θ hθ)
      (hb.2.1 _ ⟨by linarith [hθ.2],by linarith [hθ.1]⟩)
  · exact le_rfl

theorem rate_nonneg (γ : ℝ) (b : ℝ → ℝ) (z : Collision) :
    0 ≤ rateAt (power γ b) z :=
  mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (le_max_left _ _)

theorem folded_rate {b : ℝ → ℝ} (hb : Angular b) (γ : ℝ) {z : Collision}
    (hz : goodAngle (impact z)) :
    rateAt (power γ (folded b)) z = merge (rateAt (power γ b)) z := by
  have hi := hb.2.1 _ hz.1
  have hj := hb.2.1 (Real.pi-impact z) ⟨by linarith [hz.1.2],by linarith [hz.1.1]⟩
  have h (g : ℝ → ℝ) (w : Collision) : rateAt (power γ g) w =
      ‖w.1.2‖^γ * max 0 (g (impact w)) := rfl
  rw [merge,h,h,h,impact_reverse,max_eq_right (folded_nonneg hb hz.1),max_eq_right hi,
    max_eq_right hj,folded]
  split
  · rw [mul_add]
    rfl
  · rw [mul_zero]

theorem folded_cost {b : ℝ → ℝ} (hb : Angular b) (γ : ℝ) {f : Path} (U : Flux)
    {τ : ℝ} (hf : Admissible (f τ)) {z : Collision} (hz : goodAngle (impact z)) :
    cost (power γ (folded b)) f (mergeFlux U) τ z ≤ merge (cost (power γ b) f U τ) z := by
  let M := logMean (incoming (f τ) z) (outgoing (f τ) z)
  have hn : 0 ≤ M := mean_nonneg (mul_nonneg (hf.2.1 _) (hf.2.1 _))
    (mul_nonneg (hf.2.1 _) (hf.2.1 _))
  have hi : incoming (f τ) (reverseOut z) = incoming (f τ) z := rfl
  simp only [cost,mobility,folded_rate hb γ hz,mergeFlux,merge,outgoing_reverse,hi]
  split
  · rw [add_mul]
    exact quadratic_fold (mul_nonneg (rate_nonneg _ _ _) hn) (mul_nonneg (rate_nonneg _ _ _) hn)
  · simp [quadratic]

theorem folded_heat {b : ℝ → ℝ} (hb : Angular b) (γ : ℝ) (f : Path) (τ : ℝ)
    {z : Collision} (hz : goodAngle (impact z)) :
    heat (power γ (folded b)) f τ z = merge (heat (power γ b) f τ) z := by
  have hi : incoming (f τ) (reverseOut z) = incoming (f τ) z := rfl
  simp only [heat,folded_rate hb γ hz,merge,outgoing_reverse,hi]
  split
  · exact diss_fold (rate_nonneg _ _ _) (rate_nonneg _ _ _) _ _
  · simp [diss]

def preparedAt (a : ℝ) (b c : ℝ → ℝ) (f : Path) (U V : Flux) (τ : ℝ) : Prop :=
  ((∫⁻ z, cost (power (-a) c) f V τ z ∂collisionLaw) ≤
    ∫⁻ z, cost (power (-a) b) f U τ z ∂collisionLaw) ∧
  ((∫⁻ z, heat (power (-a) c) f τ z ∂collisionLaw) ≤
    ∫⁻ z, heat (power (-a) b) f τ z ∂collisionLaw) ∧
  ∀ J : Collision → ℝ, (∀ z, J (reverseOut z) = J z) →
    Integrable (fun z => U τ z * J z) collisionLaw →
    Integrable (fun z => V τ z * J z) collisionLaw ∧
    (∫ z, V τ z * J z ∂collisionLaw) = ∫ z, U τ z * J z ∂collisionLaw

theorem prepare_curve {a T : ℝ} {b : ℝ → ℝ} {f : Path} {U : Flux}
    (hb : Angular b) (h : CurveB (power (-a) b) f U T) :
    ∃ c V, Angular c ∧ ComparableAngular c ∧ Measurable (Function.uncurry V) ∧
      ∀ᵐ τ ∂volume.restrict (Ioc 0 T), preparedAt a b c f U V τ := by
  rcases hb.2.2 with hc | hc
  · exact ⟨b,U,hb,hc,h.2.1,ae_of_all _ fun τ => ⟨le_rfl,le_rfl,fun _ _ hi => ⟨hi,rfl⟩⟩⟩
  have hfold : Angular (folded b) :=
    ⟨folded_meas hb.1, fun _ hθ => folded_nonneg hb hθ, Or.inl hc⟩
  refine ⟨folded b,mergeFlux U,hfold,hc,merge_measurable h.2.1,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
  have hf := h.1.2.2.1 τ ⟨hτ.1.le,hτ.2⟩
  have hc' := slice_measurable (measurable_cost (γ := -a) hb h.1.2.1 h.2.1) τ
  have hh := slice_measurable (measurable_heat (γ := -a) hb h.1.2.1) τ
  refine ⟨?_,?_,?_⟩
  · exact (lintegral_mono_ae (impact_regular.mono fun _ hz =>
      folded_cost hb (-a) U hf hz)).trans_eq (lintegral_merge hc')
  · exact ((lintegral_congr_ae (impact_regular.mono fun _ hz =>
      folded_heat hb (-a) f τ hz)).trans (lintegral_merge hh)).le
  · intro J he hi
    rw [merge_pairing U τ he]
    exact integral_merge hi

end Kinetic
end
