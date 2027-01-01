module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.FrameAverage
public import Kinetic.ProjectionSection
public import Kinetic.AxisProjection
public import Kinetic.ProjectionToP

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic


attribute [local instance] frame_topological

def halfDrop (e x : Vel) : ℝ := (1-inner ℝ e x)/2

theorem halfDrop_mem {e x : Vel} (he : ‖e‖ = 1) (hx : ‖x‖ = 1) :
    halfDrop e x ∈ Icc 0 1 := by
  have h := abs_real_inner_le_norm e x
  rw [he,hx,one_mul,abs_le] at h
  unfold halfDrop
  constructor <;> linarith

theorem halfDrop_meas (e : Vel) : Measurable (halfDrop e) := by
  unfold halfDrop
  fun_prop

theorem sphere_drop {e : Vel} (he : ‖e‖ = 1) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ σ : Direction, g (halfDrop e σ.val) ∂sphereLaw) =
      ∫⁻ p in Ioo (0:ℝ) 1, g p := by
  have hm : Measurable (fun u : ℝ => g ((1-u)/2)) := hg.comp (by fun_prop)
  exact (sphere_projection e he hm).trans (cosine_to_p hg)

theorem averaged_projection {e : Vel} (he : ‖e‖ = 1) {G : Vel → ℝ≥0∞} (hG : Measurable G) :
    ∃ g : ℝ → ℝ≥0∞, Measurable g ∧
      ∀ x : Vel, ‖x‖ = 1 → fixingAvg e G x = g (halfDrop e x) := by
  obtain ⟨v,hv,hs⟩ := axis_section he
  refine ⟨fixingAvg e G ∘ v, (fixingAvg_measurable e hG).comp hv, ?_⟩
  intro x hx
  obtain ⟨hn,hi⟩ := hs _ (halfDrop_mem he hx)
  refine fixingAvg_eq (e := e) (hx.trans hn.symm) ?_ G
  unfold halfDrop at *
  linarith

theorem fixingAvg_integral {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {y : X → Vel} (hy : Measurable y) {w : X → ℝ≥0∞} (hw : Measurable w)
    (e : Vel) (G : Vel → ℝ≥0∞) (hG : Measurable G)
    (hinv : ∀ S : Vel ≃ₗᵢ[ℝ] Vel, S e = e →
      (∫⁻ x, w x * G (S (y x)) ∂μ) = ∫⁻ x, w x * G (y x) ∂μ) :
    (∫⁻ x, w x * fixingAvg e G (y x) ∂μ) = ∫⁻ x, w x * G (y x) ∂μ := by
  have h₁ : Measurable (fun p : X × fixing e => G (frameAction p.2.val⁻¹ (y p.1))) :=
    hG.comp (continuous_inverse_frame.measurable.comp
      ((measurable_subtypeVal.comp measurable_snd).prodMk (hy.comp measurable_fst)))
  have h₂ := (hw.comp measurable_fst).mul h₁
  have h₃ (x : X) : Measurable (fun g : fixing e => G (frameAction g.val⁻¹ (y x))) :=
    h₁.comp (measurable_const.prodMk measurable_id)
  have h₄ (g : fixing e) : frameAction g.val⁻¹ e = e := fixing_apply g⁻¹
  unfold fixingAvg
  calc
    _ = ∫⁻ x, ∫⁻ g : fixing e, w x * G (frameAction g.val⁻¹ (y x))
        ∂normalizedHaar (fixing e) ∂μ :=
      lintegral_congr (fun x => (lintegral_const_mul _ (h₃ x)).symm)
    _ = ∫⁻ g : fixing e, ∫⁻ x, w x * G (frameAction g.val⁻¹ (y x)) ∂μ
        ∂normalizedHaar (fixing e) := lintegral_lintegral_swap h₂.aemeasurable
    _ = _ := by simp_rw [fun g => hinv _ (h₄ g)]; simp

theorem match_projection {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {y : X → Vel} (hy : Measurable y) (hn : ∀ x, ‖y x‖ = 1)
    {e : Vel} (he : ‖e‖ = 1) {b : ℝ → ℝ≥0∞} (hb : Measurable b)
    (hinv : ∀ S : Vel ≃ₗᵢ[ℝ] Vel, S e = e → ∀ G : Vel → ℝ≥0∞, Measurable G →
      (∫⁻ x, G (S (y x)) ∂μ) = ∫⁻ x, G (y x) ∂μ)
    (hp : ∀ g : ℝ → ℝ≥0∞, Measurable g → (∫⁻ x, g (halfDrop e (y x)) ∂μ) =
      ∫⁻ p in Ioo (0:ℝ) 1, b p * g p)
    {G : Vel → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ x, G (y x) ∂μ) = ∫⁻ σ : Direction, b (halfDrop e σ.val) * G σ.val ∂sphereLaw := by
  letI : IsProbabilityMeasure sphereLaw := ⟨sphere_univ⟩
  obtain ⟨g,hg,heq⟩ := averaged_projection he hG
  have hx := fixingAvg_integral (μ := μ) hy (w := fun _ => 1) measurable_const e G hG
    (fun S hS => by simp only [one_mul,hinv S hS G hG])
  simp only [one_mul] at hx
  have hw := hb.comp (halfDrop_meas e)
  have hv : ∀ S : Vel ≃ₗᵢ[ℝ] Vel, S e = e →
      (∫⁻ σ : Direction, b (halfDrop e σ.val) * G (S σ.val) ∂sphereLaw) =
      ∫⁻ σ : Direction, b (halfDrop e σ.val) * G σ.val ∂sphereLaw := by
    intro S hS
    refine Eq.trans (lintegral_congr ?_) (sphere_isometry S (hw.mul hG))
    intro σ
    have hsi : inner ℝ e (S σ.val) = inner ℝ e σ.val := by
      simpa only [hS] using S.inner_map_map e σ.val
    simp only [Pi.mul_apply,Function.comp_apply,halfDrop,hsi]
  have hσ := fixingAvg_integral (μ := sphereLaw) (y := fun σ : Direction => σ.val)
    measurable_subtypeVal (w := fun σ => b (halfDrop e σ.val)) (hw.comp measurable_subtypeVal)
    e G hG hv
  rw [← hx,← hσ]
  simp_rw [fun x => heq (y x) (hn x),fun σ : Direction => heq σ.val
    (mem_sphere_zero_iff_norm.mp σ.property)]
  exact (hp g hg).trans (sphere_drop he (hb.mul hg)).symm

end Kinetic
end
