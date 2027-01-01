module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacCasesTime
public import Kinetic.LandauChain

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic.Outside
open Unique Weak Graze Tail

variable {γ T : ℝ} {u : Density} {G : VectorField} {f : Path}

/-- A density in coordinates that are moved by a constant velocity. -/
def slide (a : Vel) (u : Density) : Density := fun v => u (v+a)

/-- The same move for the center of a pair. -/
def shiftPair (a : Vel) (z : Pair) : Pair := (z.1+a,z.2)

theorem shiftPair_preserving (a : Vel) : MeasurePreserving (shiftPair a) volume volume :=
  (measurePreserving_add_right (volume : Measure Vel) a).prod (MeasurePreserving.id _)

theorem shiftPair_emb (a : Vel) : MeasurableEmbedding (shiftPair a) :=
  ((Homeomorph.addRight a).prodCongr (Homeomorph.refl Vel)).measurableEmbedding

theorem shiftPair_cont (a : Vel) : Continuous (shiftPair a) := by unfold shiftPair; fun_prop

theorem slide_adm (a : Vel) (h : Admissible u) : Admissible (slide a u) ∧ mass (slide a u) = mass u ∧
    energy (slide a u) ≤ 2 * energy u + 2 * ‖a‖^2 * mass u := by
  have hm : Measurable (slide a u) := h.1.comp (measurable_id.add_const a)
  have h0 (v) : 0 ≤ slide a u v := h.2.1 _
  have hi : Integrable (slide a u) := h.2.2.1.comp_add_right a
  have he : Integrable (fun v => ‖v+a‖^2 * u (v+a)) := h.2.2.2.comp_add_right a
  have hdom := (he.const_mul 2).add (hi.const_mul (2*‖a‖^2))
  have hpt (v : Vel) : ‖v‖^2 * slide a u v ≤ 2 * (‖v+a‖^2 * u (v+a)) + 2*‖a‖^2 * slide a u v := by
    have h₁ : ‖v‖^2 ≤ 2*‖v+a‖^2 + 2*‖a‖^2 := by
      have h₂ : ‖v‖ ≤ ‖v+a‖ + ‖a‖ := by simpa using norm_sub_le (v+a) a
      nlinarith [norm_nonneg v,norm_nonneg (v+a),norm_nonneg a,sq_nonneg (‖v+a‖-‖a‖)]
    have := mul_le_mul_of_nonneg_right h₁ (h0 v)
    change ‖v‖^2 * slide a u v ≤ 2 * (‖v+a‖^2 * slide a u v) + _
    linarith
  have hs : Integrable (fun v => ‖v‖^2 * slide a u v) := hdom.mono' ((by fun_prop : Measurable fun v : Vel => ‖v‖^2).mul hm).aestronglyMeasurable
    (ae_of_all _ fun v => by rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (h0 v))]; exact hpt v)
  refine ⟨⟨hm,h0,hi,hs⟩,integral_add_right_eq_self u a,?_⟩
  refine (integral_mono hs hdom hpt).trans ?_
  refine (integral_add (he.const_mul 2) (hi.const_mul (2*‖a‖^2))).le.trans (le_of_eq ?_)
  rw [integral_const_mul,integral_const_mul]
  have e₁ : (∫ v, ‖v+a‖^2 * u (v+a)) = energy u := integral_add_right_eq_self (fun v => ‖v‖^2 * u v) a
  have e₂ : (∫ v, slide a u v) = mass u := integral_add_right_eq_self u a
  rw [e₁,e₂]

theorem slide_entropy (a : Vel) (h : EntropyFinite u) : EntropyFinite (slide a u) :=
  Integrable.comp_add_right (f := fun v => u v * Real.log (u v)) h a

theorem slide_pair (a : Vel) (u : Density) (z : Pair) :
    pairValue (slide a u) z.1 z.2 = pairValue u (shiftPair a z).1 (shiftPair a z).2 := by
  unfold pairValue slide shiftPair
  congr 2 <;> module

theorem slide_gradient (a : Vel) (h : AngularGradient u G) : AngularGradient (slide a u) (G ∘ shiftPair a) := by
  obtain ⟨h₁,h₂,h₃⟩ := h
  have hp := shiftPair_preserving a
  have hc := shiftPair_cont a
  have hoff : shiftPair a ⁻¹' offAxis = offAxis := rfl
  refine ⟨fun z hz => ?_,?_,fun φ hφ hφc hφs i => ?_⟩
  · obtain ⟨t,ht,hi⟩ := h₁ (shiftPair a z) hz
    refine ⟨shiftPair a ⁻¹' t,?_,?_⟩
    · have := (hc.continuousWithinAt (s := offAxis) (x := z)).tendsto_nhdsWithin
        (fun x (hx : x ∈ offAxis) => (show shiftPair a x ∈ offAxis from hx))
      exact this ht
    · have hr := hp.restrict_preimage_emb (shiftPair_emb a) t |>.integrable_comp_of_integrable hi
      exact hr
  · filter_upwards [hp.quasiMeasurePreserving.ae h₂] with z hz h0
    rw [slide_pair] at h0
    exact hz h0
  · let χ (z : Pair) : ℝ := φ (z - (a,0))
    have hχ : ContDiff ℝ ∞ χ := hφ.comp (contDiff_id.sub contDiff_const)
    have hχc : HasCompactSupport χ := hφc.comp_homeomorph (Homeomorph.subRight ((a,0) : Pair))
    have hχs : tsupport χ ⊆ offAxis := by
      intro z hz
      have h₄ : z - (a,0) ∈ tsupport φ := by
        have := tsupport_comp_subset_preimage φ (f := fun z : Pair => z - (a,0)) (by fun_prop) hz
        exact this
      have h₅ := hφs h₄
      change z.2 - 0 ≠ 0 at h₅
      rwa [sub_zero] at h₅
    have hback (z : Pair) : χ (shiftPair a z) = φ z := by
      simp only [χ,shiftPair]
      congr 1
      exact Prod.ext (by simp) (by simp)
    have hrot (z : Pair) : rotationD χ (shiftPair a z) i = rotationD φ z i := by
      change fderiv ℝ χ (shiftPair a z) (0,tangent i (shiftPair a z).2) = fderiv ℝ φ z (0,tangent i z.2)
      have h₄ : fderiv ℝ χ (shiftPair a z) = fderiv ℝ φ (shiftPair a z - (a,0)) := fderiv_comp_sub _
      have h₅ : shiftPair a z - (a,0) = z := Prod.ext (by simp [shiftPair]) (by simp [shiftPair])
      rw [h₄,h₅]
      rfl
    have hint (F : Pair → ℝ) : (∫ z, F (shiftPair a z)) = ∫ z, F z :=
      hp.integral_comp (shiftPair_emb a) F
    have := h₃ χ hχ hχc hχs i
    rw [← hint fun z => G z i * χ z,← hint fun z => pairValue u z.1 z.2 * rotationD χ z i] at this
    simp only [hback,hrot,← slide_pair] at this
    exact this

theorem slide_production (a : Vel) (h : AngularGradient u G) : productionL γ (slide a u) = productionL γ u := by
  rw [production_eq_of_gradient h,production_eq_of_gradient (slide_gradient a h)]
  unfold productionWith
  congr 1
  have := (shiftPair_preserving a).lintegral_comp_emb (shiftPair_emb a)
    fun z : Pair => ENNReal.ofReal (‖z.2‖ ^ γ) * quadratic ‖G z‖ (pairValue u z.1 z.2)
  rw [← this]
  refine lintegral_congr fun z => ?_
  rw [slide_pair]
  rfl

theorem slide_test (a : Vel) (φ : Density) (z : Pair) : testL (slide (-a) φ) (shiftPair a z) = testL φ z := by
  have e : Function.uncurry (pairTest (slide (-a) φ)) = fun x : Pair => Function.uncurry (pairTest φ) (x - (a,0)) := by
    funext x
    simp only [Function.uncurry,pairTest,slide]
    congr 2 <;> simp only [Prod.fst_sub,Prod.snd_sub,sub_zero] <;> module
  have h₅ : shiftPair a z - (a,0) = z := Prod.ext (by simp [shiftPair]) (by simp [shiftPair])
  unfold testL rotationD
  rw [e]
  congr 1
  funext i
  have h₄ : fderiv ℝ (fun x : Pair => Function.uncurry (pairTest φ) (x - (a,0))) (shiftPair a z) =
      fderiv ℝ (Function.uncurry (pairTest φ)) (shiftPair a z - (a,0)) := fderiv_comp_sub _
  rw [h₄,h₅]
  rfl

/-- H-solutions of the Landau equation in moved coordinates. -/
theorem slide_solution (a : Vel) (h : HSolL γ f T) : HSolL γ (fun t => slide a (f t)) T := by
  obtain ⟨⟨hT,hm,ha,M,hM⟩,h0,hfin,G,hG,hc⟩ := h
  have hT0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hT.le⟩
  refine ⟨⟨hT,?_,fun t ht => (slide_adm a (ha t ht)).1,M + 2*M + 2*‖a‖^2*M,fun t ht => ?_⟩,slide_entropy a h0,?_,
    fun t => G t ∘ shiftPair a,hG.mono fun t ht => slide_gradient a ht,fun s t hs hst ht φ hφ => ?_⟩
  · exact hm.comp (measurable_fst.prodMk (measurable_snd.add_const a))
  · obtain ⟨-,h₁,h₂⟩ := slide_adm a (ha t ht)
    have h₃ := hM t ht
    have h₄ := mass_nn (ha t ht)
    have h₅ := energy_nn (ha t ht)
    rw [h₁]
    have h₆ : ‖a‖^2 * mass (f t) ≤ ‖a‖^2 * M := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    linarith
  · refine lt_of_le_of_lt (le_of_eq ?_) hfin
    refine lintegral_congr_ae ?_
    filter_upwards [hG] with t ht
    exact slide_production a ht
  · have hχ : IsTest (slide (-a) φ) :=
      ⟨hφ.1.comp (contDiff_id.add contDiff_const),hφ.2.comp_homeomorph (Homeomorph.addRight (-a))⟩
    obtain ⟨h₁,h₂⟩ := hc s t hs hst ht _ hχ
    have hp := shiftPair_preserving a
    have hin (τ : ℝ) (z : Pair) : inner ℝ (naturalL γ (fun t => G t ∘ shiftPair a) τ z) (testL φ z) =
        inner ℝ (naturalL γ G τ (shiftPair a z)) (testL (slide (-a) φ) (shiftPair a z)) := by
      rw [slide_test]
      rfl
    constructor
    · have hpp : MeasurePreserving (fun p : ℝ × Pair => (p.1,shiftPair a p.2)) ((volume.restrict (Ioc s t)).prod volume)
          ((volume.restrict (Ioc s t)).prod volume) := (MeasurePreserving.id _).prod hp
      refine (hpp.integrable_comp_of_integrable h₁).congr (ae_of_all _ fun p => ?_)
      exact (hin p.1 p.2).symm
    · have e₁ : (∫ v, φ v * (slide a (f t) v - slide a (f s) v)) = ∫ v, slide (-a) φ v * (f t v - f s v) := by
        rw [← integral_add_right_eq_self (fun v => slide (-a) φ v * (f t v - f s v)) a]
        refine integral_congr_ae (ae_of_all _ fun v => ?_)
        simp only [slide,add_neg_cancel_right]
      rw [e₁,h₂]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun τ => ?_)
      simp only [hin]
      exact (hp.integral_comp (shiftPair_emb a)
        fun z => inner ℝ (naturalL γ G τ z) (testL (slide (-a) φ) z)).symm

theorem slide_cancel (a : Vel) {f g : Density} (h : slide a f =ᵐ[volume] slide a g) : f =ᵐ[volume] g := by
  have := (measurePreserving_add_right (volume : Measure Vel) (-a)).quasiMeasurePreserving.ae_eq_comp h
  filter_upwards [this] with v hv
  simpa [slide] using hv

theorem slide_congr (a : Vel) {f g : Density} (h : f =ᵐ[volume] g) : slide a f =ᵐ[volume] slide a g :=
  (measurePreserving_add_right (volume : Measure Vel) a).quasiMeasurePreserving.ae_eq_comp h

end Kinetic.Outside
end
