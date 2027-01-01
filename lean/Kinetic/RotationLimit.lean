module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.PairLimit
public import Kinetic.ActionApproximation
public import Kinetic.SubseqL1

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

section
variable {δ : ℕ → ℝ} {r a B : ℝ} {w : Vel → ℝ} {F U : Pair → ℝ} {R : Vel ≃ₗᵢ[ℝ] Vel}

theorem outer_work_ae (hw : PowerWeight a B w) (ha : 0 < a) (hu : a ≤ 4)
    (hf : Integrable F) (hm : Measurable F) (hp : ∀ z, 0 ≤ F z) (he : evenPair F)
    (hU : Measurable U) (hfin : rotA R w F U < ⊤) (hD : rotD R w F < ⊤)
    (hd : ∀ n, 0 < δ n) (hr : ∀ n, δ n ≤ r) (ht : Tendsto δ atTop (𝓝 0))
    (h₁ : ∀ᵐ z, Tendsto (fun n => pairSmoothed (δ n) F z) atTop (𝓝 (F z)))
    (h₂ : ∀ᵐ z, Tendsto (fun n => pairSmoothed (δ n) (outerFlux r U) z)
      atTop (𝓝 (outerFlux r U z))) :
    Tendsto (fun n => smoothWork (δ n) R F (outerFlux r U))
      atTop (𝓝 (rotationWork R F (outerFlux r U))) := by
  let V := outerFlux r U
  have hv : Measurable V := outerFlux_measurable hU r
  have hv' : rotA R w F V < ⊤ := (cut_action r U F w R).2.trans_lt hfin
  have hg : Integrable (actionField R w F V) := (real_action hm hv hw.measurable hv').2
  have hc : 0 ≤ farConstant B := by unfold farConstant; positivity
  have hc' : 0 ≤ preservationConstant B := by unfold preservationConstant; positivity
  have hq (n) := dissipField_bound hw ha hu (hd n) hf hm hp he hD
  have hf' (n) := (smoothed_work_uniform hw ha hu (hd n) hf hm hp he hv hv' hD).1
  refine pair_limit (f := fun n => smoothedPairing (δ n) R F V)
    (F := rotationPairing R F V) (d := fun n => dissipField R w (pairSmoothed (δ n) F))
    (g := fun n => actionMajorant (δ n) B R w F V)
    (G := fun z => farConstant B * actionField R w F V z)
    hf' (rotation_work_integrable hw hm hp hv hv' hD)
    (fun n => actionMajorant_integrable (hd n) hw hm hv hv') (hg.const_mul _)
    (fun n => (hq n).1) (fun n => actionMajorant_nonneg (hd n))
    (fun z => mul_nonneg hc ENNReal.toReal_nonneg) (fun n z => ENNReal.toReal_nonneg)
    (mul_nonneg hc' ENNReal.toReal_nonneg) (fun n => (hq n).2)
    (fun n => cut_majorization hw ha hu (hd n) (hr n) hf hm hp he hU hfin)
    ((action_support hw hp hm hv hv').mono fun _ hz => hz.1) ?_
    (actionMajorant_limit hw hm hv hv' hd ht)
  have hx (n : ℕ) := smoothed_far_eq hw ha (hd n) (hr n) hf hm hp hU hfin
  unfold V
  simp_rw [hx]
  exact far_pointwise hw hp hm hv hv' h₁ h₂

theorem outer_work_limit (hw : PowerWeight a B w) (ha : 0 < a) (hu : a ≤ 4)
    (hf : Integrable F) (hm : Measurable F) (hp : ∀ z, 0 ≤ F z) (he : evenPair F)
    (hU : Measurable U) (hfin : rotA R w F U < ⊤) (hD : rotD R w F < ⊤)
    (hd : ∀ n, 0 < δ n) (hr : ∀ n, δ n ≤ r) (ht : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => smoothWork (δ n) R F (outerFlux r U))
      atTop (𝓝 (rotationWork R F (outerFlux r U))) := by
  have hv := rotation_outer_integrable hw ha ((hd 0).trans_le (hr 0)) hf hm hp hU hfin
  have hv' := outerFlux_measurable hU r
  refine Filter.tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨φ,hφ,h₁⟩ := l1_ae_subseq (μ := volume)
    (fun n => (smoothed_pair_mass (hd (ns n)) hf).1) hf
    (smoothPair_L1 hf hm (fun n => hd (ns n)) (ht.comp hns))
  have ht' := (ht.comp hns).comp hφ.tendsto_atTop
  obtain ⟨ψ,hψ,h₂⟩ := l1_ae_subseq (μ := volume)
    (fun n => (smoothed_pair_mass (hd (ns (φ n))) hv).1) hv
    (smoothPair_L1 hv hv' (fun n => hd (ns (φ n))) ht')
  refine ⟨φ ∘ ψ, outer_work_ae (δ := fun n => δ (ns (φ (ψ n)))) hw ha hu hf hm hp he
    hU hfin hD (fun _ => hd _) (fun _ => hr _) (ht'.comp hψ.tendsto_atTop) ?_ h₂⟩
  filter_upwards [h₁] with z hz
  exact hz.comp hψ.tendsto_atTop

/-- The fixed rotation limit in the proof of Theorem 3.2. -/
theorem rotation_work_limit (hw : PowerWeight a B w) (ha : 0 < a) (hu : a ≤ 4)
    (hf : Integrable F) (hm : Measurable F) (hp : ∀ z, 0 ≤ F z) (he : evenPair F)
    (hU : Measurable U) (hfin : rotA R w F U < ⊤) (hD : rotD R w F < ⊤)
    (hd : ∀ n, 0 < δ n) (ht : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => smoothWork (δ n) R F U) atTop (𝓝 (rotationWork R F U)) := by
  refine cut_work_limit hw ha hu hf hm hp he hU hfin hD hd ht ?_
  intro r hr
  let d : ℕ → ℝ := fun n => min (δ n) r
  have heq : d =ᶠ[atTop] δ := by
    filter_upwards [ht.eventually (gt_mem_nhds hr)] with n hn
    exact min_eq_left hn.le
  have h := outer_work_limit (δ := d) hw ha hu hf hm hp he hU hfin hD
    (fun n => lt_min (hd n) hr) (fun n => min_le_right _ r) (ht.congr' heq.symm)
  exact h.congr' (heq.mono fun n hn => by rw [hn])

end

end Kinetic
end
