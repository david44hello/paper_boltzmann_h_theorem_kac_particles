module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.LandauApproxLimit
public import Kinetic.LandauFar

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic


section
variable {a r : ℝ} {F U G : Pair → ℝ} {i : Fin 3}
    {d : ℕ → ℝ}

theorem outer_scalar_ae (ha : 0 < a) (hu : a ≤ 4)
    (hf : Integrable F) (hm : Measurable F) (hp : ∀ z, 0 ≤ F z) (he : evenPair F)
    (hU : Measurable U) (hG : Measurable G)
    (hfin : scalarAction a F U < ⊤) (hD : scalarAction (-a) F G < ⊤)
    (hrep : ∀ δ, 0 < δ → angularSmooth δ i F = pairSmoothed δ G)
    (hpres : ∀ δ, 0 < δ → scalarAction (-a) (pairSmoothed δ F) (angularSmooth δ i F) ≤
      ENNReal.ofReal (preservationConstant 1) * scalarAction (-a) F G)
    (hd : ∀ n, 0 < d n) (hr : ∀ n, d n ≤ r) (ht : Tendsto d atTop (𝓝 0))
    (h₁ : ∀ᵐ z, Tendsto (fun n => pairSmoothed (d n) F z) atTop (𝓝 (F z)))
    (h₂ : ∀ᵐ z, Tendsto (fun n => pairSmoothed (d n) (outerFlux r U) z)
      atTop (𝓝 (outerFlux r U z)))
    (h₃ : ∀ᵐ z, Tendsto (fun n => pairSmoothed (d n) G z) atTop (𝓝 (G z))) :
    Tendsto (fun n => ∫ z, smoothScalarWork (d n) i F (outerFlux r U) z)
      atTop (𝓝 (scalarIntegral F G (outerFlux r U))) := by
  let V := outerFlux r U
  let R := LinearIsometryEquiv.refl ℝ Vel
  have hw := radialPower_weight a
  have hv : Measurable V := outerFlux_measurable hU r
  have hv' : scalarAction a F V < ⊤ := (cut_action r U F (radialPower a) R).2.trans_lt hfin
  have hg : Integrable (scalarField a F V) := (scalarField_integral hm hv hv').1
  have hc : 0 < farConstant 1 := by unfold farConstant; positivity
  have hc' : 0 ≤ preservationConstant 1 := by unfold preservationConstant; positivity
  have hq n := scalar_field_preserved (hd n) hm hD (hpres _ (hd n))
  have hf' n := (smooth_scalar_bound ha hu (hd n) hf hm hp he hv hv' hD i (hpres _ (hd n))).1
  refine pair_limit (f := fun n => smoothScalarWork (d n) i F V)
    (F := scalarWork F G V) (d := fun n =>
      scalarField (-a) (pairSmoothed (d n) F) (angularSmooth (d n) i F))
    (g := fun n => actionMajorant (d n) 1 R (radialPower a) F V)
    (G := fun z => farConstant 1 * scalarField a F V z)
    hf' (scalar_work_cs hm hp hv hm hG (fun _ => le_rfl) hv' hD).1
    (fun n => actionMajorant_integrable (hd n) hw hm hv hv') (hg.const_mul _)
    (fun n => (hq n).1) (fun n => actionMajorant_nonneg (hd n))
    (fun z => mul_nonneg hc.le ENNReal.toReal_nonneg) (fun n z => ENNReal.toReal_nonneg)
    (mul_nonneg hc' ENNReal.toReal_nonneg) (fun n => (hq n).2)
    (fun n => pair_norm_pos.mono fun x hx => far_scalar_work ha hu (hd n) (hr n)
      hf hm hp he hU hfin i x hx) ?_ ?_ (actionMajorant_limit hw hm hv hv' hd ht)
  · filter_upwards [scalarField_zero hm hp hv hv'] with z hz
    intro h
    rw [scalarWork,hz.1 ((mul_eq_zero.mp h).resolve_left hc.ne'),zero_mul]
  · filter_upwards [action_support hw hp hm hv hv',h₁,h₂,h₃] with z hz h1 h2 h3
    intro h
    have hx := (hz.2 h).1
    refine (h2.mul (h3.div h1 hx.ne')).congr' (Eventually.of_forall fun n => ?_)
    have hv₁ := rotation_outer_integrable hw ha (hd n) hf hm hp hU hfin
    have hv₂ := rotation_outer_integrable hw ha ((hd n).trans_le (hr n)) hf hm hp hU hfin
    simp only [smoothScalarWork,scalarWork,Function.uncurry, V, hrep _ (hd n),
      (cut_smoothing (hr n) (hd n) hv₁ hv₂ z.1 z.2).1,pairSmoothed,Pi.div_apply]

theorem outer_scalar_limit (ha : 0 < a) (hu : a ≤ 4)
    (hf : Integrable F) (hm : Measurable F) (hp : ∀ z, 0 ≤ F z) (he : evenPair F)
    (hU : Measurable U) (hG : Measurable G)
    (hfin : scalarAction a F U < ⊤) (hD : scalarAction (-a) F G < ⊤)
    (hrep : ∀ δ, 0 < δ → angularSmooth δ i F = pairSmoothed δ G)
    (hpres : ∀ δ, 0 < δ → scalarAction (-a) (pairSmoothed δ F) (angularSmooth δ i F) ≤
      ENNReal.ofReal (preservationConstant 1) * scalarAction (-a) F G)
    (hd : ∀ n, 0 < d n) (hr : ∀ n, d n ≤ r) (ht : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z, smoothScalarWork (d n) i F (outerFlux r U) z)
      atTop (𝓝 (scalarIntegral F G (outerFlux r U))) := by
  have hv := rotation_outer_integrable (radialPower_weight a) ha
    ((hd 0).trans_le (hr 0)) hf hm hp hU hfin
  have hv' := outerFlux_measurable hU r
  refine Filter.tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨φ,hφ,h₁⟩ := l1_ae_subseq (μ := volume)
    (fun n => (smoothed_pair_mass (hd (ns n)) hf).1) hf
    (smoothPair_L1 hf hm (fun n => hd (ns n)) (ht.comp hns))
  have ht' := (ht.comp hns).comp hφ.tendsto_atTop
  obtain ⟨ψ,hψ,h₂⟩ := l1_ae_subseq (μ := volume)
    (fun n => (smoothed_pair_mass (hd (ns (φ n))) hv).1) hv
    (smoothPair_L1 hv hv' (fun n => hd (ns (φ n))) ht')
  have ht'' := ht'.comp hψ.tendsto_atTop
  obtain ⟨χ,hχ,h₃⟩ := angular_ae_subsequence ha hu hf hm hp hG hD
    (d := fun n => d (ns (φ (ψ n)))) (fun _ => hd _) ht''
  refine ⟨φ ∘ ψ ∘ χ, outer_scalar_ae (d := fun n => d (ns (φ (ψ (χ n))))) ha hu
    hf hm hp he hU hG hfin hD hrep hpres (fun _ => hd _) (fun _ => hr _)
      (ht''.comp hχ.tendsto_atTop) ?_ ?_ h₃⟩
  · filter_upwards [h₁] with z hz
    exact (hz.comp hψ.tendsto_atTop).comp hχ.tendsto_atTop
  · filter_upwards [h₂] with z hz
    exact hz.comp hχ.tendsto_atTop

end

end Kinetic
end
