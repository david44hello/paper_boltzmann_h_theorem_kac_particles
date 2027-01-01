module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.LandauOuter
public import Kinetic.WidthWork

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

def smoothScalarIntegral (δ : ℝ) (i : Fin 3) (F U : Pair → ℝ) :=
  ∫ z, smoothScalarWork δ i F U z

section
variable {δ r a : ℝ} {F G U : Pair → ℝ} {i : Fin 3}

theorem cut_scalar_bound (hm : Measurable F)
    (hp : ∀ z, 0 ≤ F z) (hU : Measurable U) (hG : Measurable G)
    (hfin : scalarAction a F U < ⊤) (hD : scalarAction (-a) F G < ⊤) (r : ℝ) :
    |scalarIntegral F G U - scalarIntegral F G (outerFlux r U)| ≤
      workError 1 (scalarAction (-a) F G) (scalarAction a F (innerFlux r U)) := by
  have hbnd (V) (hv : Measurable V) (hi : scalarAction a F V < ⊤) :=
    scalar_work_cs hm hp hv hm hG (fun _ => le_rfl) hi hD
  have hc := cut_action r U F (radialPower a) (LinearIsometryEquiv.refl ℝ Vel)
  have h1 := hbnd U hU hfin
  have h2 := hbnd _ (outerFlux_measurable hU r) (hc.2.trans_lt hfin)
  have h3 := hbnd _ (innerFlux_measurable hU r) (hc.1.trans_lt hfin)
  have eq : scalarIntegral F G U - scalarIntegral F G (outerFlux r U) =
      scalarIntegral F G (innerFlux r U) := by
    unfold scalarIntegral
    rw [← integral_sub h1.1 h2.1]
    apply integral_congr_ae
    filter_upwards with z
    simp [scalarWork, innerFlux, sub_mul]
  rw [eq]
  exact (sqrt_work_bound h3.2).trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))

theorem cut_smooth_scalar_bound (ha : 0 < a) (hu : a ≤ 4) (hd : 0 < δ) (hr : δ ≤ r)
    (hf : Integrable F) (hm : Measurable F) (hp : ∀ z, 0 ≤ F z) (he : evenPair F)
    (hU : Measurable U) (hfin : scalarAction a F U < ⊤) (hD : scalarAction (-a) F G < ⊤)
    (hl : scalarAction (-a) (pairSmoothed δ F) (angularSmooth δ i F) ≤
      ENNReal.ofReal (preservationConstant 1) * scalarAction (-a) F G) :
    |smoothScalarIntegral δ i F U - smoothScalarIntegral δ i F (outerFlux r U)| ≤
      workError 1 (scalarAction (-a) F G) (scalarAction a F (innerFlux r U)) := by
  have hbnd (V) (hv : Measurable V) (hi : scalarAction a F V < ⊤) :=
    smooth_scalar_bound ha hu hd hf hm hp he hv hi hD i hl
  have hc := cut_action r U F (radialPower a) (LinearIsometryEquiv.refl ℝ Vel)
  have h1 := hbnd U hU hfin
  have h2 := hbnd _ (outerFlux_measurable hU r) (hc.2.trans_lt hfin)
  have h3 := hbnd _ (innerFlux_measurable hU r) (hc.1.trans_lt hfin)
  have ho := rotation_outer_integrable (radialPower_weight a) ha hd hf hm hp hU hfin
  have ho' := rotation_outer_integrable (radialPower_weight a) ha (hd.trans_le hr) hf hm hp hU hfin
  have eq : smoothScalarIntegral δ i F U - smoothScalarIntegral δ i F (outerFlux r U) =
      smoothScalarIntegral δ i F (innerFlux r U) := by
    unfold smoothScalarIntegral
    rw [← integral_sub h1.1 h2.1]
    apply integral_congr_ae
    filter_upwards with z
    simp only [smoothScalarWork, scalarWork, Function.uncurry,
      (cut_smoothing hr hd ho ho' z.1 z.2).2, sub_mul]
  rw [eq]
  exact (sqrt_work_bound h3.2).trans (le_add_of_nonneg_left (Real.sqrt_nonneg _))

theorem scalar_integral_limit (ha : 0 < a) (hu : a ≤ 4)
    (hf : Integrable F) (hm : Measurable F) (hp : ∀ z, 0 ≤ F z) (he : evenPair F)
    (hU : Measurable U) (hG : Measurable G)
    (hfin : scalarAction a F U < ⊤) (hD : scalarAction (-a) F G < ⊤)
    (hrep : ∀ δ, 0 < δ → angularSmooth δ i F = pairSmoothed δ G)
    (hpres : ∀ δ, 0 < δ → scalarAction (-a) (pairSmoothed δ F) (angularSmooth δ i F) ≤
      ENNReal.ofReal (preservationConstant 1) * scalarAction (-a) F G)
    {δ : ℕ → ℝ} (hd : ∀ n, 0 < δ n) (ht : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => smoothScalarIntegral (δ n) i F U) atTop (𝓝 (scalarIntegral F G U)) := by
  have houter (r : ℝ) (hr : 0 < r) :
      Tendsto (fun n => smoothScalarIntegral (δ n) i F (outerFlux r U))
        atTop (𝓝 (scalarIntegral F G (outerFlux r U))) := by
    let d : ℕ → ℝ := fun n => min (δ n) r
    have heq : d =ᶠ[atTop] δ := by
      filter_upwards [ht.eventually (gt_mem_nhds hr)] with n hn
      exact min_eq_left hn.le
    have h : Tendsto (fun n => smoothScalarIntegral (d n) i F (outerFlux r U))
        atTop (𝓝 (scalarIntegral F G (outerFlux r U))) :=
      outer_scalar_limit (d := d) ha hu hf hm hp he hU hG hfin hD hrep hpres
        (fun n => lt_min (hd n) hr) (fun n => min_le_right _ r) (ht.congr' heq.symm)
    exact h.congr' (heq.mono fun n hn => by rw [hn])
  have ha0 := innerFlux_action_limit hm hU (radialPower_weight a).measurable hfin ht
  refine truncate_pairing (fun m n => smoothScalarIntegral (δ n) i F (outerFlux (δ m) U))
    (fun m => scalarIntegral F G (outerFlux (δ m) U))
    (fun m => workError 1 (scalarAction (-a) F G) (scalarAction a F (innerFlux (δ m) U)))
    (workError_zero ha0 _ _) (fun m => houter _ (hd m)) ?_
    (fun m => cut_scalar_bound hm hp hU hG hfin hD _)
  intro m
  filter_upwards [ht.eventually (gt_mem_nhds (hd m))] with n hn
  exact cut_smooth_scalar_bound ha hu (hd n) hn.le hf hm hp he hU hfin hD (hpres _ (hd n))

end

end Kinetic
end
