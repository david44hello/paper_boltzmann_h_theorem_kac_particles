module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.FluxTruncation

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

def rotationWork (R : Vel ≃ₗᵢ[ℝ] Vel) (F U : Pair → ℝ) : ℝ :=
  ∫ z, rotationPairing R F U z

def smoothWork (δ : ℝ) (R : Vel ≃ₗᵢ[ℝ] Vel) (F U : Pair → ℝ) : ℝ :=
  ∫ z, smoothedPairing δ R F U z

def workError (B : ℝ) (D A : ℝ≥0∞) : ℝ :=
  Real.sqrt (A.toReal * D.toReal) +
  Real.sqrt (actionConstant B * A.toReal * (preservationConstant B * D.toReal))

theorem workError_zero {x : ℕ → ℝ≥0∞} (hx : Tendsto x atTop (𝓝 0)) (B : ℝ) (D : ℝ≥0∞) :
    Tendsto (fun n => workError B D (x n)) atTop (𝓝 0) := by
  have h := (ENNReal.tendsto_toReal (by simp : (0:ℝ≥0∞) ≠ ⊤)).comp hx
  simpa [workError, Function.comp_def] using
    ((h.mul_const D.toReal).sqrt.add (((h.const_mul (actionConstant B)).mul_const
      (preservationConstant B * D.toReal)).sqrt))

theorem sqrt_work_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u : α → ℝ} {C : ℝ} (h : (∫ z, |u z| ∂μ)^2 ≤ C) :
    |∫ z, u z ∂μ| ≤ Real.sqrt C := by
  apply le_trans abs_integral_le_integral_abs
  exact (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.le.trans (Real.sqrt_le_sqrt h))

section
variable {δ r a B : ℝ} {w : Vel → ℝ} {F U : Pair → ℝ} {R : Vel ≃ₗᵢ[ℝ] Vel}

theorem cut_work_bound (hw : PowerWeight a B w) (hm : Measurable F)
    (hp : ∀ z, 0 ≤ F z) (hU : Measurable U)
    (hfin : rotA R w F U < ⊤) (hD : rotD R w F < ⊤) (r : ℝ) :
    |rotationWork R F U - rotationWork R F (outerFlux r U)| ≤
      workError B (rotD R w F) (rotA R w F (innerFlux r U)) := by
  have hb : ∀ᵐ z : Pair, 0 ≤ w z.2 := pair_norm_pos.mono fun _ hz => (hw.pos hz).le
  have hbnd (V) (hv : Measurable V) (hi : rotA R w F V < ⊤) :=
    rotation_work_bound hm hv hp (R := R) hw.measurable hb hi hD le_rfl le_rfl
  have hc := cut_action r U F w R
  have h1 := hbnd U hU hfin
  have h2 := hbnd _ (outerFlux_measurable hU r) (hc.2.trans_lt hfin)
  have h3 := hbnd _ (innerFlux_measurable hU r) (hc.1.trans_lt hfin)
  have eq : rotationWork R F U - rotationWork R F (outerFlux r U) =
      rotationWork R F (innerFlux r U) := by
    unfold rotationWork
    rw [← integral_sub h1.1 h2.1]
    apply integral_congr_ae
    filter_upwards with z
    simp [rotationPairing, innerFlux, sub_mul]
  rw [eq]
  exact (sqrt_work_bound h3.2).trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))

theorem cut_smooth_bound (hw : PowerWeight a B w)
    (ha : 0 < a) (hu : a ≤ 4) (hd : 0 < δ) (hr : δ ≤ r)
    (hf : Integrable F) (hm : Measurable F) (hp : ∀ z, 0 ≤ F z) (he : evenPair F)
    (hU : Measurable U) (hfin : rotA R w F U < ⊤) (hD : rotD R w F < ⊤) :
    |smoothWork δ R F U - smoothWork δ R F (outerFlux r U)| ≤
      workError B (rotD R w F) (rotA R w F (innerFlux r U)) := by
  have hbnd (V) (hv : Measurable V) (hi : rotA R w F V < ⊤) :=
    smoothed_work_uniform hw ha hu hd hf hm hp he hv hi hD
  have hc := cut_action r U F w R
  have h1 := hbnd U hU hfin
  have h2 := hbnd _ (outerFlux_measurable hU r) (hc.2.trans_lt hfin)
  have h3 := hbnd _ (innerFlux_measurable hU r) (hc.1.trans_lt hfin)
  have ho := rotation_outer_integrable hw ha hd hf hm hp hU hfin
  have ho' := rotation_outer_integrable hw ha (hd.trans_le hr) hf hm hp hU hfin
  have eq : smoothWork δ R F U - smoothWork δ R F (outerFlux r U) =
      smoothWork δ R F (innerFlux r U) := by
    unfold smoothWork
    rw [← integral_sub h1.1 h2.1]
    apply integral_congr_ae
    filter_upwards with z
    simp only [smoothedPairing, rotationPairing, Function.uncurry,
      (cut_smoothing hr hd ho ho' z.1 z.2).2, sub_mul]
  rw [eq]
  exact (sqrt_work_bound h3.2).trans (le_add_of_nonneg_left (Real.sqrt_nonneg _))

theorem cut_work_limit (hw : PowerWeight a B w) (ha : 0 < a) (hu : a ≤ 4)
    (hf : Integrable F) (hm : Measurable F) (hp : ∀ z, 0 ≤ F z) (he : evenPair F)
    (hU : Measurable U) (hfin : rotA R w F U < ⊤) (hD : rotD R w F < ⊤)
    {d : ℕ → ℝ} (hd : ∀ n, 0 < d n) (ht : Tendsto d atTop (𝓝 0))
    (houter : ∀ r : ℝ, 0 < r → Tendsto (fun n => smoothWork (d n) R F (outerFlux r U))
      atTop (𝓝 (rotationWork R F (outerFlux r U)))) :
    Tendsto (fun n => smoothWork (d n) R F U) atTop (𝓝 (rotationWork R F U)) := by
  have ha0 := innerFlux_action_limit hm hU hw.measurable hfin ht
  refine truncate_pairing (fun m n => smoothWork (d n) R F (outerFlux (d m) U))
    (fun m => rotationWork R F (outerFlux (d m) U))
    (fun m => workError B (rotD R w F) (rotA R w F (innerFlux (d m) U)))
    (workError_zero ha0 _ _) (fun m => houter _ (hd m)) ?_
    (fun m => cut_work_bound hw hm hp hU hfin hD _)
  intro m
  filter_upwards [ht.eventually (gt_mem_nhds (hd m))] with n hn
  exact cut_smooth_bound hw ha hu (hd n) hn.le hf hm hp he hU hfin hD

end

end Kinetic
end
