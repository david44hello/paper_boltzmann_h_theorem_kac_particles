module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KeptGain

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac.Hard.Uniq
open Weak Graze Unique Gain

/-! The difference of two conservative solutions, tested with its own sign. -/

variable {γ A : ℝ} {b : ℝ → ℝ} {f₀ : Density} {f g : Path}

/-- The sign of a number. -/
def sgn (x : ℝ) : ℝ := if 0 < x then 1 else if x < 0 then -1 else 0

theorem sgn_meas : Measurable sgn :=
  Measurable.ite measurableSet_Ioi measurable_const (Measurable.ite measurableSet_Iio measurable_const measurable_const)
theorem sgn_le (x : ℝ) : |sgn x| ≤ 1 := by unfold sgn; split_ifs <;> simp
theorem sgn_mul (x : ℝ) : sgn x * x = |x| := by
  unfold sgn
  split_ifs with h₁ h₂
  · rw [one_mul,abs_of_pos h₁]
  · rw [abs_of_neg h₂]; ring
  · have : x = 0 := le_antisymm (not_lt.mp h₁) (not_lt.mp h₂)
    simp [this]

/-- The chain rule for the modulus of a primitive. -/
theorem abs_path {u r : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t) (hr : IntegrableOn r (Ioc s t))
    (hu : ∀ x ∈ Icc s t, u x = u s + ∫ τ in Ioc s x, r τ) : |u t| - |u s| = ∫ τ in Ioc s t, sgn (u τ) * r τ := by
  let w (x : ℝ) := u s + ∫ τ in s..x, r τ
  have hI : IntervalIntegrable r volume s t := (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).2 hr
  have he (x) (hx : x ∈ Icc s t) : w x = u x := by
    simp only [w]
    rw [intervalIntegral.integral_of_le hx.1,← hu x hx]
  have hs : s ∈ uIcc s t := left_mem_uIcc
  have hw : AbsolutelyContinuousOnInterval w s t := by
    have hc : ContDiffOn ℝ 1 (fun _ : ℝ => u s) (uIcc s t) := contDiffOn_const
    exact hc.absolutelyContinuousOnInterval.add (hI.absolutelyContinuousOnInterval_intervalIntegral hs)
  have ha : AbsolutelyContinuousOnInterval (fun x => ‖w x‖) s t := lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval hw
  have hh := ha.integral_deriv_eq_sub
  rw [he t ⟨hst,le_rfl⟩,he s ⟨le_rfl,hst⟩,intervalIntegral.integral_of_le hst] at hh
  simp only [Real.norm_eq_abs] at hh
  rw [← hh]
  refine integral_congr_ae ?_
  have hd : ∀ᵐ x, x ∈ uIcc s t → DifferentiableAt ℝ (fun x => ‖w x‖) x := ha.ae_differentiableAt
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae hI.ae_hasDerivAt_integral,ae_restrict_of_ae hd] with x hx h₁ h₂
  have hx' : x ∈ uIcc s t := (uIcc_of_le hst).symm ▸ Ioc_subset_Icc_self hx
  have hwd : HasDerivAt w (r x) x := (h₁ hx' s hs).const_add (u s)
  rw [← he x (Ioc_subset_Icc_self hx)]
  change deriv (fun x => |w x|) x = _
  rcases lt_trichotomy (w x) 0 with h | h | h
  · have hev : (fun y => |w y|) =ᶠ[𝓝 x] fun y => -w y := by
      filter_upwards [hwd.continuousAt.eventually (gt_mem_nhds h)] with y hy using abs_of_neg hy
    have hn : HasDerivAt (fun y => -w y) (-r x) x := hwd.neg
    rw [hev.deriv_eq,hn.deriv,sgn,if_neg (by linarith),if_pos h]
    ring
  · have hmin : IsLocalMin (fun y => |w y|) x := Eventually.of_forall fun y => by
      simp only [h,abs_zero]
      exact abs_nonneg _
    rw [hmin.deriv_eq_zero,h]
    simp [sgn]
  · have hev : (fun y => |w y|) =ᶠ[𝓝 x] w := by
      filter_upwards [hwd.continuousAt.eventually (lt_mem_nhds h)] with y hy using abs_of_pos hy
    rw [hev.deriv_eq,hwd.deriv,sgn,if_pos h,one_mul]

/-- The change of the difference of two solutions. -/
def drift (γ : ℝ) (b : ℝ → ℝ) (f g : Path) (p : ℝ × Vel) : ℝ := hardQ (power γ b) (f p.1) p.2 - hardQ (power γ b) (g p.1) p.2

theorem drift_meas (hh : Kinetic.Hard γ b) (hf : Measurable (Function.uncurry f)) (hg : Measurable (Function.uncurry g)) :
    Measurable (drift γ b f g) := (hard_meas (γ := γ) hh.2.2.1.1 hf).sub (hard_meas (γ := γ) hh.2.2.1.1 hg)

/-- The weighted distance of two solutions increases at most by the drift in the direction of the sign. -/
theorem sign_path (hh : Kinetic.Hard γ b) (hf : conservative (power γ b) f₀ f) (hg : conservative (power γ b) f₀ g)
    {w : Density} (hw : Measurable w) (hw0 : ∀ v, 0 ≤ w v) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hR : Integrable (fun p : ℝ × Vel => w p.2 * drift γ b f g p) ((volume.restrict (Ioc s t)).prod volume))
    (hi : ∀ τ ≥ 0, Integrable fun v => w v * |f τ v - g τ v|) :
    IntegrableOn (fun τ => ∫ v, w v * sgn (f τ v - g τ v) * drift γ b f g (τ,v)) (Ioc s t) ∧
      (∫ v, w v * |f t v - g t v|) = (∫ v, w v * |f s v - g s v|) +
        ∫ τ in Ioc s t, ∫ v, w v * sgn (f τ v - g τ v) * drift γ b f g (τ,v) := by
  have ht : 0 ≤ t := hs.trans hst
  obtain ⟨hdf,hfm,-,hfe⟩ := hf
  obtain ⟨hdg,hgm,-,hge⟩ := hg
  have hDm := drift_meas hh hfm hgm
  let H (p : ℝ × Vel) : ℝ := ∫ x in Ioc 0 p.1, drift γ b f g (x,p.2)
  -- the difference is the primitive of the drift
  have hpt (τ : ℝ) (hτ : 0 ≤ τ) : ∀ᵐ v, IntegrableOn (fun x => drift γ b f g (x,v)) (Ioc 0 τ) ∧ f τ v - g τ v = H (τ,v) := by
    filter_upwards [hfe τ hτ,hge τ hτ,hdf,hdg] with v h₁ h₂ h₃ h₄
    refine ⟨h₁.1.sub h₂.1,?_⟩
    simp only [H,drift]
    rw [integral_sub h₁.1 h₂.1,← h₁.2,← h₂.2,h₃,h₄]
    ring
  have hHm : Measurable H := by
    have h₁ : Measurable fun q : (ℝ × Vel) × ℝ => if 0 < q.2 ∧ q.2 ≤ q.1.1 then drift γ b f g (q.2,q.1.2) else 0 :=
      Measurable.ite ((measurableSet_lt measurable_const measurable_snd).inter (measurableSet_le measurable_snd measurable_fst.fst))
        (hDm.comp (measurable_snd.prodMk measurable_fst.snd)) measurable_const
    have h₂ : H = fun p => ∫ x, if 0 < x ∧ x ≤ p.1 then drift γ b f g (x,p.2) else 0 := by
      funext p
      simp only [H]
      rw [← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [indicator,mem_Ioc]
    rw [h₂]
    exact h₁.stronglyMeasurable.integral_prod_right'.measurable
  have hdm : Measurable fun p : ℝ × Vel => f p.1 p.2 - g p.1 p.2 := hfm.sub hgm
  have hae : ∀ᵐ v, ∀ᵐ τ ∂volume.restrict (Ioc s t), f τ v - g τ v = H (τ,v) := by
    let N : Set (ℝ × Vel) := {p | f p.1 p.2 - g p.1 p.2 ≠ H p}
    have hN : MeasurableSet N := (measurableSet_eq_fun hdm hHm).compl
    have hNm : Measurable (N.indicator fun _ => (1:ℝ≥0∞)) := measurable_const.indicator hN
    have h₁ : (∫⁻ τ in Ioc s t, ∫⁻ v, N.indicator (fun _ => (1:ℝ≥0∞)) (τ,v)) = 0 := by
      refine (lintegral_congr_ae ?_).trans lintegral_zero
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
      refine (lintegral_congr_ae ?_).trans lintegral_zero
      filter_upwards [hpt τ (hs.trans hτ.1.le)] with v hv
      exact indicator_of_notMem (fun h : (τ,v) ∈ N => h hv.2) _
    rw [lintegral_lintegral_swap (f := fun τ v => N.indicator (fun _ => (1:ℝ≥0∞)) (τ,v)) hNm.aemeasurable] at h₁
    have h₂ := (lintegral_eq_zero_iff hNm.lintegral_prod_left').mp h₁
    filter_upwards [h₂] with v hv
    have h₃ := (lintegral_eq_zero_iff (hNm.comp measurable_prodMk_right)).mp hv
    filter_upwards [h₃] with τ hτ
    by_contra hn
    have : N.indicator (fun _ => (1:ℝ≥0∞)) (τ,v) = 1 := indicator_of_mem (show (τ,v) ∈ N from hn) _
    have h₄ : N.indicator (fun _ => (1:ℝ≥0∞)) (τ,v) = 0 := hτ
    rw [this] at h₄
    exact one_ne_zero h₄
  -- the chain rule for almost every velocity
  have hline : ∀ᵐ v, w v * |f t v - g t v| - w v * |f s v - g s v| =
      ∫ τ in Ioc s t, w v * sgn (f τ v - g τ v) * drift γ b f g (τ,v) := by
    filter_upwards [hae,hpt t ht,hpt s hs] with v h₁ h₂ h₃
    have hsub : Ioc s t ⊆ Ioc 0 t := Ioc_subset_Ioc_left hs
    have h₄ := abs_path (u := fun x => H (x,v)) (r := fun x => drift γ b f g (x,v)) hst (h₂.1.mono_set hsub) fun x hx => by
      simp only [H]
      have hx0 : 0 ≤ x := hs.trans hx.1
      rw [← Ioc_union_Ioc_eq_Ioc hs hx.1]
      exact setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc h₃.1 (h₂.1.mono_set ((Ioc_subset_Ioc_left hs).trans (Ioc_subset_Ioc_right hx.2)))
    rw [h₂.2,h₃.2,← mul_sub,h₄,← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [h₁] with τ hτ
    rw [hτ]
    ring
  have hj : Integrable (fun p : ℝ × Vel => w p.2 * sgn (f p.1 p.2 - g p.1 p.2) * drift γ b f g p) ((volume.restrict (Ioc s t)).prod volume) := by
    refine (hR.bdd_mul (c := 1) (sgn_meas.comp hdm).aestronglyMeasurable (ae_of_all _ fun p => sgn_le _)).congr (ae_of_all _ fun p => ?_)
    simp only [Function.comp]
    ring
  refine ⟨hj.integral_prod_left,?_⟩
  rw [integral_integral_swap (f := fun τ v => w v * sgn (f τ v - g τ v) * drift γ b f g (τ,v)) hj,← integral_congr_ae hline,
    integral_sub (hi t ht) (hi s hs)]
  ring

/-! ### The collisions of two different densities -/

/-- The mean of a function of the pair over all collisions. -/
theorem collide (hh : Kinetic.Hard γ b) {G : Vel × Vel → ℝ} (hGm : Measurable G) (hGi : Integrable fun x : Vel × Vel => ‖x.1-x.2‖^γ * G x) :
    Integrable (fun z : Collision => rateAt (power γ b) z * G (fst z.1,snd z.1)) collisionLaw ∧
      (∫ z : Collision, rateAt (power γ b) z * G (fst z.1,snd z.1) ∂collisionLaw) =
        rateMass (fun θ => max 0 (b θ)) * ∫ x : Vel × Vel, ‖x.1-x.2‖^γ * G x := by
  let K (x : Vel × Vel) := ‖x.1-x.2‖^γ * G x
  have hKm : Measurable K := (by fun_prop : Measurable fun x : Vel × Vel => ‖x.1-x.2‖^γ).mul hGm
  let H (p : Pair) : ℝ := K (fst p,snd p)
  have hpr : Measurable fun p : Pair => (fst p,snd p) := by unfold fst snd; fun_prop
  have hH : Integrable H := (coordinate_volume.integrable_comp_of_integrable hGi).congr (ae_of_all _ fun p => rfl)
  have hHt : (∫ p, H p) = ∫ x, K x := (integral_congr_ae (ae_of_all _ fun p => rfl)).trans (coordinate_volume.integral_comp' K)
  obtain ⟨h₁,h₂⟩ := rate_int (Φ := fun _ => 1) (C := 1) (full_rate hh) measurable_const (fun _ => by norm_num) (hKm.comp hpr) hH
  have e (z : Collision) : max 0 (b (impact z)) * 1 * H z.1 = rateAt (power γ b) z * G (fst z.1,snd z.1) := by
    simp only [H,K]
    rw [fst_sub]
    change _ = ‖z.1.2‖^γ * max 0 (b (impact z)) * _
    ring
  refine ⟨h₁.congr (ae_of_all _ e),?_⟩
  rw [← integral_congr_ae (ae_of_all _ e),← hHt,← integral_const_mul]
  refine h₂.trans (integral_congr_ae ?_)
  filter_upwards [pair_norm_pos] with p hp
  simp only [mul_one]
  rw [rate_total (full_rate hh) (norm_pos_iff.mp hp)]
  rfl

end Kinetic.Kac.Hard.Uniq
end
