module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model
public import Kinetic.Smoothing

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

/-- Polar coordinates in space: the angular and the radial variable separate. -/
private lemma sphProj_radial (e : Vel) {φ h : ℝ → ℝ≥0∞} (hφ : Measurable φ)
    (hh : Measurable h) :
    (∫⁻ x : Vel, φ ((Real.sqrt (‖x‖ ^ 2))⁻¹ * inner ℝ e x) * h (‖x‖ ^ 2)) =
      (∫⁻ σ : Direction, φ (inner ℝ e σ.val) ∂((volume : Measure Vel).toSphere)) *
        ∫⁻ r : Ioi (0 : ℝ), h (r.val ^ 2)
          ∂(Measure.volumeIoiPow (Module.finrank ℝ Vel - 1)) := by
  have hmp := (volume : Measure Vel).measurePreserving_homeomorphUnitSphereProd
  have hG1 : Measurable fun σ : Direction => φ (inner ℝ e σ.val) :=
    hφ.comp (continuous_const.inner continuous_subtype_val).measurable
  have hG2 : Measurable fun r : Ioi (0 : ℝ) => h (r.val ^ 2) :=
    hh.comp (measurable_subtype_coe.pow_const 2)
  have hG : Measurable fun p : Direction × Ioi (0 : ℝ) =>
      φ (inner ℝ e p.1.val) * h (p.2.val ^ 2) :=
    (hG1.comp measurable_fst).mul (hG2.comp measurable_snd)
  have hprod := lintegral_prod_mul (μ := (volume : Measure Vel).toSphere)
    (ν := Measure.volumeIoiPow (Module.finrank ℝ Vel - 1))
    hG1.aemeasurable hG2.aemeasurable
  have hsub := lintegral_subtype_comap (μ := (volume : Measure Vel))
    (measurableSet_singleton (0 : Vel)).compl
    (fun x : Vel => φ ((Real.sqrt (‖x‖ ^ 2))⁻¹ * inner ℝ e x) * h (‖x‖ ^ 2))
  rw [restrict_compl_singleton] at hsub
  refine hsub.symm.trans (Eq.trans ?_ ((hmp.lintegral_comp hG).trans hprod))
  refine lintegral_congr fun x => ?_
  have h1 : ((homeomorphUnitSphereProd Vel x).1 : Vel) = ‖x.1‖⁻¹ • x.1 :=
    homeomorphUnitSphereProd_apply_fst_coe Vel x
  have h2 : ((homeomorphUnitSphereProd Vel x).2 : ℝ) = ‖x.1‖ :=
    homeomorphUnitSphereProd_apply_snd_coe Vel x
  show φ ((Real.sqrt (‖x.1‖ ^ 2))⁻¹ * inner ℝ e x.1) * h (‖x.1‖ ^ 2) =
    φ (inner ℝ e ((homeomorphUnitSphereProd Vel x).1 : Vel)) *
      h (((homeomorphUnitSphereProd Vel x).2 : ℝ) ^ 2)
  rw [h1, h2, Real.sqrt_sq (norm_nonneg _), inner_smul_right]

/-- Orthonormal coordinates whose first axis is `e`. -/
private lemma sphProj_coord (e : Vel) (he : ‖e‖ = 1) (Φ : ℝ → ℝ → ℝ≥0∞)
    (hΦ : Measurable fun p : ℝ × ℝ => Φ p.1 p.2) :
    (∫⁻ x : Vel, Φ (inner ℝ e x) (‖x‖ ^ 2)) =
      ∫⁻ s : ℝ, ∫⁻ q : ℝ × ℝ, Φ s (s ^ 2 + (q.1 ^ 2 + q.2 ^ 2)) := by
  have hcard : Module.finrank ℝ Vel = Fintype.card (Fin 3) := by simp
  obtain ⟨b, hb'⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (𝕜 := ℝ) (E := Vel) hcard (v := fun _ : Fin 3 => e) (s := ({0} : Set (Fin 3)))
    ⟨fun _ => he, fun i j hij => (hij (Subtype.ext
      ((Set.mem_singleton_iff.1 i.2).trans (Set.mem_singleton_iff.1 j.2).symm))).elim⟩
  have hb : b 0 = e := hb' 0 (Set.mem_singleton 0)
  have m1 : MeasurePreserving (fun x : Vel => b.repr x) volume volume :=
    b.measurePreserving_repr
  have m2 : MeasurePreserving (fun z : Vel => (WithLp.ofLp z : Fin 3 → ℝ))
      volume volume := PiLp.volume_preserving_ofLp (Fin 3)
  have m3 : MeasurePreserving
      (fun z : Fin 3 → ℝ => (z 0, fun j : Fin 2 => z ((0 : Fin 3).succAbove j)))
      volume ((volume : Measure ℝ).prod (volume : Measure (Fin 2 → ℝ))) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have m4 : MeasurePreserving (fun y : Fin 2 → ℝ => (y 0, y 1))
      volume ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    volume_preserving_finTwoArrow ℝ
  have mp := ((MeasurePreserving.id (volume : Measure ℝ)).prod m4).comp
    (m3.comp (m2.comp m1))
  have hf : Measurable fun p : ℝ × (ℝ × ℝ) =>
      Φ p.1 (p.1 ^ 2 + (p.2.1 ^ 2 + p.2.2 ^ 2)) := by
    have hin : Measurable fun p : ℝ × (ℝ × ℝ) =>
        (p.1, p.1 ^ 2 + (p.2.1 ^ 2 + p.2.2 ^ 2)) := by fun_prop
    exact hΦ.comp hin
  refine (lintegral_congr fun x => ?_).trans
    ((mp.lintegral_comp hf).trans (lintegral_prod _ hf.aemeasurable))
  have s1 : (0 : Fin 3).succAbove (0 : Fin 2) = 1 := by decide
  have s2 : (0 : Fin 3).succAbove (1 : Fin 2) = 2 := by decide
  have hn : ‖x‖ ^ 2 = (inner ℝ (b 0) x : ℝ) ^ 2 +
      ((inner ℝ (b 1) x : ℝ) ^ 2 + (inner ℝ (b 2) x : ℝ) ^ 2) := by
    rw [← b.sum_sq_inner_right x, Fin.sum_univ_three, add_assoc]
  show Φ (inner ℝ e x) (‖x‖ ^ 2) = Φ (b.repr x 0) ((b.repr x 0) ^ 2 +
    ((b.repr x ((0 : Fin 3).succAbove (0 : Fin 2))) ^ 2 +
      (b.repr x ((0 : Fin 3).succAbove (1 : Fin 2))) ^ 2))
  rw [s1, s2, hn]
  simp only [b.repr_apply_apply, hb]

/-- The square of the distance to the origin in the plane has a constant density. -/
private lemma sphProj_planar (a : ℝ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ q : ℝ × ℝ, g (a + (q.1 ^ 2 + q.2 ^ 2))) =
      (volume (Ioo (-Real.pi) Real.pi) * 2⁻¹) * ∫⁻ w : ℝ, if a < w then g w else 0 := by
  have hk : Measurable fun r : ℝ => ENNReal.ofReal r * g (a + r ^ 2) :=
    ENNReal.measurable_ofReal.mul
      (hg.comp (measurable_const.add (measurable_id.pow_const 2)))
  have himg : (fun r : ℝ => a + r ^ 2) '' Ioi 0 = Ioi a := by
    ext w
    simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨r, hr, rfl⟩
      have : 0 < r ^ 2 := by positivity
      linarith
    · intro hw
      refine ⟨Real.sqrt (w - a), Real.sqrt_pos.2 (by linarith), ?_⟩
      rw [Real.sq_sqrt (by linarith)]
      ring
  have hinj : InjOn (fun r : ℝ => a + r ^ 2) (Ioi 0) := by
    intro r hr s hs hrs
    have hr' : 0 < r := hr
    have hs' : 0 < s := hs
    have h2 : a + r ^ 2 = a + s ^ 2 := hrs
    have h3 : (r - s) * (r + s) = 0 := by linear_combination h2
    rcases mul_eq_zero.1 h3 with h | h
    · linarith
    · linarith
  have hder : ∀ x ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (fun r : ℝ => a + r ^ 2) (2 * x) (Ioi 0) x := by
    intro x _
    have h1 : HasDerivAt (fun r : ℝ => a + r ^ 2) (((2 : ℕ) : ℝ) * x ^ (2 - 1)) x :=
      (hasDerivAt_pow 2 x).const_add a
    have h2 : ((2 : ℕ) : ℝ) * x ^ (2 - 1) = 2 * x := by norm_num
    exact (h1.congr_deriv h2).hasDerivWithinAt
  have hsub : (∫⁻ w : ℝ, if a < w then g w else 0) =
      2 * ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * g (a + r ^ 2) := by
    calc (∫⁻ w : ℝ, if a < w then g w else 0)
        = ∫⁻ w in Ioi a, g w := by
          rw [← lintegral_indicator measurableSet_Ioi]
          refine lintegral_congr fun w => ?_
          by_cases hw : a < w
          · rw [if_pos hw, indicator_of_mem (mem_Ioi.2 hw)]
          · rw [if_neg hw, indicator_of_notMem (fun h => hw (mem_Ioi.1 h))]
      _ = ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal |2 * r| * g (a + r ^ 2) := by
          rw [← himg]
          exact lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hder hinj g
      _ = ∫⁻ r in Ioi (0 : ℝ), 2 * (ENNReal.ofReal r * g (a + r ^ 2)) := by
          refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
          have hr' : 0 < r := hr
          have h2 : ENNReal.ofReal |2 * r| = 2 * ENNReal.ofReal r := by
            rw [abs_of_pos (by linarith), ENNReal.ofReal_mul (by norm_num),
              ENNReal.ofReal_ofNat]
          show ENNReal.ofReal |2 * r| * g (a + r ^ 2) =
            2 * (ENNReal.ofReal r * g (a + r ^ 2))
          rw [h2, mul_assoc]
      _ = 2 * ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * g (a + r ^ 2) :=
          lintegral_const_mul 2 hk
  have hfun : ∀ p : ℝ × ℝ, ENNReal.ofReal p.1 •
      g (a + ((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2)) =
      ENNReal.ofReal p.1 * g (a + p.1 ^ 2) := by
    intro p
    have h1 : (polarCoord.symm p).1 = p.1 * Real.cos p.2 := rfl
    have h2 : (polarCoord.symm p).2 = p.1 * Real.sin p.2 := rfl
    have h3 : (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 = p.1 ^ 2 := by
      rw [h1, h2]
      linear_combination p.1 ^ 2 * Real.sin_sq_add_cos_sq p.2
    rw [h3, smul_eq_mul]
  have ht : (volume : Measure (ℝ × ℝ)).restrict polarCoord.target =
      ((volume : Measure ℝ).restrict (Ioi 0)).prod
        ((volume : Measure ℝ).restrict (Ioo (-Real.pi) Real.pi)) := by
    rw [Measure.prod_restrict]
    rfl
  have hpolar : (∫⁻ q : ℝ × ℝ, g (a + (q.1 ^ 2 + q.2 ^ 2))) =
      (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * g (a + r ^ 2)) *
        volume (Ioo (-Real.pi) Real.pi) := by
    calc (∫⁻ q : ℝ × ℝ, g (a + (q.1 ^ 2 + q.2 ^ 2)))
        = ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 •
            g (a + ((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2)) :=
          (lintegral_comp_polarCoord_symm
            (fun q : ℝ × ℝ => g (a + (q.1 ^ 2 + q.2 ^ 2)))).symm
      _ = ∫⁻ p in polarCoord.target,
            (ENNReal.ofReal p.1 * g (a + p.1 ^ 2)) * (1 : ℝ≥0∞) :=
          lintegral_congr fun p => by rw [hfun p, mul_one]
      _ = ∫⁻ p : ℝ × ℝ, (ENNReal.ofReal p.1 * g (a + p.1 ^ 2)) * (1 : ℝ≥0∞)
            ∂(((volume : Measure ℝ).restrict (Ioi 0)).prod
              ((volume : Measure ℝ).restrict (Ioo (-Real.pi) Real.pi))) := by
          rw [ht]
      _ = (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * g (a + r ^ 2)) *
            ∫⁻ _ in Ioo (-Real.pi) Real.pi, (1 : ℝ≥0∞) :=
          lintegral_prod_mul (f := fun r : ℝ => ENNReal.ofReal r * g (a + r ^ 2))
            (g := fun _ : ℝ => (1 : ℝ≥0∞)) hk.aemeasurable aemeasurable_const
      _ = _ := by rw [setLIntegral_one]
  have h2 : (2 : ℝ≥0∞)⁻¹ * 2 = 1 := ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top
  rw [hpolar, hsub, mul_assoc, ← mul_assoc (2 : ℝ≥0∞)⁻¹ 2, h2, one_mul, mul_comm]

/-- Scaling of an interval. -/
private lemma sphProj_scale {r : ℝ} (hr : 0 < r) {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ)
    (c : ℝ≥0∞) :
    (∫⁻ s in Ioo (-r) r, φ (r⁻¹ * s) * c) =
      (ENNReal.ofReal r * c) * ∫⁻ u in Ioo (-1 : ℝ) 1, φ u := by
  have himg : (fun u : ℝ => r * u) '' Ioo (-1) 1 = Ioo (-r) r := by
    ext s
    simp only [mem_image, mem_Ioo]
    constructor
    · rintro ⟨u, ⟨h1, h2⟩, rfl⟩
      constructor
      · nlinarith
      · nlinarith
    · rintro ⟨h1, h2⟩
      refine ⟨s / r, ⟨?_, ?_⟩, ?_⟩
      · rw [lt_div_iff₀ hr]
        linarith
      · rw [div_lt_iff₀ hr]
        linarith
      · field_simp
  have hinj : InjOn (fun u : ℝ => r * u) (Ioo (-1) 1) := by
    intro u _ v _ huv
    exact mul_left_cancel₀ hr.ne' huv
  have hder : ∀ x ∈ Ioo (-1 : ℝ) 1,
      HasDerivWithinAt (fun u : ℝ => r * u) r (Ioo (-1) 1) x := by
    intro x _
    have h1 : HasDerivAt (fun u : ℝ => r * u) (r * 1) x := (hasDerivAt_id' x).const_mul r
    exact (h1.congr_deriv (mul_one r)).hasDerivWithinAt
  calc (∫⁻ s in Ioo (-r) r, φ (r⁻¹ * s) * c)
      = ∫⁻ u in Ioo (-1 : ℝ) 1, ENNReal.ofReal |r| * (φ (r⁻¹ * (r * u)) * c) := by
        rw [← himg]
        exact lintegral_image_eq_lintegral_abs_deriv_mul (f' := fun _ => r)
          measurableSet_Ioo hder hinj (fun s => φ (r⁻¹ * s) * c)
    _ = ∫⁻ u in Ioo (-1 : ℝ) 1, (ENNReal.ofReal r * c) * φ u := by
        refine lintegral_congr fun u => ?_
        rw [abs_of_pos hr, inv_mul_cancel_left₀ hr.ne', mul_comm (φ u) c, mul_assoc]
    _ = _ := lintegral_const_mul _ hφ

/-- The integral along the axis at a fixed distance from the origin. -/
private lemma sphProj_slice (w : ℝ) {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) (c : ℝ≥0∞) :
    (∫⁻ s : ℝ, if s ^ 2 < w then φ ((Real.sqrt w)⁻¹ * s) * c else 0) =
      (ENNReal.ofReal (Real.sqrt w) * c) * ∫⁻ u in Ioo (-1 : ℝ) 1, φ u := by
  rcases le_or_gt w 0 with hw | hw
  · have h0 : ∀ s : ℝ, ¬ s ^ 2 < w := fun s => not_lt.2 (hw.trans (sq_nonneg s))
    have h1 : (∫⁻ s : ℝ, if s ^ 2 < w then φ ((Real.sqrt w)⁻¹ * s) * c else 0) =
        ∫⁻ _ : ℝ, (0 : ℝ≥0∞) := lintegral_congr fun s => if_neg (h0 s)
    rw [h1, lintegral_zero, Real.sqrt_eq_zero_of_nonpos hw, ENNReal.ofReal_zero,
      zero_mul, zero_mul]
  · rw [← sphProj_scale (Real.sqrt_pos.2 hw) hφ c, ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun s => ?_
    by_cases hs : s ^ 2 < w
    · rw [if_pos hs, indicator_of_mem (mem_Ioo.2 (Real.sq_lt.1 hs))]
    · rw [if_neg hs, indicator_of_notMem (fun h => hs (Real.sq_lt.2 (mem_Ioo.1 h)))]

/-- The weighted integral over space is a constant times the integral over the interval. -/
private lemma sphProj_volume (e : Vel) (he : ‖e‖ = 1) {h : ℝ → ℝ≥0∞} (hh : Measurable h) :
    ∃ K : ℝ≥0∞, ∀ φ : ℝ → ℝ≥0∞, Measurable φ →
      (∫⁻ x : Vel, φ ((Real.sqrt (‖x‖ ^ 2))⁻¹ * inner ℝ e x) * h (‖x‖ ^ 2)) =
        K * ∫⁻ u in Ioo (-1 : ℝ) 1, φ u := by
  refine ⟨(volume (Ioo (-Real.pi) Real.pi) * 2⁻¹) *
    ∫⁻ w : ℝ, ENNReal.ofReal (Real.sqrt w) * h w, fun φ hφ => ?_⟩
  have hsq : Measurable fun w : ℝ => Real.sqrt w := Real.continuous_sqrt.measurable
  have hΦ : Measurable fun p : ℝ × ℝ => φ ((Real.sqrt p.2)⁻¹ * p.1) * h p.2 :=
    (hφ.comp (((hsq.comp measurable_snd).inv).mul measurable_fst)).mul
      (hh.comp measurable_snd)
  have hQ : Measurable fun p : ℝ × ℝ =>
      if p.1 ^ 2 < p.2 then φ ((Real.sqrt p.2)⁻¹ * p.1) * h p.2 else 0 :=
    Measurable.ite (measurableSet_lt (measurable_fst.pow_const 2) measurable_snd)
      hΦ measurable_const
  have hrad : Measurable fun w : ℝ => ENNReal.ofReal (Real.sqrt w) * h w :=
    (ENNReal.measurable_ofReal.comp hsq).mul hh
  calc (∫⁻ x : Vel, φ ((Real.sqrt (‖x‖ ^ 2))⁻¹ * inner ℝ e x) * h (‖x‖ ^ 2))
      = ∫⁻ s : ℝ, ∫⁻ q : ℝ × ℝ,
          φ ((Real.sqrt (s ^ 2 + (q.1 ^ 2 + q.2 ^ 2)))⁻¹ * s) *
            h (s ^ 2 + (q.1 ^ 2 + q.2 ^ 2)) :=
        sphProj_coord e he (fun s w => φ ((Real.sqrt w)⁻¹ * s) * h w) hΦ
    _ = ∫⁻ s : ℝ, (volume (Ioo (-Real.pi) Real.pi) * 2⁻¹) *
          ∫⁻ w : ℝ, if s ^ 2 < w then φ ((Real.sqrt w)⁻¹ * s) * h w else 0 := by
        refine lintegral_congr fun s => ?_
        have hgs : Measurable fun w : ℝ => φ ((Real.sqrt w)⁻¹ * s) * h w :=
          (hφ.comp (hsq.inv.mul measurable_const)).mul hh
        exact sphProj_planar (s ^ 2) hgs
    _ = (volume (Ioo (-Real.pi) Real.pi) * 2⁻¹) * ∫⁻ s : ℝ,
          ∫⁻ w : ℝ, if s ^ 2 < w then φ ((Real.sqrt w)⁻¹ * s) * h w else 0 :=
        lintegral_const_mul _ hQ.lintegral_prod_right'
    _ = (volume (Ioo (-Real.pi) Real.pi) * 2⁻¹) * ∫⁻ w : ℝ,
          ∫⁻ s : ℝ, if s ^ 2 < w then φ ((Real.sqrt w)⁻¹ * s) * h w else 0 :=
        congrArg (fun t => (volume (Ioo (-Real.pi) Real.pi) * 2⁻¹) * t)
          (lintegral_lintegral_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
            (f := fun s w : ℝ =>
              if s ^ 2 < w then φ ((Real.sqrt w)⁻¹ * s) * h w else 0) hQ.aemeasurable)
    _ = (volume (Ioo (-Real.pi) Real.pi) * 2⁻¹) * ∫⁻ w : ℝ,
          (ENNReal.ofReal (Real.sqrt w) * h w) * ∫⁻ u in Ioo (-1 : ℝ) 1, φ u :=
        congrArg (fun t => (volume (Ioo (-Real.pi) Real.pi) * 2⁻¹) * t)
          (lintegral_congr fun w => sphProj_slice w hφ (h w))
    _ = _ := by
        rw [lintegral_mul_const _ hrad]
        exact (mul_assoc _ _ _).symm

/-- A radial weight with a finite positive integral. -/
private lemma sphProj_weight : ∃ h : ℝ → ℝ≥0∞, Measurable h ∧
    (∫⁻ x : Vel, 1 * h (‖x‖ ^ 2)) ≠ 0 ∧ (∫⁻ x : Vel, 1 * h (‖x‖ ^ 2)) ≠ ⊤ := by
  have key : (∫⁻ x : Vel, 1 * (if ‖x‖ ^ 2 < 1 then (1 : ℝ≥0∞) else 0)) =
      volume (Metric.ball (0 : Vel) 1) := by
    calc (∫⁻ x : Vel, 1 * (if ‖x‖ ^ 2 < 1 then (1 : ℝ≥0∞) else 0))
        = ∫⁻ x : Vel, (Metric.ball (0 : Vel) 1).indicator (fun _ => (1 : ℝ≥0∞)) x := by
          refine lintegral_congr fun x => ?_
          have h0 := norm_nonneg x
          by_cases hx : ‖x‖ < 1
          · have h2 : ‖x‖ ^ 2 < 1 := by nlinarith
            rw [if_pos h2, indicator_of_mem (mem_ball_zero_iff.2 hx), one_mul]
          · have h2 : ¬ ‖x‖ ^ 2 < 1 := by
              have h3 : 1 ≤ ‖x‖ := not_lt.1 hx
              have h4 : 1 ≤ ‖x‖ ^ 2 := by nlinarith
              exact not_lt.2 h4
            rw [if_neg h2, indicator_of_notMem (fun h => hx (mem_ball_zero_iff.1 h)),
              mul_zero]
      _ = 1 * volume (Metric.ball (0 : Vel) 1) :=
          lintegral_indicator_const Metric.isOpen_ball.measurableSet 1
      _ = _ := one_mul _
  refine ⟨fun w => if w < 1 then 1 else 0,
    Measurable.ite (measurableSet_lt measurable_id measurable_const)
      measurable_const measurable_const, ?_, ?_⟩
  · intro h0
    exact (Metric.measure_ball_pos (volume : Measure Vel) 0 one_pos).ne' (key.symm.trans h0)
  · intro ht
    exact (measure_ball_lt_top (μ := (volume : Measure Vel)) (x := 0) (r := 1)).ne
      (key.symm.trans ht)

private lemma sphProj_cancel {S A K L J I : ℝ≥0∞} (h1 : I = A * K) (h2 : I = L * 2)
    (h3 : S * K = L * J) (h0 : I ≠ 0) (ht : I ≠ ⊤) : A⁻¹ * S = J / 2 := by
  have hA0 : A ≠ 0 := fun h => h0 (by rw [h1, h, zero_mul])
  have hK0 : K ≠ 0 := fun h => h0 (by rw [h1, h, mul_zero])
  have hKt : K ≠ ⊤ := fun h => ht (by rw [h1, h, ENNReal.mul_top hA0])
  have hL0 : L ≠ 0 := fun h => h0 (by rw [h2, h, zero_mul])
  have hLt : L ≠ ⊤ := fun h => ht (by rw [h2, h, ENNReal.top_mul two_ne_zero])
  calc A⁻¹ * S = S / A := ENNReal.div_eq_inv_mul.symm
    _ = S * K / (A * K) := (ENNReal.mul_div_mul_right S A hK0 hKt).symm
    _ = L * J / (L * 2) := by rw [h3, ← h1, h2]
    _ = J / 2 := ENNReal.mul_div_mul_left J 2 hL0 hLt

theorem sphere_projection (e : Vel) (he : ‖e‖ = 1) {φ : ℝ → ℝ≥0∞} (hm : Measurable φ) :
    (∫⁻ σ : Direction, φ (inner ℝ e σ.val) ∂sphereLaw) =
      (∫⁻ u in Ioo (-1:ℝ) 1, φ u) / 2 := by
  obtain ⟨h, hh, h0, ht⟩ := sphProj_weight
  obtain ⟨L, hL⟩ := sphProj_volume e he hh
  have hone : Measurable fun _ : ℝ => (1 : ℝ≥0∞) := measurable_const
  have a1 : (∫⁻ x : Vel, 1 * h (‖x‖ ^ 2)) =
      (∫⁻ _ : Direction, (1 : ℝ≥0∞) ∂((volume : Measure Vel).toSphere)) *
        ∫⁻ r : Ioi (0 : ℝ), h (r.val ^ 2)
          ∂(Measure.volumeIoiPow (Module.finrank ℝ Vel - 1)) :=
    sphProj_radial e hone hh
  rw [lintegral_one] at a1
  have a2 : (∫⁻ x : Vel, 1 * h (‖x‖ ^ 2)) =
      L * ∫⁻ _ in Ioo (-1 : ℝ) 1, (1 : ℝ≥0∞) := hL (fun _ => 1) hone
  have hlen : (∫⁻ _ in Ioo (-1 : ℝ) 1, (1 : ℝ≥0∞)) = 2 := by
    rw [setLIntegral_one, Real.volume_Ioo, show (1 : ℝ) - -1 = 2 by norm_num]
    exact ENNReal.ofReal_ofNat 2
  rw [hlen] at a2
  have a3 := (sphProj_radial e hm hh).symm.trans (hL φ hm)
  have hlaw : sphereLaw = ((volume : Measure Vel).toSphere univ)⁻¹ •
      (volume : Measure Vel).toSphere := rfl
  rw [hlaw, lintegral_smul_measure, smul_eq_mul]
  exact sphProj_cancel a1 a2 a3 h0 ht

end Kinetic
end
