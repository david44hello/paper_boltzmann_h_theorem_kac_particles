module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KeptGainLayer
public import Kinetic.KacHardIdentity

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac.Hard.Gain
open Weak

/-! Gain of moments for the conservative solutions, hard potentials with a cut-off. -/

variable {γ : ℝ} {b : ℝ → ℝ} {f₀ : Density} {f : Path} {E : ℝ}

/-- What the gain of moments uses about a solution. -/
structure Stream (γ : ℝ) (b : ℝ → ℝ) (E : ℝ) (f : Path) : Prop where
  meas : Measurable (Function.uncurry f)
  adm : ∀ t ≥ 0, Admissible (f t)
  one : ∀ t ≥ 0, mass (f t) = 1
  same : ∀ t ≥ 0, energy (f t) = energy (f 0)
  le : energy (f 0) ≤ E
  test : ∀ φ : Density, Measurable φ → ∀ c, (∀ v, |φ v| ≤ c) → ∀ x y, 0 ≤ x → x ≤ y →
    IntegrableOn (fun τ => pairingB γ b φ (f τ)) (Ioc x y) ∧
      (∫ v, φ v * f y v) - (∫ v, φ v * f x v) = ∫ τ in Ioc x y, pairingB γ b φ (f τ)

theorem stream_of (hh : Kinetic.Hard γ b) (h0 : ProbState f₀) (hE : energy f₀ ≤ E) (hf : Kept γ b f₀ f) : Stream γ b E f := by
  obtain ⟨A,hA⟩ := Free.ample_of_hard hh
  obtain ⟨hcons,hen⟩ := hf
  obtain ⟨hd,hfm,hst,-⟩ := id hcons
  have hs (t : ℝ) (ht : t ≥ 0) : Admissible (f t) ∧ mass (f t) + energy (f t) ≤ 1 + energy f₀ :=
    ⟨(hst t ht).1,by rw [(hst t ht).2.1,hen t ht]⟩
  refine ⟨hfm,fun t ht => (hst t ht).1,fun t ht => (hst t ht).2.1,fun t ht => by rw [hen t ht,hen 0 le_rfl],by rw [hen 0 le_rfl]; exact hE,
    fun φ hφ c hc x y hx hxy => ⟨?_,tested_path hA hcons hs hφ hc hx hxy⟩⟩
  have hjs : Integrable (fun p : ℝ × Vel => φ p.2 * hardQ (power γ b) (f p.1) p.2) ((volume.restrict (Ioc x y)).prod volume) :=
    ((Free.hard_path hA hfm hs y).mono_measure (Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc_left hx) le_rfl) le_rfl)).bdd_mul
      (c := c) (hφ.comp measurable_snd).aestronglyMeasurable (ae_of_all _ fun p => hc _)
  refine hjs.integral_prod_left.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
  exact (Free.hard_pairing hA (hs τ (hx.trans hτ.1.le)).1 hφ hc).symm

/-- The energy above the level `ρ`. -/
def brim (ρ : ℝ) (g : Density) : ℝ := ∫ v, (‖v‖^2 - hinge ρ v) * g v

variable {g : Density} {ρ : ℝ}

theorem brim_eq (hg : Admissible g) (hρ : 0 ≤ ρ) : Integrable (fun v => (‖v‖^2 - hinge ρ v) * g v) ∧
    brim ρ g = energy g - ∫ v, hinge ρ v * g v := by
  have hi := bounded_int hg.2.2.1 (hinge_meas ρ) (hinge_bdd hρ)
  have e (v : Vel) : (‖v‖^2 - hinge ρ v) * g v = ‖v‖^2 * g v - hinge ρ v * g v := by ring
  simp only [brim,e]
  exact ⟨hg.2.2.2.sub hi,integral_sub hg.2.2.2 hi⟩

theorem above_nn (ρ : ℝ) (v : Vel) : 0 ≤ ‖v‖^2 - hinge ρ v := sub_nonneg.mpr (min_le_left _ _)

theorem brim_nn (hg : Admissible g) : 0 ≤ brim ρ g := integral_nonneg fun v => mul_nonneg (above_nn ρ v) (hg.2.1 v)

theorem above_le (hρ : 0 ≤ ρ) (v : Vel) : ‖v‖^2 - hinge ρ v ≤ if ρ ≤ ‖v‖^2 then ‖v‖^2 else 0 := by
  unfold hinge
  split_ifs with h
  · rw [min_eq_right h]
    linarith
  · push Not at h
    rw [min_eq_left h.le,sub_self]

theorem brim_le (hg : Admissible g) (hρ : 0 ≤ ρ) : brim ρ g ≤ energy g := by
  rw [(brim_eq hg hρ).2]
  have : 0 ≤ ∫ v, hinge ρ v * g v := integral_nonneg fun v => mul_nonneg (le_min (sq_nonneg _) hρ) (hg.2.1 v)
  linarith

/-- The energy above a level, as an integral over the fast particles. -/
theorem brim_far (hg : Admissible g) (hρ : 0 ≤ ρ) :
    ENNReal.ofReal (brim ρ g) ≤ ∫⁻ v in {v : Vel | ρ ≤ ‖v‖^2}, ENNReal.ofReal (‖v‖^2 * g v) := by
  rw [brim,ofReal_integral_eq_lintegral_ofReal (brim_eq hg hρ).1 (ae_of_all _ fun v => mul_nonneg (above_nn ρ v) (hg.2.1 v)),
    ← lintegral_indicator (fast_set ρ)]
  refine lintegral_mono fun v => ?_
  have h₁ := mul_le_mul_of_nonneg_right (above_le hρ v) (hg.2.1 v)
  by_cases h : ρ ≤ ‖v‖^2
  · rw [indicator_of_mem (show v ∈ {v : Vel | ρ ≤ ‖v‖^2} from h)]
    rw [if_pos h] at h₁
    exact ENNReal.ofReal_le_ofReal h₁
  · rw [if_neg h,zero_mul] at h₁
    rw [ENNReal.ofReal_of_nonpos h₁]
    exact zero_le

theorem far_brim (hg : Admissible g) (hρ : 0 ≤ ρ) :
    (∫⁻ v in {v : Vel | 2*ρ ≤ ‖v‖^2}, ENNReal.ofReal (‖v‖^2 * g v)) ≤ ENNReal.ofReal (2 * brim ρ g) := by
  have hi := (brim_eq hg hρ).1.const_mul 2
  rw [brim,← integral_const_mul,ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun v => mul_nonneg (by norm_num) (mul_nonneg (above_nn ρ v) (hg.2.1 v)))]
  refine (setLIntegral_mono' (fast_set _) fun v hv => ENNReal.ofReal_le_ofReal ?_).trans (setLIntegral_le_lintegral _ _)
  have h₁ : 2*ρ ≤ ‖v‖^2 := hv
  have h₂ : hinge ρ v ≤ ρ := min_le_right _ _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (hg.2.1 v)

/-! ### The evolution -/

section evolution
variable (hh : Kinetic.Hard γ b) (h : Stream γ b E f)

include h in
theorem Stream.E_nn : 0 ≤ E := (energy_nn (h.adm 0 le_rfl)).trans h.le

include h in
theorem Stream.hot {t : ℝ} (ht : 0 ≤ t) : energy (f t) ≤ E := (h.same t ht).le.trans h.le

include h in
theorem Stream.flux_meas : Measurable fun p : ℝ × Vel => ‖p.2‖^γ * f p.1 p.2 :=
  (measurable_snd.norm.pow_const γ).mul h.meas

include h in
theorem Stream.far_meas (r : ℝ) : Measurable fun τ => far γ (f τ) r := by
  have h₁ : Measurable fun p : ℝ × Vel => if r ≤ ‖p.2‖^2 then ‖p.2‖^γ * f p.1 p.2 else 0 :=
    Measurable.ite (measurableSet_le measurable_const (by fun_prop)) h.flux_meas measurable_const
  simp only [far_eq]
  exact h₁.stronglyMeasurable.integral_prod_right'.measurable

include hh h in
theorem Stream.far_bound {τ : ℝ} (hτ : 0 ≤ τ) (r : ℝ) : far γ (f τ) r ≤ 1+E :=
  (far_le hh.1 hh.2.1 (h.adm τ hτ) r).trans (by rw [h.one τ hτ]; linarith [h.hot hτ])

include hh h in
theorem Stream.far_on {x y : ℝ} (hx : 0 ≤ x) (r : ℝ) : IntegrableOn (fun τ => far γ (f τ) r) (Ioc x y) := by
  refine (integrable_const (1+E)).mono' (h.far_meas r).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
  rw [Real.norm_of_nonneg (far_nn (h.adm τ (hx.trans hτ.1.le)) r)]
  exact h.far_bound hh (hx.trans hτ.1.le) r

/-- The constants of the estimate for one level. -/
structure Rates (γ : ℝ) (b : ℝ → ℝ) (c₀ C₀ L : ℝ) : Prop where
  pos : 0 < c₀
  nn : 0 ≤ C₀
  big : 1 ≤ L
  gain : ∀ E ≥ 0, ∀ g, Admissible g → mass g = 1 → energy g ≤ E → ∀ ρ ≥ 4*(2*E+1),
    c₀*ρ*far γ g (L*ρ) - C₀*E*far γ g (ρ/2) ≤ pairingB γ b (hinge ρ) g

theorem rates_of (hh : Kinetic.Hard γ b) : ∃ c₀ C₀ L, Rates γ b c₀ C₀ L := by
  obtain ⟨c₀,h₁,C₀,h₂,L,h₃,h₄⟩ := hinge_gain hh
  exact ⟨c₀,C₀,L,h₁,h₂,h₃,h₄⟩

variable {c₀ C₀ L : ℝ} (hr : Rates γ b c₀ C₀ L)

include hh h hr in
/-- The energy above a level decreases by the flux far above it. -/
theorem Stream.step {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hρ : 4*(2*E+1) ≤ ρ) :
    brim ρ (f y) + c₀*ρ*(∫ τ in Ioc x y, far γ (f τ) (L*ρ)) ≤ brim ρ (f x) + C₀*E*∫ τ in Ioc x y, far γ (f τ) (ρ/2) := by
  have hE := h.E_nn
  have hρ0 : 0 ≤ ρ := by linarith
  obtain ⟨h₁,h₂⟩ := h.test (hinge ρ) (hinge_meas ρ) ρ (hinge_bdd hρ0) x y hx hxy
  have i₁ := h.far_on hh (y := y) hx (L*ρ)
  have i₂ := h.far_on hh (y := y) hx (ρ/2)
  have h₃ : (∫ τ in Ioc x y, (c₀*ρ*far γ (f τ) (L*ρ) - C₀*E*far γ (f τ) (ρ/2))) ≤ ∫ τ in Ioc x y, pairingB γ b (hinge ρ) (f τ) := by
    refine setIntegral_mono_on ((i₁.const_mul _).sub (i₂.const_mul _)) h₁ measurableSet_Ioc fun τ hτ => ?_
    have hτ0 := hx.trans hτ.1.le
    exact hr.gain E hE _ (h.adm τ hτ0) (h.one τ hτ0) (h.hot hτ0) ρ hρ
  rw [integral_sub (i₁.const_mul _) (i₂.const_mul _),integral_const_mul,integral_const_mul,← h₂] at h₃
  rw [(brim_eq (h.adm y (hx.trans hxy)) hρ0).2,(brim_eq (h.adm x hx) hρ0).2,h.same y (hx.trans hxy),h.same x hx]
  linarith

include hh h hr in
/-- The flux of the fast particles in a time interval, without any knowledge of higher moments. -/
theorem Stream.first {x y ℓ : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hℓ : y - x ≤ ℓ) {r : ℝ} (hρ : L*(4*(2*E+1)) ≤ r) :
    (∫ τ in Ioc x y, far γ (f τ) r) ≤ L/c₀*(E + C₀*E*(ℓ*(1+E))) * r^(-(1:ℝ)) := by
  have hE := h.E_nn
  have hL := hr.big
  have hL0 : 0 < L := by linarith
  have hc := hr.pos
  have hC := hr.nn
  have hρ' : 4*(2*E+1) ≤ r/L := (le_div_iff₀ hL0).mpr (by linarith)
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hρ
  have h₁ := h.step hh hr hx hxy hρ'
  rw [mul_div_cancel₀ r hL0.ne'] at h₁
  have h₂ := brim_nn (ρ := r/L) (h.adm y (hx.trans hxy))
  have h₃ := (brim_le (h.adm x hx) (by positivity : 0 ≤ r/L)).trans (h.hot hx)
  have h₄ : (∫ τ in Ioc x y, far γ (f τ) (r/L/2)) ≤ ℓ*(1+E) := by
    calc _ ≤ ∫ _ in Ioc x y, (1+E) := setIntegral_mono_on (h.far_on hh hx _) (integrableOn_const (by simp)) measurableSet_Ioc
          fun τ hτ => h.far_bound hh (hx.trans hτ.1.le) _
      _ = (y-x)*(1+E) := by rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le hxy]
      _ ≤ _ := mul_le_mul_of_nonneg_right hℓ (by linarith)
  have h₅ := mul_le_mul_of_nonneg_left h₄ (mul_nonneg hC hE)
  have h₆ : c₀*(r/L)*(∫ τ in Ioc x y, far γ (f τ) r) ≤ E + C₀*E*(ℓ*(1+E)) := by linarith
  rw [Real.rpow_neg_one]
  have e : L/c₀*(E + C₀*E*(ℓ*(1+E)))*r⁻¹ = (E + C₀*E*(ℓ*(1+E)))/(c₀*(r/L)) := by field_simp
  rw [e,le_div_iff₀ (by positivity)]
  linarith

/-- The time integral of the energy of the fast particles from a bound for the flux. -/
theorem energy_time (hh : Kinetic.Hard γ b) (h : Stream γ b E f) {x y a C r₀ : ℝ} (hx : 0 ≤ x) (ha : 1-γ/2 < a) (hC : 0 ≤ C) (hr₀ : 0 < r₀)
    (hfar : ∀ r ≥ r₀, (∫ τ in Ioc x y, far γ (f τ) r) ≤ C*r^(-a)) (hρ : r₀ ≤ ρ) :
    (∫⁻ τ in Ioc x y, ENNReal.ofReal (brim ρ (f τ))) ≤ ENNReal.ofReal (C*dyadic a (1-γ/2)*ρ^(1-γ/2-a)) := by
  have hρ0 : 0 < ρ := hr₀.trans_le hρ
  let μ := (volume.restrict (Ioc x y)).prod (volume : Measure Vel)
  let F (p : ℝ × Vel) : ℝ≥0∞ := ENNReal.ofReal (‖p.2‖^γ * f p.1 p.2)
  have hF : Measurable F := h.flux_meas.ennreal_ofReal
  have hX : Measurable fun p : ℝ × Vel => ‖p.2‖^2 := by fun_prop
  have hsplit {G : ℝ × Vel → ℝ≥0∞} (hG : Measurable G) (r : ℝ) : (∫⁻ p in {p : ℝ × Vel | r ≤ ‖p.2‖^2}, G p ∂μ) =
      ∫⁻ τ in Ioc x y, ∫⁻ v in {v : Vel | r ≤ ‖v‖^2}, G (τ,v) := by
    have hs : MeasurableSet {p : ℝ × Vel | r ≤ ‖p.2‖^2} := measurableSet_le measurable_const hX
    rw [← lintegral_indicator hs,lintegral_prod _ (hG.indicator hs).aemeasurable]
    refine lintegral_congr fun τ => ?_
    rw [← lintegral_indicator (fast_set r)]
    rfl
  have hl := layer (μ := μ) hX hF (a := a) (d := 1-γ/2) (C := C) (r₀ := r₀) (by linarith [hh.2.1]) ha hC hr₀ (fun r hr' => ?_) hρ
  · refine le_trans ?_ hl
    have hG : Measurable fun p : ℝ × Vel => ENNReal.ofReal ((‖p.2‖^2)^(1-γ/2)) * F p := (hX.pow_const _).ennreal_ofReal.mul hF
    rw [hsplit hG]
    refine setLIntegral_mono' measurableSet_Ioc fun τ hτ => ?_
    refine (brim_far (h.adm τ (hx.trans hτ.1.le)) hρ0.le).trans (le_of_eq ?_)
    refine setLIntegral_congr_fun (fast_set ρ) fun v hv => ?_
    have hv0 : 0 < ‖v‖ := by
      have h₁ : ρ ≤ ‖v‖^2 := hv
      by_contra hn
      have : ‖v‖ = 0 := le_antisymm (not_lt.mp hn) (norm_nonneg v)
      rw [this] at h₁
      norm_num at h₁
      linarith
    simp only [F]
    rw [← ENNReal.ofReal_mul (by positivity),← mul_assoc]
    congr 2
    rw [← Real.rpow_natCast,← Real.rpow_mul hv0.le,← Real.rpow_add hv0]
    congr 1
    push_cast
    ring
  · rw [hsplit hF]
    have h₁ : (∫⁻ τ in Ioc x y, ∫⁻ v in {v : Vel | r ≤ ‖v‖^2}, F (τ,v)) = ∫⁻ τ in Ioc x y, ENNReal.ofReal (far γ (f τ) r) := by
      refine setLIntegral_congr_fun measurableSet_Ioc fun τ hτ => ?_
      have ha' := h.adm τ (hx.trans hτ.1.le)
      exact (ofReal_integral_eq_lintegral_ofReal (speed_int hh.1 hh.2.1 ha').integrableOn
        (ae_of_all _ fun v => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (ha'.2.1 v))).symm
    rw [h₁,← ofReal_integral_eq_lintegral_ofReal (h.far_on hh hx r) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ using far_nn (h.adm τ (hx.trans hτ.1.le)) r)]
    exact ENNReal.ofReal_le_ofReal (hfar r hr')

end evolution

end Kinetic.Kac.Hard.Gain
end
