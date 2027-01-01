module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KeptGainAll
public import Kinetic.KeptUniqueWide

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac.Hard.Uniq
open Weak Gain

/-! The conservative solution with a constant energy is unique. -/

variable {γ : ℝ} {b : ℝ → ℝ} {f₀ : Density} {f g : Path} {E : ℝ}

/-- The distance with the weight of the energy. -/
def gap (f g : Path) (t : ℝ) : ℝ := ∫ v, (1+‖v‖^2) * |f t v - g t v|

theorem wide_int {p q : Density} (hp : Admissible p) (hq : Admissible q) : Integrable fun v => (1+‖v‖^2) * |p v - q v| := by
  refine ((Tail.moment_int hp).add (Tail.moment_int hq)).mono' ((by fun_prop : Measurable fun v : Vel => 1+‖v‖^2).mul (hp.1.sub hq.1).abs).aestronglyMeasurable
    (ae_of_all _ fun v => ?_)
  have h₁ : |p v - q v| ≤ p v + q v := abs_le.mpr ⟨by linarith [hp.2.1 v,hq.2.1 v],by linarith [hp.2.1 v,hq.2.1 v]⟩
  rw [Real.norm_of_nonneg (by positivity)]
  simp only [Pi.add_apply]
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left h₁ (by positivity)

theorem gap_nn (f g : Path) (t : ℝ) : 0 ≤ gap f g t := integral_nonneg fun v => by positivity

theorem moment_sum {p : Density} (hp : Admissible p) : (∫ v, (1+‖v‖^2) * p v) = mass p + energy p := by
  have e (v : Vel) : (1+‖v‖^2) * p v = p v + ‖v‖^2 * p v := by ring
  simp only [e]
  exact integral_add hp.2.2.1 hp.2.2.2

theorem gap_le (hf : Stream γ b E f) (hg : Stream γ b E g) {t : ℝ} (ht : 0 ≤ t) : gap f g t ≤ 2*(1+E) := by
  have hp := hf.adm t ht
  have hq := hg.adm t ht
  refine (integral_mono (wide_int hp hq) ((Tail.moment_int hp).add (Tail.moment_int hq)) fun v => ?_).trans ?_
  · have h₁ : |f t v - g t v| ≤ f t v + g t v := abs_le.mpr ⟨by linarith [hp.2.1 v,hq.2.1 v],by linarith [hp.2.1 v,hq.2.1 v]⟩
    simp only [Pi.add_apply]
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left h₁ (by positivity)
  · have := integral_add (Tail.moment_int hp) (Tail.moment_int hq)
    simp only [Pi.add_apply]
    rw [this,moment_sum hp,moment_sum hq,hf.one t ht,hg.one t ht]
    linarith [hf.hot ht,hg.hot ht]

/-! ### Continuity with the weight -/

/-- Convergence in the mean with the same mass and energy gives convergence with the weight. -/
theorem weight_cont (hf : Stream γ b E f) {t : ℝ} (ht : 0 ≤ t) (hc : Tendsto (fun s => ∫ v, |f s v - f t v|) (𝓝[Ici 0] t) (𝓝 0)) :
    Tendsto (fun s => ∫ v, (1+‖v‖^2) * |f s v - f t v|) (𝓝[Ici 0] t) (𝓝 0) := by
  have hp := hf.adm t ht
  let c (n : ℕ) : ℝ := ∫ v, (if (n:ℝ) < 1+‖v‖^2 then (1+‖v‖^2) * f t v else 0)
  have hs (n : ℕ) : MeasurableSet {v : Vel | (n:ℝ) < 1+‖v‖^2} := measurableSet_lt measurable_const (by fun_prop)
  have hci (n : ℕ) : Integrable fun v : Vel => if (n:ℝ) < 1+‖v‖^2 then (1+‖v‖^2) * f t v else 0 := (Tail.moment_int hp).indicator (hs n)
  have hcl : Tendsto c atTop (𝓝 0) := by
    rw [← integral_zero Vel ℝ]
    refine tendsto_integral_of_dominated_convergence _ (fun n => (hci n).aestronglyMeasurable) (Tail.moment_int hp)
      (fun n => ae_of_all _ fun v => ?_) (ae_of_all _ fun v => ?_)
    · have : 0 ≤ (1+‖v‖^2) * f t v := mul_nonneg (by positivity) (hp.2.1 v)
      split_ifs
      · rw [Real.norm_of_nonneg this]
      · simpa using this
    · refine tendsto_const_nhds.congr' ?_
      obtain ⟨N,hN⟩ := exists_nat_ge (1+‖v‖^2)
      filter_upwards [eventually_ge_atTop N] with n hn
      rw [if_neg (not_lt.mpr (hN.trans (by exact_mod_cast hn)))]
  have hle (n : ℕ) (s : ℝ) (hs0 : 0 ≤ s) : (∫ v, (1+‖v‖^2) * |f s v - f t v|) ≤ 2*n*(∫ v, |f s v - f t v|) + 2*c n := by
    have hq := hf.adm s hs0
    have hd : Integrable fun v => |f s v - f t v| := (hq.2.2.1.sub hp.2.2.1).abs
    have e₀ : (∫ v, ((1+‖v‖^2) * f s v - (1+‖v‖^2) * f t v)) = 0 := by
      rw [integral_sub (Tail.moment_int hq) (Tail.moment_int hp),moment_sum hq,moment_sum hp,hf.one s hs0,hf.one t ht,hf.same s hs0,hf.same t ht]
      ring
    have h₁ : (∫ v, (1+‖v‖^2) * |f s v - f t v|) ≤ ∫ v, (((1+‖v‖^2) * f s v - (1+‖v‖^2) * f t v) + (2*n*|f s v - f t v| +
        2*(if (n:ℝ) < 1+‖v‖^2 then (1+‖v‖^2) * f t v else 0))) := by
      refine integral_mono (wide_int hq hp) (((Tail.moment_int hq).sub (Tail.moment_int hp)).add ((hd.const_mul _).add ((hci n).const_mul 2))) fun v => ?_
      have hw : 0 ≤ 1+‖v‖^2 := by positivity
      have a₁ := hq.2.1 v
      have a₂ := hp.2.1 v
      have a₃ : 0 ≤ 2*(n:ℝ)*|f s v - f t v| := by positivity
      simp only
      rcases le_total (f t v) (f s v) with h | h
      · rw [abs_of_nonneg (sub_nonneg.mpr h)] at a₃ ⊢
        split_ifs
        · have := mul_nonneg hw a₂
          linarith
        · linarith
      · rw [abs_of_nonpos (sub_nonpos.mpr h)] at a₃ ⊢
        split_ifs with hn
        · have := mul_nonneg hw a₁
          linarith
        · have := mul_le_mul_of_nonneg_right (not_lt.mp hn) (sub_nonneg.mpr h)
          linarith
    refine h₁.trans (le_of_eq ?_)
    have i₁ : Integrable fun v => (1+‖v‖^2) * f s v - (1+‖v‖^2) * f t v := (Tail.moment_int hq).sub (Tail.moment_int hp)
    have i₂ : Integrable fun v : Vel => 2*(n:ℝ)*|f s v - f t v| := hd.const_mul _
    have i₃ : Integrable fun v : Vel => 2*(if (n:ℝ) < 1+‖v‖^2 then (1+‖v‖^2) * f t v else 0) := (hci n).const_mul 2
    have i₄ : Integrable fun v : Vel => 2*(n:ℝ)*|f s v - f t v| + 2*(if (n:ℝ) < 1+‖v‖^2 then (1+‖v‖^2) * f t v else 0) := i₂.add i₃
    rw [integral_add i₁ i₄,e₀,integral_add i₂ i₃,integral_const_mul,integral_const_mul,zero_add]
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n,hn⟩ := (hcl.eventually (gt_mem_nhds (show 0 < ε/4 by positivity))).exists
  have hl := hc.const_mul (2*(n:ℝ))
  rw [mul_zero] at hl
  filter_upwards [hl.eventually (gt_mem_nhds (show 0 < ε/2 by positivity)),self_mem_nhdsWithin] with s h₁ h₂
  have h₃ := hle n s h₂
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun v => by positivity)]
  linarith

theorem gap_cont (hf : Stream γ b E f) (hg : Stream γ b E g) (hfc : ∀ t ≥ 0, Tendsto (fun s => ∫ v, |f s v - f t v|) (𝓝[Ici 0] t) (𝓝 0))
    (hgc : ∀ t ≥ 0, Tendsto (fun s => ∫ v, |g s v - g t v|) (𝓝[Ici 0] t) (𝓝 0)) : ContinuousOn (gap f g) (Ici 0) := by
  intro t ht
  have ht0 : 0 ≤ t := ht
  have h₁ := (weight_cont hf ht0 (hfc t ht0)).add (weight_cont hg ht0 (hgc t ht0))
  rw [add_zero] at h₁
  rw [ContinuousWithinAt,tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h₁
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs0 : 0 ≤ s := hs
  have i₁ := wide_int (hf.adm s hs0) (hg.adm s hs0)
  have i₂ := wide_int (hf.adm t ht0) (hg.adm t ht0)
  have i₃ := wide_int (hf.adm s hs0) (hf.adm t ht0)
  have i₄ := wide_int (hg.adm s hs0) (hg.adm t ht0)
  rw [gap,gap,← integral_sub i₁ i₂,← integral_add i₃ i₄]
  refine norm_integral_le_of_norm_le (i₃.add i₄) (ae_of_all _ fun v => ?_)
  have hw : 0 ≤ 1+‖v‖^2 := by positivity
  rw [← mul_sub,norm_mul,Real.norm_of_nonneg hw,Real.norm_eq_abs]
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ hw
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
  rw [show f s v - g s v - (f t v - g t v) = (f s v - f t v) - (g s v - g t v) by ring]
  exact abs_sub _ _

/-! ### The two inequalities -/

section steps
variable (hh : Kinetic.Hard γ b) (hf : conservative (power γ b) f₀ f) (hg : conservative (power γ b) f₀ g)
  (sf : Stream γ b E f) (sg : Stream γ b E g)

theorem haste_sum (hh : Kinetic.Hard γ b) {p : Density} (hp : Admissible p) (h1 : mass p = 1) (hE : energy p ≤ E) : (∫ v, haste γ v * p v) ≤ 2+E := by
  have i₁ : Integrable fun v => 2 * p v + ‖v‖^2 * p v := (hp.2.2.1.const_mul 2).add hp.2.2.2
  refine (integral_mono (haste_int hh.1 hh.2.1 hp) i₁ fun v => ?_).trans ?_
  · have := mul_le_mul_of_nonneg_right (haste_le hh.1 hh.2.1 v) (hp.2.1 v)
    simp only
    linarith
  · rw [integral_add (hp.2.2.1.const_mul 2) hp.2.2.2,integral_const_mul]
    change 2 * mass p + energy p ≤ _
    rw [h1]
    linarith

theorem haste_gap (hh : Kinetic.Hard γ b) {p q : Density} (hp : Admissible p) (hq : Admissible q) :
    Integrable (fun v => haste γ v * |p v - q v|) ∧ (∫ v, haste γ v * |p v - q v|) ≤ 2 * ∫ v, (1+‖v‖^2) * |p v - q v| := by
  have hi := (wide_int hp hq).const_mul 2
  have hle (v : Vel) : haste γ v * |p v - q v| ≤ 2 * ((1+‖v‖^2) * |p v - q v|) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith [haste_le hh.1 hh.2.1 v,sq_nonneg ‖v‖]) (abs_nonneg _)
  have hi' : Integrable fun v => haste γ v * |p v - q v| :=
    hi.mono' ((haste_meas γ).mul (hp.1.sub hq.1).abs).aestronglyMeasurable (ae_of_all _ fun v => by
      rw [Real.norm_of_nonneg (mul_nonneg (haste_nn γ v) (abs_nonneg _))]
      exact hle v)
  refine ⟨hi',(integral_mono hi' hi hle).trans (le_of_eq (integral_const_mul _ _))⟩

include hh hf hg sf sg in
/-- The distance in the mean is small for short times. -/
theorem mean_step {t B : ℝ} (ht : 0 ≤ t) (hB : ∀ τ ∈ Icc 0 t, gap f g τ ≤ B) :
    (∫ v, |f t v - g t v|) ≤ whole b*(4*(2+E))*(t*B) := by
  have hE := sf.E_nn
  obtain ⟨A,hA⟩ := Free.ample_of_hard hh
  have path {k : Path} (sk : Stream γ b E k) : Integrable (fun p : ℝ × Vel => hardQ (power γ b) (k p.1) p.2) ((volume.restrict (Ioc 0 t)).prod volume) :=
    Free.hard_path hA sk.meas (M := 1+E) (fun τ hτ => ⟨sk.adm τ hτ,by rw [sk.one τ hτ]; linarith [sk.hot hτ]⟩) t
  have hR : Integrable (fun p : ℝ × Vel => (1:ℝ) * drift γ b f g p) ((volume.restrict (Ioc 0 t)).prod volume) := by
    simp only [one_mul]
    exact (path sf).sub (path sg)
  obtain ⟨h₁,h₂⟩ := sign_path (w := fun _ => 1) hh hf hg measurable_const (fun _ => zero_le_one) le_rfl ht hR fun τ hτ => by
    simp only [one_mul]
    exact ((sf.adm τ hτ).2.2.1.sub (sg.adm τ hτ).2.2.1).abs
  have h₀ : (∫ v, (1:ℝ) * |f 0 v - g 0 v|) = 0 := by
    have : (fun v => (1:ℝ) * |f 0 v - g 0 v|) =ᵐ[volume] fun _ => 0 := by
      filter_upwards [hf.1,hg.1] with v a₁ a₂
      rw [a₁,a₂,sub_self,abs_zero,mul_zero]
    rw [integral_congr_ae this,integral_zero]
  rw [h₀,zero_add] at h₂
  simp only [one_mul] at h₁ h₂
  rw [h₂]
  have hB0 : 0 ≤ B := (gap_nn f g 0).trans (hB 0 ⟨le_rfl,ht⟩)
  have h₃ : (∫ τ in Ioc 0 t, ∫ v, sgn (f τ v - g τ v) * drift γ b f g (τ,v)) ≤ ∫ _ in Ioc 0 t, whole b*(4*(2+E))*B := by
    refine setIntegral_mono_on h₁ (integrableOn_const (by simp)) measurableSet_Ioc fun τ hτ => ?_
    have hτ0 := hτ.1.le
    have af := sf.adm τ hτ0
    have ag := sg.adm τ hτ0
    have i₁ := haste_int hh.1 hh.2.1 af
    have i₂ := haste_int hh.1 hh.2.1 ag
    have k₁ := drift_le (w := fun _ => 1) hh af ag fair_one (by simpa using i₁) (by simpa using i₂)
    simp only [one_mul] at k₁
    refine k₁.trans ?_
    have k₂ := (haste_gap hh af ag).2
    have k₃ := hB τ ⟨hτ0,hτ.2⟩
    have k₄ : (∫ v, haste γ v * (f τ v + g τ v)) ≤ 2*(2+E) := by
      have e : (∫ v, haste γ v * (f τ v + g τ v)) = (∫ v, haste γ v * f τ v) + ∫ v, haste γ v * g τ v := by
        rw [← integral_add i₁ i₂]
        exact integral_congr_ae (ae_of_all _ fun v => mul_add _ _ _)
      rw [e]
      linarith [haste_sum hh af (sf.one τ hτ0) (sf.hot hτ0),haste_sum hh ag (sg.one τ hτ0) (sg.hot hτ0)]
    have k₅ : 0 ≤ ∫ v, haste γ v * (f τ v + g τ v) :=
      integral_nonneg fun v => mul_nonneg (haste_nn γ v) (add_nonneg (af.2.1 v) (ag.2.1 v))
    have k₆ : (∫ v, haste γ v * |f τ v - g τ v|) ≤ 2*B := k₂.trans (mul_le_mul_of_nonneg_left k₃ (by norm_num))
    have k₇ := mul_le_mul k₆ k₄ k₅ (by positivity)
    calc _ ≤ whole b * (2*B*(2*(2+E))) := mul_le_mul_of_nonneg_left k₇ (whole_nn b)
      _ = _ := by ring
  refine h₃.trans (le_of_eq ?_)
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le ht,sub_zero]
  ring

/-- The constant of the distance with the weight of the speed. -/
def reach (b : ℝ → ℝ) (E T : ℝ) : ℝ := whole b*(4*(2+E))*(2*Real.sqrt T + 1/2) + 1/2

include hh hf hg sf sg in
theorem speed_step {τ T B : ℝ} (hτ : 0 < τ) (hT : τ ≤ T) (hB : ∀ r ∈ Icc 0 τ, gap f g r ≤ B) :
    (∫ v, haste γ v * |f τ v - g τ v|) ≤ reach b E T * Real.sqrt τ * B := by
  have hE := sf.E_nn
  have hB0 : 0 ≤ B := (gap_nn f g 0).trans (hB 0 ⟨le_rfl,hτ.le⟩)
  have af := sf.adm τ hτ.le
  have ag := sg.adm τ hτ.le
  let r := Real.sqrt τ
  have hr : 0 < r := Real.sqrt_pos.mpr hτ
  have hrr : r*r = τ := Real.mul_self_sqrt hτ.le
  have hrT : r ≤ Real.sqrt T := Real.sqrt_le_sqrt hT
  have hd : Integrable fun v => |f τ v - g τ v| := (af.2.2.1.sub ag.2.2.1).abs
  have hw := wide_int af ag
  have hle (v : Vel) : haste γ v * |f τ v - g τ v| ≤ (2+1/(2*r)) * |f τ v - g τ v| + r/2 * ((1+‖v‖^2) * |f τ v - g τ v|) := by
    have h₁ : ‖v‖^γ ≤ 1 + ‖v‖ := by
      have h₂ := Real.rpow_le_rpow (norm_nonneg v) (by linarith : ‖v‖ ≤ 1+‖v‖) hh.1
      have h₃ := Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg v] : 1 ≤ 1+‖v‖) hh.2.1
      rw [Real.rpow_one] at h₃
      exact h₂.trans h₃
    have h₄ : ‖v‖ ≤ 1/(2*r) + r/2*‖v‖^2 := by
      have e : 1/(2*r) + r/2*‖v‖^2 - ‖v‖ = (r*‖v‖-1)^2/(2*r) := by field_simp; ring
      have : 0 ≤ (r*‖v‖-1)^2/(2*r) := by positivity
      linarith
    have h₅ : haste γ v ≤ (2+1/(2*r)) + r/2*(1+‖v‖^2) := by
      unfold haste
      linarith
    have := mul_le_mul_of_nonneg_right h₅ (abs_nonneg (f τ v - g τ v))
    linarith
  have h₁ := integral_mono (haste_gap hh af ag).1 ((hd.const_mul (2+1/(2*r))).add (hw.const_mul (r/2))) hle
  have h₂ : (∫ v, ((2+1/(2*r)) * |f τ v - g τ v| + r/2 * ((1+‖v‖^2) * |f τ v - g τ v|))) = (2+1/(2*r)) * (∫ v, |f τ v - g τ v|) + r/2 * gap f g τ := by
    rw [integral_add (hd.const_mul _) (hw.const_mul _),integral_const_mul,integral_const_mul]
    rfl
  change _ ≤ ∫ v, ((2+1/(2*r)) * |f τ v - g τ v| + r/2 * ((1+‖v‖^2) * |f τ v - g τ v|)) at h₁
  rw [h₂] at h₁
  have h₃ := mul_le_mul_of_nonneg_left (mean_step hh hf hg sf sg hτ.le hB) (by positivity : 0 ≤ 2+1/(2*r))
  have h₄ := mul_le_mul_of_nonneg_left (hB τ ⟨hτ.le,le_rfl⟩) (by positivity : 0 ≤ r/2)
  let C := whole b*(4*(2+E))
  have hC : 0 ≤ C := mul_nonneg (whole_nn b) (by positivity)
  have h₅ : (2+1/(2*r)) * (C*(τ*B)) = C*(2*r+1/2)*(r*B) := by
    rw [← hrr]
    field_simp
  have h₆ : C*(2*r+1/2)*(r*B) ≤ C*(2*Real.sqrt T+1/2)*(r*B) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hC) (by positivity)
  change _ ≤ (C*(2*Real.sqrt T+1/2) + 1/2)*r*B
  change (2+1/(2*r)) * _ ≤ (2+1/(2*r)) * (C*(τ*B)) at h₃
  rw [h₅] at h₃
  linarith

/-- The moment of the order `2+γ` with all lower ones. -/
def load (γ : ℝ) (k : Path) (τ : ℝ) : ℝ≥0∞ := ∫⁻ v, ENNReal.ofReal (haste γ v * ((1+‖v‖^2) * k τ v))

theorem load_meas {k : Path} (sk : Stream γ b E k) : Measurable (load γ k) := by
  have h₁ : Measurable fun p : ℝ × Vel => ENNReal.ofReal (haste γ p.2 * ((1+‖p.2‖^2) * k p.1 p.2)) :=
    (((haste_meas γ).comp measurable_snd).mul ((by fun_prop : Measurable fun p : ℝ × Vel => 1+‖p.2‖^2).mul sk.meas)).ennreal_ofReal
  exact h₁.lintegral_prod_right'

theorem load_fin (hh : Kinetic.Hard γ b) (hγ : 0 < γ) {k : Path} (sk : Stream γ b E k) {T : ℝ} (hT : 0 < T) :
    (∫⁻ τ in Ioc 0 T, ENNReal.ofReal (Real.sqrt τ) * load γ k τ) < ⊤ := by
  have hE := sk.E_nn
  have h₁ := root_moment hh hγ sk hT
  have hle (τ : ℝ) (hτ : τ ∈ Ioc 0 T) : ENNReal.ofReal (Real.sqrt τ) * load γ k τ ≤
      ENNReal.ofReal (Real.sqrt T) * ENNReal.ofReal (2*(1+E)) + ENNReal.ofReal (Real.sqrt τ) * ∫⁻ v, ENNReal.ofReal (‖v‖^2 * (‖v‖^γ * k τ v)) := by
    have ak := sk.adm τ hτ.1.le
    have hm : Measurable fun v => ENNReal.ofReal (2*((1+‖v‖^2) * k τ v)) :=
      (((by fun_prop : Measurable fun v : Vel => 1+‖v‖^2).mul ak.1).const_mul 2).ennreal_ofReal
    have h₂ : load γ k τ ≤ ENNReal.ofReal (2*(1+E)) + ∫⁻ v, ENNReal.ofReal (‖v‖^2 * (‖v‖^γ * k τ v)) := by
      calc load γ k τ ≤ ∫⁻ v, (ENNReal.ofReal (2*((1+‖v‖^2) * k τ v)) + ENNReal.ofReal (‖v‖^2 * (‖v‖^γ * k τ v))) := by
            refine lintegral_mono fun v => ?_
            have hv := ak.2.1 v
            have hs := Real.rpow_nonneg (norm_nonneg v) γ
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have h₃ := mul_le_mul_of_nonneg_right (speed_le hh.1 hh.2.1 (norm_nonneg v)) hv
            have e : haste γ v * ((1+‖v‖^2) * k τ v) = (1+‖v‖^2) * k τ v + ‖v‖^γ * k τ v + ‖v‖^2 * (‖v‖^γ * k τ v) := by unfold haste; ring
            rw [e]
            linarith
        _ = (∫⁻ v, ENNReal.ofReal (2*((1+‖v‖^2) * k τ v))) + ∫⁻ v, ENNReal.ofReal (‖v‖^2 * (‖v‖^γ * k τ v)) := lintegral_add_left hm _
        _ ≤ _ := by
            refine add_le_add ?_ le_rfl
            rw [← ofReal_integral_eq_lintegral_ofReal ((Tail.moment_int ak).const_mul 2)
              (ae_of_all _ fun v => mul_nonneg (by norm_num) (mul_nonneg (by positivity) (ak.2.1 v))),integral_const_mul,moment_sum ak,sk.one τ hτ.1.le]
            exact ENNReal.ofReal_le_ofReal (by linarith [sk.hot hτ.1.le])
    refine (mul_le_mul_of_nonneg_left h₂ (by positivity)).trans ?_
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt hτ.2)) (by positivity)) le_rfl
  refine (setLIntegral_mono' measurableSet_Ioc hle).trans_lt ?_
  rw [lintegral_add_left measurable_const,setLIntegral_const]
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top) measure_Ioc_lt_top,h₁⟩

theorem load_int {k : Path} (sk : Stream γ b E k) {τ : ℝ} (hτ : 0 ≤ τ) (h : load γ k τ < ⊤) :
    Integrable (fun v => haste γ v * ((1+‖v‖^2) * k τ v)) ∧ (∫ v, haste γ v * ((1+‖v‖^2) * k τ v)) = (load γ k τ).toReal := by
  have ak := sk.adm τ hτ
  have hm : Measurable fun v => haste γ v * ((1+‖v‖^2) * k τ v) := (haste_meas γ).mul ((by fun_prop : Measurable fun v : Vel => 1+‖v‖^2).mul ak.1)
  have h0 (v) : 0 ≤ haste γ v * ((1+‖v‖^2) * k τ v) := mul_nonneg (haste_nn γ v) (mul_nonneg (by positivity) (ak.2.1 v))
  refine ⟨⟨hm.aestronglyMeasurable,?_⟩,?_⟩
  · rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ h0)]
    exact h
  · exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h0) hm.aestronglyMeasurable

/-- The collision operator with the weight of the energy, away from the time zero. -/
theorem operator_int (hh : Kinetic.Hard γ b) (hγ : 0 < γ) {k : Path} (sk : Stream γ b E k) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    Integrable (fun p : ℝ × Vel => (1+‖p.2‖^2) * hardQ (power γ b) (k p.1) p.2) ((volume.restrict (Ioc s t)).prod volume) := by
  have hE := sk.E_nn
  have hm : Measurable fun p : ℝ × Vel => (1+‖p.2‖^2) * hardQ (power γ b) (k p.1) p.2 :=
    (by fun_prop : Measurable fun p : ℝ × Vel => 1+‖p.2‖^2).mul (hard_meas (γ := γ) hh.2.2.1.1 sk.meas)
  have hfin := load_fin hh hγ sk (hs.trans_le hst)
  have hsub : Ioc s t ⊆ Ioc 0 t := Ioc_subset_Ioc_left hs.le
  have hfin' : (∫⁻ τ in Ioc s t, ENNReal.ofReal (Real.sqrt τ) * load γ k τ) < ⊤ := (lintegral_mono_set hsub).trans_lt hfin
  refine ⟨hm.aestronglyMeasurable,?_⟩
  rw [HasFiniteIntegral,lintegral_prod _ hm.enorm.aemeasurable]
  let C := whole b*(2*(2+E))
  have hC : 0 ≤ C := mul_nonneg (whole_nn b) (by positivity)
  have hr : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  refine lt_of_le_of_lt (lintegral_mono_ae (g := fun τ => ENNReal.ofReal (C/Real.sqrt s) * (ENNReal.ofReal (Real.sqrt τ) * load γ k τ)) ?_) ?_
  · have hae : ∀ᵐ τ ∂volume.restrict (Ioc s t), ENNReal.ofReal (Real.sqrt τ) * load γ k τ < ⊤ :=
      ae_lt_top ((Real.continuous_sqrt.measurable.ennreal_ofReal).mul (load_meas sk)) hfin'.ne
    filter_upwards [hae,ae_restrict_mem measurableSet_Ioc] with τ h₁ hτ
    have hτ0 : 0 < τ := hs.trans hτ.1
    have hrt : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ0
    have hl : load γ k τ < ⊤ := by
      by_contra hn
      rw [not_lt_top_iff.mp hn,ENNReal.mul_top (ENNReal.ofReal_pos.mpr hrt).ne'] at h₁
      exact lt_irrefl _ h₁
    have ak := sk.adm τ hτ0.le
    obtain ⟨i₁,e₁⟩ := load_int sk hτ0.le hl
    obtain ⟨j₁,j₂⟩ := forth_wide hh ak fair_energy i₁
    have h₂ := wide_first hh ak fair_energy j₁ (Q := hardQ (power γ b) (k τ)) rfl
    have h₃ : (∫⁻ v, ‖(1+‖v‖^2) * hardQ (power γ b) (k τ) v‖ₑ) = ∫⁻ v, ENNReal.ofReal ((1+‖v‖^2) * |hardQ (power γ b) (k τ) v|) := by
      refine lintegral_congr fun v => ?_
      rw [Real.enorm_eq_ofReal_abs,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1+‖v‖^2)]
    change (∫⁻ v, ‖(1+‖v‖^2) * hardQ (power γ b) (k τ) v‖ₑ) ≤ _
    rw [h₃]
    refine h₂.trans ((ENNReal.ofReal_le_ofReal j₂).trans ?_)
    have h₄ := haste_sum hh ak (sk.one τ hτ0.le) (sk.hot hτ0.le)
    have h₅ : 0 ≤ (load γ k τ).toReal := ENNReal.toReal_nonneg
    have h₆ : load γ k τ = ENNReal.ofReal (load γ k τ).toReal := (ENNReal.ofReal_toReal hl.ne).symm
    rw [e₁]
    conv_rhs => rw [h₆]
    rw [← ENNReal.ofReal_mul hrt.le,← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h₇ : 1 ≤ Real.sqrt τ/Real.sqrt s := (one_le_div hr).mpr (Real.sqrt_le_sqrt hτ.1.le)
    calc whole b*(2*((load γ k τ).toReal * ∫ v, haste γ v * k τ v)) ≤ whole b*(2*((load γ k τ).toReal * (2+E))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₄ h₅) (by norm_num)) (whole_nn b)
      _ = C*(load γ k τ).toReal*1 := by simp only [C]; ring
      _ ≤ C*(load γ k τ).toReal*(Real.sqrt τ/Real.sqrt s) := mul_le_mul_of_nonneg_left h₇ (mul_nonneg hC h₅)
      _ = _ := by ring
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin'

/-- The kernel of the last inequality. -/
def grind (γ : ℝ) (f g : Path) (τ : ℝ) : ℝ := (ENNReal.ofReal (Real.sqrt τ) * load γ f τ).toReal + (ENNReal.ofReal (Real.sqrt τ) * load γ g τ).toReal

theorem grind_nn (γ : ℝ) (f g : Path) (τ : ℝ) : 0 ≤ grind γ f g τ := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

theorem grind_int (hh : Kinetic.Hard γ b) (hγ : 0 < γ) (sf : Stream γ b E f) (sg : Stream γ b E g) {T : ℝ} (hT : 0 < T) :
    IntegrableOn (grind γ f g) (Ioc 0 T) := by
  have hm {k : Path} (sk : Stream γ b E k) : Measurable fun τ => ENNReal.ofReal (Real.sqrt τ) * load γ k τ :=
    (Real.continuous_sqrt.measurable.ennreal_ofReal).mul (load_meas sk)
  exact (integrable_toReal_of_lintegral_ne_top (hm sf).aemeasurable (load_fin hh hγ sf hT).ne).add
    (integrable_toReal_of_lintegral_ne_top (hm sg).aemeasurable (load_fin hh hγ sg hT).ne)

include hh hf hg sf sg in
/-- The distance with the weight of the energy, away from the time zero. -/
theorem gap_step (hγ : 0 < γ) {s t T B : ℝ} (hs : 0 < s) (hst : s ≤ t) (htT : t ≤ T) (hB : ∀ τ ∈ Icc 0 t, gap f g τ ≤ B) :
    gap f g t ≤ gap f g s + whole b * reach b E T * B * ∫ τ in Ioc s t, grind γ f g τ := by
  have hT : 0 < T := by linarith
  have hR : Integrable (fun p : ℝ × Vel => (1+‖p.2‖^2) * drift γ b f g p) ((volume.restrict (Ioc s t)).prod volume) := by
    refine ((operator_int hh hγ sf hs hst).sub (operator_int hh hγ sg hs hst)).congr (ae_of_all _ fun p => ?_)
    simp only [drift,Pi.sub_apply]
    ring
  obtain ⟨h₁,h₂⟩ := sign_path (w := fun v => 1+‖v‖^2) hh hf hg (by fun_prop) (fun v => by positivity) hs.le hst hR
    fun τ hτ => wide_int (sf.adm τ hτ) (sg.adm τ hτ)
  have hgi : IntegrableOn (grind γ f g) (Ioc s t) := (grind_int hh hγ sf sg hT).mono_set
    ((Ioc_subset_Ioc_left hs.le).trans (Ioc_subset_Ioc_right htT))
  change gap f g t = gap f g s + _ at h₂
  rw [h₂,← integral_const_mul]
  refine add_le_add le_rfl (integral_mono_ae h₁ (hgi.const_mul _) ?_)
  have hsub : Ioc s t ⊆ Ioc 0 T := (Ioc_subset_Ioc_left hs.le).trans (Ioc_subset_Ioc_right htT)
  have hae {k : Path} (sk : Stream γ b E k) : ∀ᵐ τ ∂volume.restrict (Ioc s t), ENNReal.ofReal (Real.sqrt τ) * load γ k τ < ⊤ :=
    ae_lt_top ((Real.continuous_sqrt.measurable.ennreal_ofReal).mul (load_meas sk)) ((lintegral_mono_set hsub).trans_lt (load_fin hh hγ sk hT)).ne
  filter_upwards [hae sf,hae sg,ae_restrict_mem measurableSet_Ioc] with τ a₁ a₂ hτ
  have hτ0 : 0 < τ := hs.trans hτ.1
  have hrt : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ0
  have hfinite {x : ℝ≥0∞} (hx : ENNReal.ofReal (Real.sqrt τ) * x < ⊤) : x < ⊤ := by
    by_contra hn
    rw [not_lt_top_iff.mp hn,ENNReal.mul_top (ENNReal.ofReal_pos.mpr hrt).ne'] at hx
    exact lt_irrefl _ hx
  obtain ⟨i₁,e₁⟩ := load_int sf hτ0.le (hfinite a₁)
  obtain ⟨i₂,e₂⟩ := load_int sg hτ0.le (hfinite a₂)
  have af := sf.adm τ hτ0.le
  have ag := sg.adm τ hτ0.le
  have k₁ := drift_le hh af ag fair_energy i₁ i₂
  have k₂ := speed_step hh hf hg sf sg hτ0 (hτ.2.trans htT) fun r hr => hB r ⟨hr.1,hr.2.trans hτ.2⟩
  have k₃ : (∫ v, haste γ v * ((1+‖v‖^2) * (f τ v + g τ v))) = (load γ f τ).toReal + (load γ g τ).toReal := by
    rw [← e₁,← e₂,← integral_add i₁ i₂]
    exact integral_congr_ae (ae_of_all _ fun v => by ring)
  have k₄ : 0 ≤ (load γ f τ).toReal + (load γ g τ).toReal := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have k₅ : grind γ f g τ = Real.sqrt τ * ((load γ f τ).toReal + (load γ g τ).toReal) := by
    unfold grind
    rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal hrt.le]
    ring
  rw [k₃] at k₁
  refine k₁.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right k₂ k₄) (whole_nn b)).trans (le_of_eq ?_))
  rw [k₅]
  ring

end steps

/-- The conservative solution with a constant energy is unique. -/
theorem unique_kept : UniqueKept := by
  intro γ b hγ hh f₀ h0 f g kf kg
  let E := energy f₀
  have sf := stream_of hh h0 (le_refl E) kf
  have sg := stream_of hh h0 (le_refl E) kg
  have hE := sf.E_nn
  have hcont := gap_cont sf sg (fun t ht => (kf.1.2.2.1 t ht).2.2.2.2) (fun t ht => (kg.1.2.2.1 t ht).2.2.2.2)
  have hzero : gap f g 0 = 0 := by
    have : (fun v => (1+‖v‖^2) * |f 0 v - g 0 v|) =ᵐ[volume] fun _ => 0 := by
      filter_upwards [kf.1.1,kg.1.1] with v a₁ a₂
      rw [a₁,a₂,sub_self,abs_zero,mul_zero]
    rw [gap,integral_congr_ae this,integral_zero]
  have hall (T : ℝ) (hT : 0 < T) : ∀ τ ∈ Ico 0 T, gap f g τ = 0 := by
    let S : Set ℝ := ⋂ τ ∈ {τ | τ ∈ Icc 0 T ∧ gap f g τ ≠ 0}, Iic τ
    have hS : IsClosed S := isClosed_biInter fun _ _ => isClosed_Iic
    have hmem (x : ℝ) : x ∈ S ↔ ∀ τ ∈ Icc 0 T, gap f g τ ≠ 0 → x ≤ τ := by
      simp only [S,mem_iInter,mem_setOf_eq,mem_Iic,and_imp]
    have h0S : (0:ℝ) ∈ S := (hmem 0).mpr fun τ hτ _ => hτ.1
    let C := whole b * reach b E T
    have hC : 0 ≤ C := mul_nonneg (whole_nn b) (add_nonneg (mul_nonneg (mul_nonneg (whole_nn b) (by positivity)) (by positivity)) (by norm_num))
    have hgi := grind_int hh hγ sf sg hT
    have hsub : Icc 0 T ⊆ S := by
      refine (hS.inter isClosed_Icc).Icc_subset_of_forall_exists_gt h0S fun x hx y hy => ?_
      obtain ⟨hxS,hx0,hxT⟩ := hx
      have hxy : x < y := hy
      have hbefore (τ : ℝ) (hτ : τ ∈ Ico 0 x) : gap f g τ = 0 := by
        by_contra hn
        exact absurd ((hmem x).mp hxS τ ⟨hτ.1,(hτ.2.trans hxT).le⟩ hn) (not_le.mpr hτ.2)
      have hat : gap f g x = 0 := by
        rcases hx0.eq_or_lt with h | h
        · rw [← h]
          exact hzero
        · have : (𝓝[Ico 0 x] x).NeBot := by
            rw [← mem_closure_iff_nhdsWithin_neBot,closure_Ico h.ne]
            exact ⟨h.le,le_rfl⟩
          have h₁ : Tendsto (gap f g) (𝓝[Ico 0 x] x) (𝓝 (gap f g x)) := (hcont x hx0).mono_left (nhdsWithin_mono _ fun τ hτ => hτ.1)
          refine tendsto_nhds_unique h₁ (tendsto_const_nhds.congr' ?_)
          filter_upwards [self_mem_nhdsWithin] with τ hτ using (hbefore τ hτ).symm
      have hon (τ : ℝ) (hτ : τ ∈ Icc 0 x) : gap f g τ = 0 := by
        rcases hτ.2.eq_or_lt with h | h
        · rw [h]
          exact hat
        · exact hbefore τ ⟨hτ.1,h⟩
      -- a short interval
      have hgx : IntegrableOn (grind γ f g) (Ioc x T) := hgi.mono_set (Ioc_subset_Ioc_left hx0)
      obtain ⟨z,hz₁,hz₂⟩ : ∃ z, z ∈ Ioc x (min y T) ∧ C * (∫ τ in Ioc x z, grind γ f g τ) ≤ 1/2 := by
        have h₁ : IntegrableOn (grind γ f g) (uIcc x T) := by
          rw [uIcc_of_le hxT.le,integrableOn_Icc_iff_integrableOn_Ioc]
          exact hgx
        have h₂ := (intervalIntegral.continuousOn_primitive_interval h₁) x left_mem_uIcc
        have h₃ : Tendsto (fun z => C * ∫ τ in x..z, grind γ f g τ) (𝓝[uIcc x T] x) (𝓝 (C * ∫ τ in x..x, grind γ f g τ)) := h₂.const_mul C
        rw [intervalIntegral.integral_same,mul_zero,uIcc_of_le hxT.le] at h₃
        have h₄ : Tendsto (fun z => C * ∫ τ in x..z, grind γ f g τ) (𝓝[>] x) (𝓝 0) := by
          refine h₃.mono_left ?_
          rw [← nhdsWithin_Ioc_eq_nhdsGT hxT]
          exact nhdsWithin_mono _ Ioc_subset_Icc_self
        have h₅ : ∀ᶠ z in 𝓝[>] x, z ∈ Ioc x (min y T) := Ioc_mem_nhdsGT (lt_min hxy hxT)
        obtain ⟨z,a₁,a₂⟩ := ((h₄.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))).and h₅).exists
        refine ⟨z,a₂,?_⟩
        rw [← intervalIntegral.integral_of_le a₂.1.le]
        exact a₁.le
      have hzT : z ≤ T := hz₁.2.trans (min_le_right _ _)
      have hhalf (n : ℕ) : ∀ τ ∈ Icc 0 z, gap f g τ ≤ 2*(1+E)*(1/2)^n := by
        induction n with
        | zero =>
          intro τ hτ
          rw [pow_zero,mul_one]
          exact gap_le sf sg hτ.1
        | succ n ih =>
          intro t ht
          have hB : 0 ≤ 2*(1+E)*(1/2)^n := by positivity
          rcases le_or_gt t x with h | h
          · rw [hon t ⟨ht.1,h⟩]
            positivity
          have h₁ : ∀ s ∈ Ioo x t, gap f g t ≤ gap f g s + 2*(1+E)*(1/2)^(n+1) := by
            intro s hs
            have h₂ := gap_step hh kf.1 kg.1 sf sg hγ (hx0.trans_lt hs.1) hs.2.le (ht.2.trans hzT) (B := 2*(1+E)*(1/2)^n) fun τ hτ => ih τ ⟨hτ.1,hτ.2.trans ht.2⟩
            have h₃ : (∫ τ in Ioc s t, grind γ f g τ) ≤ ∫ τ in Ioc x z, grind γ f g τ :=
              setIntegral_mono_set (hgx.mono_set (Ioc_subset_Ioc_right hzT)) (ae_of_all _ fun τ => grind_nn γ f g τ)
                (ae_of_all _ fun τ hτ => Ioc_subset_Ioc hs.1.le ht.2 hτ)
            have h₄ := (mul_le_mul_of_nonneg_left h₃ hC).trans hz₂
            have h₅ := mul_le_mul_of_nonneg_right h₄ hB
            have e₁ : whole b * reach b E T * (2*(1+E)*(1/2)^n) * (∫ τ in Ioc s t, grind γ f g τ) = C * (∫ τ in Ioc s t, grind γ f g τ) * (2*(1+E)*(1/2)^n) := by
              simp only [C]
              ring
            have e₂ : 2*(1+E)*(1/2)^(n+1) = 1/2*(2*(1+E)*(1/2)^n) := by rw [pow_succ]; ring
            rw [e₁] at h₂
            rw [e₂]
            linarith
          have : (𝓝[Ioo x t] x).NeBot := by
            rw [← mem_closure_iff_nhdsWithin_neBot,closure_Ioo h.ne]
            exact ⟨le_rfl,h.le⟩
          have h₂ : Tendsto (gap f g) (𝓝[Ioo x t] x) (𝓝 (gap f g x)) := (hcont x hx0).mono_left (nhdsWithin_mono _ fun τ hτ => hx0.trans hτ.1.le)
          have h₃ := ge_of_tendsto (h₂.add_const (2*(1+E)*(1/2)^(n+1))) (by
            filter_upwards [self_mem_nhdsWithin] with s hs using h₁ s hs)
          rwa [hat,zero_add] at h₃
      have hnull (τ : ℝ) (hτ : τ ∈ Icc 0 z) : gap f g τ = 0 := by
        refine le_antisymm ?_ (gap_nn f g τ)
        have h₁ : Tendsto (fun n : ℕ => 2*(1+E)*(1/2:ℝ)^n) atTop (𝓝 (2*(1+E)*0)) :=
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _
        rw [mul_zero] at h₁
        exact ge_of_tendsto' h₁ fun n => hhalf n τ hτ
      refine ⟨z,(hmem z).mpr fun τ hτ hn => ?_,hz₁.1,hz₁.2.trans (min_le_left _ _)⟩
      by_contra hlt
      exact hn (hnull τ ⟨hτ.1,(not_le.mp hlt).le⟩)
    intro τ hτ
    by_contra hn
    exact absurd ((hmem T).mp (hsub ⟨hT.le,le_rfl⟩) τ ⟨hτ.1,hτ.2.le⟩ hn) (not_le.mpr hτ.2)
  intro t ht
  have h₁ := hall (t+1) (by linarith) t ⟨ht,by linarith⟩
  have h₂ := (integral_eq_zero_iff_of_nonneg (fun v => by positivity) (wide_int (sf.adm t ht) (sg.adm t ht))).mp h₁
  filter_upwards [h₂] with v hv
  have h₃ : (1+‖v‖^2) * |f t v - g t v| = 0 := hv
  have h₄ : |f t v - g t v| = 0 := (mul_eq_zero.mp h₃).resolve_left (by positivity)
  exact sub_eq_zero.mp (abs_eq_zero.mp h₄)

end Kinetic.Kac.Hard.Uniq
end
