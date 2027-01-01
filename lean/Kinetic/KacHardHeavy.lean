module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacHardLarge

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac.Hard
open Weak

variable {γ A : ℝ} {b : ℝ → ℝ}

/-- The gain of a collision that starts at a large value and leads to ordinary ones. -/
theorem heavy_point {β x y F m K : ℝ} (hβ : 0 < β) (hm : 0 < m) (hK : 0 < K) (hF : 1 ≤ F) (hx : m*F ≤ x) (hy0 : 0 ≤ y)
    (hy : y ≤ K^2) (h₁ : 2*K^2 ≤ m*F) (h₂ : (K^2/m)^2 ≤ F) :
    ENNReal.ofReal (β * (m/4 * (F * Real.log F))) ≤ diss β x y := by
  have hF0 : 0 < F := by linarith
  have hmF : 0 < m*F := by positivity
  have hx0 : 0 < x := by linarith
  have hxy : x ≠ y := by intro h; rw [h] at hx; nlinarith [sq_nonneg K]
  unfold diss
  rw [if_neg (by push Not; exact ⟨hβ.ne',hxy⟩)]
  split_ifs with h0
  · exact le_top
  push Not at h0
  have hy1 : 0 < y := lt_of_le_of_ne hy0 (Ne.symm h0.2)
  refine ENNReal.ofReal_le_ofReal ?_
  have hd : m*F/2 ≤ x - y := by linarith
  have hr : Real.sqrt F ≤ x/y := by
    rw [le_div_iff₀ hy1]
    have h₃ : K^2/m ≤ Real.sqrt F := Real.le_sqrt_of_sq_le h₂
    have h₄ : K^2 ≤ m * Real.sqrt F := by rwa [div_le_iff₀ hm,mul_comm] at h₃
    have h₅ := Real.mul_self_sqrt hF0.le
    calc Real.sqrt F * y ≤ Real.sqrt F * (m * Real.sqrt F) := mul_le_mul_of_nonneg_left (hy.trans h₄) (Real.sqrt_nonneg _)
      _ = m * F := by linear_combination m * h₅
      _ ≤ x := hx
  have hl : (1/2) * Real.log F ≤ Real.log (x/y) := by
    have := Real.log_le_log (Real.sqrt_pos.mpr hF0) hr
    rw [Real.log_sqrt hF0.le] at this
    linarith
  have hlF : 0 ≤ Real.log F := Real.log_nonneg hF
  have h₆ := mul_le_mul hd hl (by positivity) (by linarith)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) h₆) hβ.le
  ring

/-- Lemma 13.4 for kernels between two constants. The production sees the large values of a density. -/
theorem large_values (h : Cap γ b A) (hb : TwoSided b) (M H : ℝ) : ∃ K, 1 ≤ K ∧ ∃ C, 0 < C ∧ ∀ f, Admissible f →
    mass f = 1 → mass f + energy f ≤ M → EntropyFinite f → entropy f ≤ H →
    (∫⁻ v in {v | K < f v}, ENNReal.ofReal (f v * Real.log (f v))) ≤ ENNReal.ofReal C * productionB (power γ b) f := by
  let := sphere_prob
  obtain ⟨_,cb,hcb,_,_,hbb⟩ := hb
  obtain ⟨k,hk⟩ := (((entropyLevel_limit M H).eventually (gt_mem_nhds (show (0:ℝ) < 1/8 by norm_num))).and
    (eventually_ge_atTop 1)).exists
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk.2
  let K₀ : ℝ := 2*k
  have hK₀ : 0 < K₀ := by positivity
  let R : ℝ := 2 * Real.sqrt (max M 1)
  have hR : 0 < R := by positivity
  have hR2 : 4*M ≤ R^2 := by
    simp only [R,mul_pow,Real.sq_sqrt (zero_le_one.trans (le_max_right M 1))]
    linarith [le_max_left M 1]
  let β := (volume (Metric.closedBall (0:Vel) R)).toReal
  have hβf : volume (Metric.closedBall (0:Vel) R) ≠ ⊤ := measure_closedBall_lt_top.ne
  have hβ0 : 0 ≤ β := ENNReal.toReal_nonneg
  let m₀ : ℝ := 1/(4*(β+1))
  have hm₀ : 0 < m₀ := by positivity
  let η : ℝ := 1/(4*K₀)
  have hη : 0 < η := by positivity
  let β₁ := (volume (Metric.ball (0:Vel) 1)).toReal
  have hβ₁0 : 0 ≤ β₁ := ENNReal.toReal_nonneg
  let r : ℝ := min 1 (η/(4*(β₁+1)))
  have hr : 0 < r := lt_min one_pos (by positivity)
  have hr1 : r ≤ 1 := min_le_left _ _
  have hball (v : Vel) : volume (Metric.ball v r) ≤ ENNReal.ofReal (η/4) := by
    rw [Measure.addHaar_ball _ _ hr.le,show Module.finrank ℝ Vel = 3 by simp,
      ← ENNReal.ofReal_toReal (measure_ball_lt_top (x := (0:Vel)) (r := 1)).ne,← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h₁ : r^3 ≤ r := by nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hr1),sq_nonneg r]
    have h₂ : r ≤ η/(4*(β₁+1)) := min_le_right _ _
    calc r^3 * β₁ ≤ (η/(4*(β₁+1))) * (β₁+1) := mul_le_mul (h₁.trans h₂) (by linarith) hβ₁0 (by positivity)
      _ = η/4 := by field_simp
  let K₁ : ℝ := 512/η
  have hK₁ : 0 < K₁ := by positivity
  let K : ℝ := max 1 (max (2*K₁^2/m₀) ((K₁^2/m₀)^2))
  let ρ : ℝ := cb * r^γ
  have hρ : 0 < ρ := mul_pos hcb (Real.rpow_pos_of_pos hr γ)
  let C : ℝ := 4 * (ρ * (m₀/4) * (η/4))⁻¹
  have hC : 0 < C := by positivity
  refine ⟨K,le_max_left _ _,C,hC,fun f hf hf1 hfM hfe hfH => ?_⟩
  have hfT := tame_of_entropy hf hfM hfe hfH
  have hfi := hf.2.2.1
  have hfm := hf.1
  -- most partners are ordinary
  let W : Set Vel := {w | ‖w‖ ≤ R ∧ m₀ ≤ f w ∧ f w ≤ K₀}
  have hWm : MeasurableSet W := (measurableSet_le measurable_norm measurable_const).inter
    ((measurableSet_le measurable_const hfm).inter (measurableSet_le hfm measurable_const))
  have hWη : ENNReal.ofReal η ≤ volume W := by
    have hWfin : volume W ≠ ⊤ := ne_top_of_le_ne_top hβf (measure_mono fun w hw => mem_closedBall_zero_iff.mpr hw.1)
    have hpt (w : Vel) : f w ≤ W.indicator f w + ‖w‖^2 * f w / R^2 + 2 * excess k f w +
        (Metric.closedBall (0:Vel) R).indicator (fun _ => m₀) w := by
      have h₀ := hf.2.1 w
      have h₁ : 0 ≤ ‖w‖^2 * f w / R^2 := by positivity
      have h₂ := excess_nn (k:ℝ) f w
      have h₃ : 0 ≤ (Metric.closedBall (0:Vel) R).indicator (fun _ => m₀) w := indicator_nonneg (fun _ _ => hm₀.le) w
      have h₄ : 0 ≤ W.indicator f w := indicator_nonneg (fun w _ => hf.2.1 w) w
      by_cases a₁ : ‖w‖ ≤ R
      swap
      · have : f w ≤ ‖w‖^2 * f w / R^2 := by
          rw [le_div_iff₀ (by positivity)]
          have : R^2 ≤ ‖w‖^2 := pow_le_pow_left₀ hR.le (not_le.mp a₁).le 2
          nlinarith
        linarith
      by_cases a₂ : m₀ ≤ f w
      swap
      · rw [indicator_of_mem (mem_closedBall_zero_iff.mpr a₁)] at h₃ ⊢
        linarith [not_le.mp a₂]
      by_cases a₃ : f w ≤ K₀
      swap
      · have h₅ : f w - k ≤ excess k f w := le_max_left _ _
        have : K₀ < f w := not_le.mp a₃
        simp only [K₀] at this
        linarith
      · rw [indicator_of_mem (show w ∈ W from ⟨a₁,a₂,a₃⟩)] at h₄ ⊢
        linarith
    have i₁ : Integrable (W.indicator f) := hfi.indicator hWm
    have i₂ : Integrable (fun w => ‖w‖^2 * f w / R^2) := hf.2.2.2.div_const _
    have i₃ : Integrable (fun w => 2 * excess k f w) := (excess_int hf (Nat.cast_nonneg k)).const_mul 2
    have i₄ : Integrable ((Metric.closedBall (0:Vel) R).indicator fun _ => m₀) :=
      (integrableOn_const hβf : IntegrableOn (fun _ : Vel => m₀) (Metric.closedBall (0:Vel) R)).integrable_indicator
        measurableSet_closedBall
    have i₁₂ : Integrable (fun w => W.indicator f w + ‖w‖^2 * f w / R^2) := i₁.add i₂
    have i₁₃ : Integrable (fun w => W.indicator f w + ‖w‖^2 * f w / R^2 + 2 * excess k f w) := i₁₂.add i₃
    have hint := integral_mono hfi (i₁₃.add i₄) hpt
    have e : (∫ w, (W.indicator f w + ‖w‖^2 * f w / R^2 + 2 * excess k f w +
        (Metric.closedBall (0:Vel) R).indicator (fun _ => m₀) w)) =
        (∫ w in W, f w) + energy f / R^2 + 2 * (∫ w, excess k f w) + β * m₀ := by
      rw [integral_add i₁₃ i₄,integral_add i₁₂ i₃,integral_add i₁ i₂,integral_indicator hWm,integral_div,integral_const_mul,
        integral_indicator measurableSet_closedBall,setIntegral_const]
      rfl
    change (∫ v, f v) ≤ ∫ w, (W.indicator f w + ‖w‖^2 * f w / R^2 + 2 * excess k f w +
        (Metric.closedBall (0:Vel) R).indicator (fun _ => m₀) w) at hint
    rw [e] at hint
    have b₁ : energy f / R^2 ≤ 1/4 := by
      rw [div_le_iff₀ (by positivity)]
      have := mass_nn hf
      linarith
    have b₂ : (∫ w, excess k f w) ≤ 1/8 := (hfT.high k).trans hk.1.le
    have b₃ : β * m₀ ≤ 1/4 := by
      simp only [m₀]
      rw [mul_one_div,div_le_iff₀ (by positivity)]
      linarith
    have b₄ : (∫ w in W, f w) ≤ K₀ * (volume W).toReal := by
      have := setIntegral_mono_on hfi.integrableOn (integrableOn_const hWfin) hWm (fun w (hw : w ∈ W) => hw.2.2)
      rwa [setIntegral_const,smul_eq_mul,mul_comm] at this
    have b₅ : (1:ℝ) ≤ (∫ w in W, f w) + energy f / R^2 + 2 * (∫ w, excess k f w) + β * m₀ := hf1 ▸ hint
    rw [ENNReal.ofReal_le_iff_le_toReal hWfin]
    simp only [η]
    rw [div_le_iff₀ (by positivity)]
    linarith
  -- few values are large
  let S : Set Vel := {v | K₁ < f v}
  have hSm : MeasurableSet S := measurableSet_lt measurable_const hfm
  have hSv : volume S ≤ ENNReal.ofReal (1/K₁) := by
    have h₁ := mul_meas_ge_le_lintegral (μ := (volume : Measure Vel)) hfm.ennreal_ofReal (ENNReal.ofReal K₁)
    rw [← ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ hf.2.1),show (∫ v, f v) = 1 from hf1,ENNReal.ofReal_one] at h₁
    rw [ENNReal.ofReal_div_of_pos hK₁,ENNReal.ofReal_one,ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hK₁).ne')
      (Or.inl ENNReal.ofReal_ne_top),mul_comm]
    have h₂ : S ⊆ {v | ENNReal.ofReal K₁ ≤ ENNReal.ofReal (f v)} := fun v hv => ENNReal.ofReal_le_ofReal (le_of_lt hv)
    exact (mul_le_mul_of_nonneg_left (measure_mono h₂) (by positivity)).trans h₁
  -- the good collisions of one particle
  let N (σ : Direction) := dirMap (LinearIsometryEquiv.neg ℝ) σ
  have hs : Measurable fun x : Vel × (Vel × Direction) => struck x.1 x.2.2 x.2.1 := by unfold struck; fun_prop
  have hs' : Measurable fun x : Vel × (Vel × Direction) => struck x.1 (N x.2.2) x.2.1 := by
    have : Measurable fun x : Vel × (Vel × Direction) => (x.1,(x.2.1,N x.2.2)) :=
      measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk ((dirMap_continuous _).measurable.comp (measurable_snd.comp measurable_snd)))
    exact hs.comp this
  let G : Set (Vel × (Vel × Direction)) := {x | K < f x.1 ∧ (x.2.1 ∈ W ∧ r ≤ ‖x.1 - x.2.1‖ ∧ mid (x.1-x.2.1) x.2.2) ∧
    f (struck x.1 x.2.2 x.2.1) ≤ K₁ ∧ f (struck x.1 (N x.2.2) x.2.1) ≤ K₁}
  have hGm : MeasurableSet G := by
    have m₁ : MeasurableSet {x : Vel × (Vel × Direction) | K < f x.1} := measurableSet_lt measurable_const (hfm.comp measurable_fst)
    have m₂ : MeasurableSet {x : Vel × (Vel × Direction) | x.2.1 ∈ W} := hWm.preimage (measurable_fst.comp measurable_snd)
    have m₃ : MeasurableSet {x : Vel × (Vel × Direction) | r ≤ ‖x.1 - x.2.1‖} :=
      measurableSet_le measurable_const (by fun_prop : Measurable fun x : Vel × (Vel × Direction) => ‖x.1 - x.2.1‖)
    have m₄ : MeasurableSet {x : Vel × (Vel × Direction) | mid (x.1-x.2.1) x.2.2} :=
      mid_meas.preimage (by fun_prop : Measurable fun x : Vel × (Vel × Direction) => (x.1-x.2.1,x.2.2))
    have m₅ : MeasurableSet {x : Vel × (Vel × Direction) | f (struck x.1 x.2.2 x.2.1) ≤ K₁} := measurableSet_le (hfm.comp hs) measurable_const
    have m₆ : MeasurableSet {x : Vel × (Vel × Direction) | f (struck x.1 (N x.2.2) x.2.1) ≤ K₁} := measurableSet_le (hfm.comp hs') measurable_const
    exact m₁.inter ((m₂.inter (m₃.inter m₄)).inter (m₅.inter m₆))
  have hslice (v : Vel) (hv : K < f v) : ENNReal.ofReal (η/4) ≤ ((volume : Measure Vel).prod sphereLaw) (Prod.mk v ⁻¹' G) := by
    let P : Set (Vel × Direction) := {x | x.1 ∈ W ∧ r ≤ ‖v - x.1‖ ∧ mid (v-x.1) x.2}
    let B : Set (Vel × Direction) := {x | x.1 ≠ v ∧ mid (v-x.1) x.2 ∧ (struck v x.2 x.1 ∈ S ∨ struck v (N x.2) x.1 ∈ S)}
    have hsub : P ⊆ (Prod.mk v ⁻¹' G) ∪ B := by
      rintro ⟨w,σ⟩ ⟨p₁,p₂,p₃⟩
      by_cases q₁ : struck v σ w ∈ S ∨ struck v (N σ) w ∈ S
      · refine Or.inr ⟨fun h' => ?_,p₃,q₁⟩
        have h' : w = v := h'
        rw [show ((w,σ) : Vel × Direction).1 = v from h',sub_self,norm_zero] at p₂
        linarith
      · push Not at q₁
        exact Or.inl ⟨hv,⟨p₁,p₂,p₃⟩,not_lt.mp q₁.1,not_lt.mp q₁.2⟩
    have hPm : MeasurableSet P := by
      have m₂ : MeasurableSet {x : Vel × Direction | x.1 ∈ W} := hWm.preimage measurable_fst
      have m₃ : MeasurableSet {x : Vel × Direction | r ≤ ‖v - x.1‖} :=
        measurableSet_le measurable_const (by fun_prop : Measurable fun x : Vel × Direction => ‖v - x.1‖)
      have m₄ : MeasurableSet {x : Vel × Direction | mid (v-x.1) x.2} :=
        mid_meas.preimage (by fun_prop : Measurable fun x : Vel × Direction => (v-x.1,x.2))
      exact m₂.inter (m₃.inter m₄)
    have hPl : ENNReal.ofReal (3*η/8) ≤ ((volume : Measure Vel).prod sphereLaw) P := by
      have h₁ : ENNReal.ofReal (3*η/4) ≤ volume (W \ Metric.ball v r) := by
        have h₂ := le_measure_diff (μ := (volume : Measure Vel)) (s₁ := W) (s₂ := Metric.ball v r)
        refine le_trans ?_ h₂
        refine le_trans (le_of_eq ?_) (tsub_le_tsub hWη (hball v))
        rw [← ENNReal.ofReal_sub _ (by positivity)]
        congr 1
        ring
      rw [Measure.prod_apply hPm]
      calc ENNReal.ofReal (3*η/8) = ENNReal.ofReal (1/2) * ENNReal.ofReal (3*η/4) := by
            rw [← ENNReal.ofReal_mul (by norm_num)]
            congr 1
            ring
        _ ≤ ENNReal.ofReal (1/2) * volume (W \ Metric.ball v r) := mul_le_mul_of_nonneg_left h₁ (by positivity)
        _ = ∫⁻ _ in W \ Metric.ball v r, ENNReal.ofReal (1/2) := by rw [setLIntegral_const]
        _ ≤ ∫⁻ w in W \ Metric.ball v r, sphereLaw (Prod.mk w ⁻¹' P) := by
            refine setLIntegral_mono' (hWm.diff measurableSet_ball) fun w hw => ?_
            have hd : r ≤ ‖v-w‖ := by
              have h₂ : ¬ dist w v < r := hw.2
              rwa [not_lt,dist_comm,dist_eq_norm] at h₂
            have hk : v - w ≠ 0 := norm_pos_iff.mp (hr.trans_le hd)
            rw [← mid_half hk]
            exact measure_mono fun σ hσ => ⟨hw.1,hd,hσ⟩
        _ ≤ _ := setLIntegral_le_lintegral _ _
    have hBl : ((volume : Measure Vel).prod sphereLaw) B ≤ ENNReal.ofReal (η/16) := by
      refine (bad_small v hSm).trans ((mul_le_mul_of_nonneg_left hSv (by positivity)).trans (le_of_eq ?_))
      rw [show (32:ℝ≥0∞) = ENNReal.ofReal 32 by norm_num,← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      simp only [K₁]
      field_simp
      norm_num
    have h₁ := hPl.trans ((measure_mono hsub).trans (measure_union_le _ _))
    have h₂ : ENNReal.ofReal (3*η/8) ≤ ((volume : Measure Vel).prod sphereLaw) (Prod.mk v ⁻¹' G) + ENNReal.ofReal (η/16) :=
      h₁.trans (add_le_add le_rfl hBl)
    have h₃ := tsub_le_iff_right.mpr h₂
    refine le_trans ?_ h₃
    rw [← ENNReal.ofReal_sub _ (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  -- the production of these collisions
  let Dm (z : Collision) := diss (rateAt (power γ b) z) (incoming f z) (outgoing f z)
  have hDm : Measurable Dm := measurable_diss (rate_meas h.meas) (incoming_meas hfm) (outgoing_meas hfm)
  have hpoint : ∀ x ∈ G, ENNReal.ofReal (ρ * (m₀/4 * (f x.1 * Real.log (f x.1)))) ≤ Dm (meet x) := by
    rintro ⟨v,w,σ⟩ ⟨g₁,⟨g₂,g₃,g₄⟩,g₅,g₆⟩
    have hF1 : 1 ≤ f v := (le_max_left _ _).trans g₁.le
    have hk0 : v - w ≠ 0 := norm_pos_iff.mp (hr.trans_le g₃)
    have hang := (mid_angle hk0 σ).mp g₄
    have hpi := Real.pi_pos
    have hrate : ρ ≤ rateAt (power γ b) (meet (v,(w,σ))) := by
      change cb * r^γ ≤ ‖v-w‖^γ * max 0 (b (angle (v-w) σ))
      rw [mul_comm]
      exact mul_le_mul (Real.rpow_le_rpow hr.le g₃ h.lo) (((hbb _ ⟨by linarith [hang.1],by linarith [hang.2]⟩).1).trans (le_max_right _ _))
        hcb.le (Real.rpow_nonneg (norm_nonneg _) _)
    have e₁ : incoming f (meet (v,(w,σ))) = f v * f w := by
      change f ((1/2:ℝ) • (v+w) + (1/2:ℝ) • (v-w)) * f ((1/2:ℝ) • (v+w) - (1/2:ℝ) • (v-w)) = _
      rw [show (1/2:ℝ) • (v+w) + (1/2:ℝ) • (v-w) = v by module,show (1/2:ℝ) • (v+w) - (1/2:ℝ) • (v-w) = w by module]
    have e₂ : outgoing f (meet (v,(w,σ))) = f (struck v σ w) * f (struck v (N σ) w) := by
      change f ((1/2:ℝ) • (v+w) + (1/2:ℝ) • (‖v-w‖ • σ.val)) * f ((1/2:ℝ) • (v+w) - (1/2:ℝ) • (‖v-w‖ • σ.val)) =
        f ((1/2:ℝ) • (v+w) + (1/2:ℝ) • (‖v-w‖ • σ.val)) * f ((1/2:ℝ) • (v+w) + (1/2:ℝ) • (‖v-w‖ • (-σ.val)))
      rw [smul_neg,smul_neg,← sub_eq_add_neg]
    have hrpos : 0 < rateAt (power γ b) (meet (v,(w,σ))) := hρ.trans_le hrate
    have hlog : 0 ≤ m₀/4 * (f v * Real.log (f v)) := by
      have := Real.log_nonneg hF1
      positivity
    refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hrate hlog)).trans ?_
    change _ ≤ diss _ (incoming f (meet (v,(w,σ)))) (outgoing f (meet (v,(w,σ))))
    rw [e₁,e₂]
    refine heavy_point hrpos hm₀ hK₁ hF1 ?_ (mul_nonneg (hf.2.1 _) (hf.2.1 _)) ?_ ?_ ?_
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_left g₂.2.1 (hf.2.1 v)
    · rw [sq]
      exact mul_le_mul g₅ g₆ (hf.2.1 _) hK₁.le
    · have := ((le_max_left _ _).trans (le_max_right _ _)).trans g₁.le
      rwa [div_le_iff₀ hm₀,mul_comm (f v)] at this
    · exact ((le_max_right _ _).trans (le_max_right _ _)).trans g₁.le
  have hEm : Measurable fun v => ENNReal.ofReal (ρ * (m₀/4 * (f v * Real.log (f v)))) :=
    (measurable_const.mul (measurable_const.mul (hfm.mul hfm.log))).ennreal_ofReal
  have hmain : ENNReal.ofReal (η/4) * (∫⁻ v in {v | K < f v}, ENNReal.ofReal (ρ * (m₀/4 * (f v * Real.log (f v))))) ≤
      ∫⁻ z, Dm z ∂collisionLaw := by
    have hKm : MeasurableSet {v | K < f v} := measurableSet_lt measurable_const hfm
    calc _ = ∫⁻ v in {v | K < f v}, ENNReal.ofReal (η/4) * ENNReal.ofReal (ρ * (m₀/4 * (f v * Real.log (f v)))) :=
          (lintegral_const_mul _ hEm).symm
      _ ≤ ∫⁻ v in {v | K < f v}, ∫⁻ y, G.indicator (fun x => ENNReal.ofReal (ρ * (m₀/4 * (f x.1 * Real.log (f x.1))))) (v,y)
            ∂(volume : Measure Vel).prod sphereLaw := by
          refine setLIntegral_mono' hKm fun v hv => ?_
          have e : (fun y => G.indicator (fun x => ENNReal.ofReal (ρ * (m₀/4 * (f x.1 * Real.log (f x.1))))) (v,y)) =
              (Prod.mk v ⁻¹' G).indicator fun _ => ENNReal.ofReal (ρ * (m₀/4 * (f v * Real.log (f v)))) := rfl
          rw [e,lintegral_indicator (hGm.preimage measurable_prodMk_left),setLIntegral_const,mul_comm]
          exact mul_le_mul_of_nonneg_left (hslice v hv) (by positivity)
      _ ≤ ∫⁻ v, ∫⁻ y, G.indicator (fun x => ENNReal.ofReal (ρ * (m₀/4 * (f x.1 * Real.log (f x.1))))) (v,y)
            ∂(volume : Measure Vel).prod sphereLaw := setLIntegral_le_lintegral _ _
      _ = ∫⁻ x, G.indicator (fun x => ENNReal.ofReal (ρ * (m₀/4 * (f x.1 * Real.log (f x.1))))) x
            ∂(volume : Measure Vel).prod ((volume : Measure Vel).prod sphereLaw) :=
          (lintegral_prod _ ((hEm.comp measurable_fst).indicator hGm).aemeasurable).symm
      _ ≤ ∫⁻ x, Dm (meet x) ∂(volume : Measure Vel).prod ((volume : Measure Vel).prod sphereLaw) := by
          refine lintegral_mono fun x => ?_
          by_cases hx : x ∈ G
          · rw [indicator_of_mem hx]
            exact hpoint x hx
          · rw [indicator_of_notMem hx]
            positivity
      _ = _ := meet_preserving.lintegral_comp hDm
  have hq : 0 < ρ * (m₀/4) * (η/4) := by positivity
  have hsplit (v : Vel) : ENNReal.ofReal (ρ * (m₀/4 * (f v * Real.log (f v)))) =
      ENNReal.ofReal (ρ * (m₀/4)) * ENNReal.ofReal (f v * Real.log (f v)) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  simp_rw [hsplit] at hmain
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← mul_assoc,← ENNReal.ofReal_mul (by positivity),mul_comm (η/4)] at hmain
  have h4 : (∫⁻ z, Dm z ∂collisionLaw) = 4 * productionB (power γ b) f := by
    unfold productionB
    rw [ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
  rw [h4] at hmain
  let I := ∫⁻ v in {v | K < f v}, ENNReal.ofReal (f v * Real.log (f v))
  calc I = ENNReal.ofReal (ρ * (m₀/4) * (η/4))⁻¹ * (ENNReal.ofReal (ρ * (m₀/4) * (η/4)) * I) := by
        rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity),inv_mul_cancel₀ hq.ne',ENNReal.ofReal_one,one_mul]
    _ ≤ ENNReal.ofReal (ρ * (m₀/4) * (η/4))⁻¹ * (4 * productionB (power γ b) f) := mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = _ := by
        rw [← mul_assoc,show (4:ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,← ENNReal.ofReal_mul (by positivity)]
        congr 2
        simp only [C]
        ring

end Kinetic.Kac.Hard
end
