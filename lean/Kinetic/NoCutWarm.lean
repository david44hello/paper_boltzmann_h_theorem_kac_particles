module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.NoCutWarmWave

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Kinetic.Weak
open scoped ENNReal Topology NNReal
namespace Kinetic.NoCut

/-! No energy escapes to infinity, Maxwell molecules. -/

variable {b : ℝ → ℝ} {f : Path} {f₀ : Density} {E K m s t : ℝ} {u : Density} {a ξ : Vel}

/-- The energy around `a` with a weight that is small for velocities much smaller than `1/r`. -/
def hush (a : Vel) (u : Density) (r : ℝ) : ℝ := ∫ v, ‖v-a‖^2 * min 1 (r^2 * ‖v-a‖^2) * u v

theorem hush_weight (r : ℝ) (v : Vel) : 0 ≤ ‖v-a‖^2 * min 1 (r^2 * ‖v-a‖^2) ∧
    ‖v-a‖^2 * min 1 (r^2 * ‖v-a‖^2) ≤ ‖v-a‖^2 :=
  ⟨mul_nonneg (sq_nonneg _) (le_min zero_le_one (by positivity)),mul_le_of_le_one_right (sq_nonneg _) (min_le_left _ _)⟩

theorem hush_int (h : Rest a K u) (r : ℝ) : Integrable fun v => ‖v-a‖^2 * min 1 (r^2 * ‖v-a‖^2) * u v := by
  refine h.int.mono' (Measurable.aestronglyMeasurable ((by fun_prop : Measurable fun v : Vel => ‖v-a‖^2 * min 1 (r^2 * ‖v-a‖^2)).mul h.adm.1))
    (ae_of_all _ fun v => ?_)
  obtain ⟨h₁,h₂⟩ := hush_weight (a := a) r v
  rw [Real.norm_of_nonneg (mul_nonneg h₁ (h.adm.2.1 v))]
  exact mul_le_mul_of_nonneg_right h₂ (h.adm.2.1 v)

theorem hush_nn (h : Rest a K u) (r : ℝ) : 0 ≤ hush a u r :=
  integral_nonneg fun v => mul_nonneg (hush_weight r v).1 (h.adm.2.1 v)

theorem hush_mono (h : Rest a K u) {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) : hush a u r ≤ hush a u s := by
  refine integral_mono (hush_int h r) (hush_int h s) fun v => ?_
  have h₁ : r^2 ≤ s^2 := pow_le_pow_left₀ hr hrs 2
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_min_left _ (mul_le_mul_of_nonneg_right h₁ (sq_nonneg _)))
    (sq_nonneg _)) (h.adm.2.1 v)

theorem hush_limit (h : Rest a K u) {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) : Tendsto (fun n => hush a u (r n)) atTop (𝓝 0) := by
  rw [← integral_zero Vel ℝ]
  refine tendsto_integral_of_dominated_convergence _ (fun n => (hush_int h (r n)).aestronglyMeasurable) h.int
    (fun n => ae_of_all _ fun v => ?_) (ae_of_all _ fun v => ?_)
  · obtain ⟨h₁,h₂⟩ := hush_weight (a := a) (r n) v
    rw [Real.norm_of_nonneg (mul_nonneg h₁ (h.adm.2.1 v))]
    exact mul_le_mul_of_nonneg_right h₂ (h.adm.2.1 v)
  · have h₁ : Tendsto (fun n => min 1 ((r n)^2 * ‖v-a‖^2)) atTop (𝓝 (min 1 (0^2 * ‖v-a‖^2))) :=
      tendsto_const_nhds.min ((hr.pow 2).mul_const _)
    have h₂ := (h₁.const_mul (‖v-a‖^2)).mul_const (u v)
    simpa using h₂

/-- The bound for the level at all times. -/
def roof (a : Vel) (u : Density) (K r : ℝ) : ℝ := r^2 * (hush a u r + 9*K^2*r)

theorem roof_nn (h : Rest a K u) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ roof a u K r :=
  mul_nonneg (sq_nonneg r) (add_nonneg (hush_nn h r) (by positivity))

theorem roof_split (h : Rest a K u) (x y r : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hr : 0 < r) (hr1 : r ≤ 1) (he : x^2+y^2 = r^2) :
    roof a u K x + roof a u K y + 9*K^2*(x^2*y^2) ≤ roof a u K r := by
  have hxr : x ≤ r := le_of_sq_le_sq (by nlinarith [sq_nonneg y]) hr.le
  have hyr : y ≤ r := le_of_sq_le_sq (by nlinarith [sq_nonneg x]) hr.le
  have h₁ := mul_le_mul_of_nonneg_left (hush_mono h hx hxr) (sq_nonneg x)
  have h₂ := mul_le_mul_of_nonneg_left (hush_mono h hy hyr) (sq_nonneg y)
  have h₃ := mul_le_mul_of_nonneg_left (split_gain hx hy hr hr1 he) (by positivity : 0 ≤ 9*K^2)
  have h₄ : x^2 * hush a u r + y^2 * hush a u r = r^2 * hush a u r := by rw [← add_mul,he]
  unfold roof
  nlinarith

theorem dip_weight (ξ w : Vel) : dip (inner ℝ ξ w) ≤ ‖ξ‖^2 * (‖w‖^2 * min 1 (‖ξ‖^2 * ‖w‖^2)) := by
  have h₁ := inner_sq ξ w
  have h₂ := sq_nonneg (inner ℝ ξ w)
  refine (dip_high _).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul h₁ (min_le_min_left _ h₁) (le_min zero_le_one h₂) (h₂.trans h₁)

theorem dip_cont : Continuous dip := by unfold dip; fun_prop

theorem dip_int (h : Rest a K u) (ξ : Vel) : Integrable fun v => dip (inner ℝ ξ (v-a)) * u v := by
  refine ((hush_int h ‖ξ‖).const_mul (‖ξ‖^2)).mono'
    (((dip_cont.comp (by fun_prop : Continuous fun v : Vel => inner ℝ ξ (v-a))).measurable.mul h.adm.1).aestronglyMeasurable)
    (ae_of_all _ fun v => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (dip_nn _) (h.adm.2.1 v))]
  calc _ ≤ ‖ξ‖^2 * (‖v-a‖^2 * min 1 (‖ξ‖^2 * ‖v-a‖^2)) * u v := mul_le_mul_of_nonneg_right (dip_weight ξ (v-a)) (h.adm.2.1 v)
    _ = _ := by ring

theorem level_start (hm : 0 < m) (h : Rest a K u) (ξ : Vel) : level m a u ξ ≤ roof a u K ‖ξ‖ := by
  obtain ⟨h₁,h₂⟩ := level_mean (m := m) h ξ
  rw [h₂]
  have h₃ : (∫ v, dipAt m (inner ℝ ξ (v-a)) * u v) ≤ ∫ v, ‖ξ‖^2 * (‖v-a‖^2 * min 1 (‖ξ‖^2 * ‖v-a‖^2) * u v) := by
    refine integral_mono h₁ ((hush_int h ‖ξ‖).const_mul (‖ξ‖^2)) fun v => ?_
    calc _ ≤ ‖ξ‖^2 * (‖v-a‖^2 * min 1 (‖ξ‖^2 * ‖v-a‖^2)) * u v :=
          mul_le_mul_of_nonneg_right ((dipAt_le hm _).trans (dip_weight ξ (v-a))) (h.adm.2.1 v)
      _ = _ := by ring
  rw [integral_const_mul] at h₃
  refine h₃.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  have : 0 ≤ 9*K^2*‖ξ‖ := by positivity
  change hush a u ‖ξ‖ ≤ _
  linarith

/-- The defect of the second order at all times. -/
theorem dip_below (h : Course b E f) (hb : Measurable b) (hb0 : ∀ θ ∈ Ioo 0 Real.pi, 0 ≤ b θ) (hb2 : angularMoment b 2 < ⊤)
    (hr : ∀ t ≥ 0, Rest a K (f t)) : ∀ t ≥ 0, ∀ ξ : Vel, ‖ξ‖ ≤ 1 → (∫ v, dip (inner ℝ ξ (v-a)) * f t v) ≤ roof a (f 0) K ‖ξ‖ := by
  intro t ht ξ hξ
  have h0 := hr 0 le_rfl
  have hR := hr t ht
  have hm (n : ℕ) : (1:ℝ) ≤ (n:ℝ)+1 := by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have hn (n : ℕ) : (∫ v, dipAt ((n:ℝ)+1) (inner ℝ ξ (v-a)) * f t v) ≤ roof a (f 0) K ‖ξ‖ := by
    rw [← (level_mean hR ξ).2]
    exact compare h hb hb0 hb2 hr (hm n) (fun r hr' => roof_nn h0 hr') (roof_split h0)
      (fun ζ _ => level_start (by linarith [hm n]) h0 ζ) t ht ξ hξ
  refine le_of_tendsto' (tendsto_integral_of_dominated_convergence (fun v => 2 * f t v + ‖ξ‖^2 * (‖v-a‖^2 * f t v))
    (fun n => (level_mean hR ξ).1.aestronglyMeasurable) ((hR.adm.2.2.1.const_mul 2).add (hR.int.const_mul _))
    (fun n => ae_of_all _ fun v => ?_) (ae_of_all _ fun v => (dipAt_limit _).mul_const _)) hn
  rw [norm_mul,Real.norm_of_nonneg (hR.adm.2.1 v),Real.norm_eq_abs]
  have h₁ := dipAt_low ((n:ℝ)+1) (inner ℝ ξ (v-a))
  have h₂ := (dipAt_le (by linarith [hm n] : 0 < (n:ℝ)+1) (inner ℝ ξ (v-a))).trans (dip_weight ξ (v-a))
  have h₃ := mul_le_mul_of_nonneg_left (hush_weight (a := a) ‖ξ‖ v).2 (sq_nonneg ‖ξ‖)
  have h₄ : 0 ≤ ‖ξ‖^2 * ‖v-a‖^2 := by positivity
  calc _ ≤ (2 + ‖ξ‖^2 * ‖v-a‖^2) * f t v := mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith,by linarith⟩) (hR.adm.2.1 v)
    _ = _ := by ring

/-- The sum over three orthogonal frequencies sees all large velocities. -/
theorem three_dips {r : ℝ} (w : Vel) (h : 5 ≤ r * ‖w‖) :
    r^2 * ‖w‖^2 ≤ 4 * ∑ i : Fin 3, dip (inner ℝ (r • EuclideanSpace.basisFun (Fin 3) ℝ i) w) := by
  have h₁ : ∑ i : Fin 3, (inner ℝ (EuclideanSpace.basisFun (Fin 3) ℝ i) w)^2 = ‖w‖^2 := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_sq_inner_right w
  have h₂ : ∑ i : Fin 3, ((inner ℝ (r • EuclideanSpace.basisFun (Fin 3) ℝ i) w)^2/2 - 2) ≤
      ∑ i : Fin 3, dip (inner ℝ (r • EuclideanSpace.basisFun (Fin 3) ℝ i) w) := Finset.sum_le_sum fun i _ => dip_low _
  have h₃ : ∑ i : Fin 3, ((inner ℝ (r • EuclideanSpace.basisFun (Fin 3) ℝ i) w)^2/2 - 2) = r^2 * ‖w‖^2/2 - 6 := by
    simp only [real_inner_smul_left,mul_pow]
    rw [Finset.sum_sub_distrib,← Finset.sum_div,← Finset.mul_sum,h₁]
    norm_num
  have h₄ : 25 ≤ r^2 * ‖w‖^2 := by
    have := pow_le_pow_left₀ (by norm_num) h 2
    rw [mul_pow] at this
    linarith
  rw [h₃] at h₂
  linarith

theorem far_bound (hR : Rest a K u) {r B : ℝ} (hr : 0 < r)
    (h : ∀ ξ : Vel, ‖ξ‖ = r → (∫ v, dip (inner ℝ ξ (v-a)) * u v) ≤ r^2 * B) :
    (∫⁻ v in {v : Vel | 5 ≤ r * ‖v-a‖}, ENNReal.ofReal (‖v-a‖^2 * u v)) ≤ ENNReal.ofReal (12*B) := by
  let e (i : Fin 3) : Vel := r • EuclideanSpace.basisFun (Fin 3) ℝ i
  have he (i) : ‖e i‖ = r := by
    have : ‖EuclideanSpace.basisFun (Fin 3) ℝ i‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 i
    simp only [e]
    rw [norm_smul,this,mul_one,Real.norm_of_nonneg hr.le]
  have hi (i) := dip_int hR (e i)
  let F (v : Vel) := 4/r^2 * ∑ i, dip (inner ℝ (e i) (v-a)) * u v
  have hF0 (v) : 0 ≤ F v := mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => mul_nonneg (dip_nn _) (hR.adm.2.1 v))
  have hFi : Integrable F := (integrable_finsetSum _ fun i _ => hi i).const_mul _
  have hs : MeasurableSet {v : Vel | 5 ≤ r * ‖v-a‖} := measurableSet_le measurable_const (by fun_prop)
  calc _ ≤ ∫⁻ v in {v : Vel | 5 ≤ r * ‖v-a‖}, ENNReal.ofReal (F v) := by
        refine setLIntegral_mono' hs fun v hv => ENNReal.ofReal_le_ofReal ?_
        have h₁ := three_dips (v-a) hv
        have h₂ : ‖v-a‖^2 ≤ 4/r^2 * ∑ i, dip (inner ℝ (e i) (v-a)) := by
          rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
          linarith
        refine (mul_le_mul_of_nonneg_right h₂ (hR.adm.2.1 v)).trans (le_of_eq ?_)
        simp only [F]
        rw [mul_assoc,Finset.sum_mul]
    _ ≤ ∫⁻ v, ENNReal.ofReal (F v) := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (∫ v, F v) := (ofReal_integral_eq_lintegral_ofReal hFi (ae_of_all _ hF0)).symm
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        simp only [F]
        rw [integral_const_mul,integral_finsetSum _ fun i _ => hi i]
        have h₁ : ∑ i : Fin 3, (∫ v, dip (inner ℝ (e i) (v-a)) * u v) ≤ ∑ _ : Fin 3, r^2 * B := Finset.sum_le_sum fun i _ => h _ (he i)
        rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h₁
        rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
        push_cast at h₁
        linarith

theorem rest_of (ha : Admissible u) (h1 : mass u = 1) (hp : momentum u = a) (hE : energy u ≤ E) : Rest a (2*E + 2*‖a‖^2) u := by
  have hp' (v : Vel) : ‖v-a‖^2 ≤ 2*‖v‖^2 + 2*‖a‖^2 := by
    have h₁ := norm_sub_le v a
    have h₂ := pow_le_pow_left₀ (norm_nonneg _) h₁ 2
    nlinarith [sq_nonneg (‖v‖-‖a‖)]
  have hi : Integrable fun v => 2*(‖v‖^2 * u v) + 2*‖a‖^2 * u v := (ha.2.2.2.const_mul 2).add (ha.2.2.1.const_mul _)
  have hle (v : Vel) : ‖v-a‖^2 * u v ≤ 2*(‖v‖^2 * u v) + 2*‖a‖^2 * u v := by
    have := mul_le_mul_of_nonneg_right (hp' v) (ha.2.1 v)
    linarith
  have hi' : Integrable fun v => ‖v-a‖^2 * u v :=
    hi.mono' ((by fun_prop : Measurable fun v : Vel => ‖v-a‖^2).mul ha.1).aestronglyMeasurable (ae_of_all _ fun v => by
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (ha.2.1 v))]
      exact hle v)
  refine ⟨ha,h1,hp,hi',(integral_mono hi' hi hle).trans ?_⟩
  rw [integral_add (ha.2.2.2.const_mul 2) (ha.2.2.1.const_mul _),integral_const_mul,integral_const_mul]
  have h₁ : (∫ v, u v) = 1 := h1
  have h₂ : (∫ v, ‖v‖^2 * u v) ≤ E := hE
  rw [h₁]
  linarith

/-- The energy at large velocities is small, uniformly in the time. -/
theorem course_tails (h : Course b E f) (hb : Measurable b) (hb0 : ∀ θ ∈ Ioo 0 Real.pi, 0 ≤ b θ) (hb2 : angularMoment b 2 < ⊤)
    (hp : ∀ t ≥ 0, momentum (f t) = a) : ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧
      ∀ t ≥ 0, ∀ n : ℕ, (∫⁻ v in {v : Vel | (n:ℝ) ≤ ‖v‖}, ENNReal.ofReal (‖v‖^2 * f t v)) ≤ ENNReal.ofReal (η n) := by
  classical
  let K := 2*E + 2*‖a‖^2
  have hr (t : ℝ) (ht : t ≥ 0) : Rest a K (f t) := rest_of (h.adm t ht) (h.one t ht) (hp t ht) (h.hot t ht).le
  let g (n : ℕ) : ℝ := 48*(hush a (f 0) (10/(n:ℝ)) + 9*K^2*(10/(n:ℝ)))
  let good (n : ℕ) : Prop := 10 ≤ (n:ℝ) ∧ 2*‖a‖ ≤ n
  have hgood : ∀ᶠ n : ℕ in atTop, good n :=
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop 10).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop _)
  refine ⟨fun n => if good n then g n else E,?_,fun t ht n => ?_⟩
  · have h₁ : Tendsto (fun n : ℕ => 10/(n:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h₂ : Tendsto g atTop (𝓝 (48*(0 + 9*K^2*0))) := ((hush_limit (hr 0 le_rfl) h₁).add (h₁.const_mul _)).const_mul _
    rw [mul_zero,add_zero,mul_zero] at h₂
    refine h₂.congr' ?_
    filter_upwards [hgood] with n hn
    rw [if_pos hn]
  have ha := h.adm t ht
  by_cases hn : good n
  swap
  · simp only [if_neg hn]
    refine (setLIntegral_le_lintegral _ _).trans (le_of_eq ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal ha.2.2.2 (ae_of_all _ fun v => mul_nonneg (sq_nonneg _) (ha.2.1 v))]
    congr 1
    exact h.hot t ht
  simp only [if_pos hn]
  obtain ⟨hn₁,hn₂⟩ := hn
  have hn0 : (0:ℝ) < n := by linarith
  have hr0 : 0 < 10/(n:ℝ) := by positivity
  have hr1 : 10/(n:ℝ) ≤ 1 := (div_le_one hn0).mpr hn₁
  have hfar := far_bound (hr t ht) hr0 (B := hush a (f 0) (10/(n:ℝ)) + 9*K^2*(10/(n:ℝ))) fun ξ hξ => by
    have := dip_below h hb hb0 hb2 hr t ht ξ (hξ.le.trans hr1)
    rw [hξ] at this
    exact this
  have hsub : {v : Vel | (n:ℝ) ≤ ‖v‖} ⊆ {v : Vel | 5 ≤ 10/(n:ℝ) * ‖v-a‖} := by
    intro v hv
    have h₁ : (n:ℝ) ≤ ‖v‖ := hv
    have h₂ : ‖v‖ ≤ ‖v-a‖ + ‖a‖ := by simpa using norm_add_le (v-a) a
    change 5 ≤ 10/(n:ℝ) * ‖v-a‖
    rw [div_mul_eq_mul_div,le_div_iff₀ hn0]
    linarith
  have hs : MeasurableSet {v : Vel | (n:ℝ) ≤ ‖v‖} := measurableSet_le measurable_const measurable_norm
  calc _ ≤ ∫⁻ v in {v : Vel | (n:ℝ) ≤ ‖v‖}, ENNReal.ofReal 4 * ENNReal.ofReal (‖v-a‖^2 * f t v) := by
        refine setLIntegral_mono' hs fun v hv => ?_
        rw [← ENNReal.ofReal_mul (by norm_num)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h₁ : (n:ℝ) ≤ ‖v‖ := hv
        have h₂ : ‖v‖ ≤ ‖v-a‖ + ‖a‖ := by simpa using norm_add_le (v-a) a
        have h₃ : ‖v‖^2 ≤ (2*‖v-a‖)^2 := pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
        have := mul_le_mul_of_nonneg_right h₃ (ha.2.1 v)
        linarith [show (2*‖v-a‖)^2 * f t v = 4*(‖v-a‖^2 * f t v) by ring]
    _ = ENNReal.ofReal 4 * ∫⁻ v in {v : Vel | (n:ℝ) ≤ ‖v‖}, ENNReal.ofReal (‖v-a‖^2 * f t v) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal 4 * ENNReal.ofReal (12*(hush a (f 0) (10/(n:ℝ)) + 9*K^2*(10/(n:ℝ)))) :=
        mul_le_mul_of_nonneg_left ((lintegral_mono_set hsub).trans hfar) (by positivity)
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        simp only [g]
        ring

/-- No energy escapes to infinity, for all weak solutions with a constant energy. -/
theorem weak_tails (h : Steep 0 b) (hf : conservativeWeak (power 0 b) f₀ f) :
    ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧
      ∀ t ≥ 0, ∀ n : ℕ, (∫⁻ v in {v : Vel | (n:ℝ) ≤ ‖v‖}, ENNReal.ofReal (‖v‖^2 * f t v)) ≤ ENNReal.ofReal (η n) := by
  have hc : Course b (energy f₀) f := ⟨hf.2.1,fun t ht => (hf.2.2.1 t ht).1,fun t ht => (hf.2.2.1 t ht).2.1,
    fun t ht => (hf.2.2.1 t ht).2.2.2,hf.2.2.2.1,hf.2.2.2.2⟩
  exact course_tails hc h.ang.1 h.ang.2.1 (second_fin h.ang.2.1 h.weak) fun t ht => (hf.2.2.1 t ht).2.2.1

theorem energy_tails (h : Steep 0 b) {f₀ : Density} {f : Path} (_h0 : ProbState f₀) (hf : conservativeWeak (power 0 b) f₀ f)
    (_hD : (∫⁻ t in Ioi (0:ℝ), productionB (power 0 b) (f t)) < ⊤) : ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧
      ∀ t ≥ 0, ∀ n : ℕ, (∫⁻ v in {v : Vel | (n:ℝ) ≤ ‖v‖}, ENNReal.ofReal (‖v‖^2 * f t v)) ≤ ENNReal.ofReal (η n) :=
  weak_tails h hf

end Kinetic.NoCut
end
