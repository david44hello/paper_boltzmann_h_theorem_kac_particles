module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KeptUniqueSign

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac.Hard.Uniq
open Weak Graze Unique Gain

/-! Test functions that grow like the energy, and the distance of two states in one collision. -/

variable {γ A : ℝ} {b : ℝ → ℝ} {f g w φ : Density}

/-- A weight whose sum does not change in a collision. -/
structure Fair (w : Density) : Prop where
  meas : Measurable w
  nn : ∀ v, 0 ≤ w v
  keep : ∀ z : Collision, w (z.1.1 + (1/2:ℝ) • (‖z.1.2‖ • z.2.val)) + w (z.1.1 - (1/2:ℝ) • (‖z.1.2‖ • z.2.val)) =
    w (fst z.1) + w (snd z.1)

theorem fair_one : Fair fun _ => 1 := ⟨measurable_const,fun _ => zero_le_one,fun _ => rfl⟩
theorem fair_energy : Fair fun v => 1 + ‖v‖^2 := ⟨by fun_prop,fun v => by positivity,fun z => by linarith [energies z]⟩

/-- The weight of the relative speed. -/
def haste (γ : ℝ) (v : Vel) : ℝ := 1 + ‖v‖^γ

theorem haste_nn (γ : ℝ) (v : Vel) : 0 ≤ haste γ v := add_nonneg zero_le_one (Real.rpow_nonneg (norm_nonneg _) _)
theorem haste_meas (γ : ℝ) : Measurable (haste γ) := (measurable_norm.pow_const γ).const_add 1

theorem haste_pair (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (v w : Vel) : ‖v-w‖^γ ≤ haste γ v * haste γ w := by
  have h := (Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le v w) h0).trans (Real.rpow_add_le_add_rpow (norm_nonneg _) (norm_nonneg _) h0 h1)
  have h₁ := Real.rpow_nonneg (norm_nonneg v) γ
  have h₂ := Real.rpow_nonneg (norm_nonneg w) γ
  unfold haste
  nlinarith

theorem haste_le (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (v : Vel) : haste γ v ≤ 2 + ‖v‖^2 := by
  have := speed_le h0 h1 (norm_nonneg v)
  unfold haste
  linarith

theorem haste_int (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (hg : Admissible g) : Integrable fun v => haste γ v * g v := by
  have e (v : Vel) : haste γ v * g v = g v + ‖v‖^γ * g v := by unfold haste; ring
  simp only [e]
  exact hg.2.2.1.add (speed_int h0 h1 hg)

/-- Products of two functions with the weights. -/
theorem pair_int (hh : Kinetic.Hard γ b) {p q : Density} (hpm : Measurable p) (hqm : Measurable q) (hp0 : ∀ v, 0 ≤ p v) (hq0 : ∀ v, 0 ≤ q v)
    (hp : Integrable fun v => haste γ v * p v) (hq : Integrable fun v => haste γ v * q v) :
    Integrable (fun x : Vel × Vel => ‖x.1-x.2‖^γ * (p x.1 * q x.2)) ∧
      (∫ x : Vel × Vel, ‖x.1-x.2‖^γ * (p x.1 * q x.2)) ≤ (∫ v, haste γ v * p v) * ∫ v, haste γ v * q v := by
  have hi : Integrable fun x : Vel × Vel => (haste γ x.1 * p x.1) * (haste γ x.2 * q x.2) := hp.mul_prod hq
  have hle (x : Vel × Vel) : ‖x.1-x.2‖^γ * (p x.1 * q x.2) ≤ (haste γ x.1 * p x.1) * (haste γ x.2 * q x.2) := by
    refine (mul_le_mul_of_nonneg_right (haste_pair hh.1 hh.2.1 x.1 x.2) (mul_nonneg (hp0 _) (hq0 _))).trans (le_of_eq ?_)
    ring
  have hi' : Integrable fun x : Vel × Vel => ‖x.1-x.2‖^γ * (p x.1 * q x.2) := by
    refine hi.mono' ((by fun_prop : Measurable fun x : Vel × Vel => ‖x.1-x.2‖^γ).mul
      ((hpm.comp measurable_fst).mul (hqm.comp measurable_snd))).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (mul_nonneg (hp0 _) (hq0 _)))]
    exact hle x
  refine ⟨hi',(integral_mono hi' hi hle).trans (le_of_eq ?_)⟩
  exact integral_prod_mul (μ := (volume : Measure Vel)) (ν := (volume : Measure Vel)) (fun v => haste γ v * p v) (fun v => haste γ v * q v)

/-- The total rate of the kernel. -/
def whole (b : ℝ → ℝ) : ℝ := rateMass fun θ => max 0 (b θ)

theorem whole_nn (b : ℝ → ℝ) : 0 ≤ whole b := ENNReal.toReal_nonneg

/-- The collisions with a weight. -/
theorem forth_wide (hh : Kinetic.Hard γ b) (hg : Admissible g) (hw : Fair w) (hi : Integrable fun v => haste γ v * (w v * g v)) :
    Integrable (fun z => forth γ b g z * (w (fst z.1) + w (snd z.1))) collisionLaw ∧
      (∫ z, forth γ b g z * (w (fst z.1) + w (snd z.1)) ∂collisionLaw) ≤
        whole b * (2 * ((∫ v, haste γ v * (w v * g v)) * ∫ v, haste γ v * g v)) := by
  have hs := haste_int hh.1 hh.2.1 hg
  have hwg (v) : 0 ≤ w v * g v := mul_nonneg (hw.nn v) (hg.2.1 v)
  obtain ⟨i₁,l₁⟩ := pair_int (p := fun v => w v * g v) hh (hw.meas.mul hg.1) hg.1 hwg hg.2.1 hi hs
  obtain ⟨i₂,l₂⟩ := pair_int (q := fun v => w v * g v) hh hg.1 (hw.meas.mul hg.1) hg.2.1 hwg hs hi
  let G (x : Vel × Vel) : ℝ := (w x.1 * g x.1) * g x.2 + g x.1 * (w x.2 * g x.2)
  have hGm : Measurable G := (((hw.meas.mul hg.1).comp measurable_fst).mul (hg.1.comp measurable_snd)).add
    ((hg.1.comp measurable_fst).mul ((hw.meas.mul hg.1).comp measurable_snd))
  have e (x : Vel × Vel) : ‖x.1-x.2‖^γ * G x = ‖x.1-x.2‖^γ * ((w x.1 * g x.1) * g x.2) + ‖x.1-x.2‖^γ * (g x.1 * (w x.2 * g x.2)) := by
    simp only [G]
    ring
  have hGi : Integrable fun x : Vel × Vel => ‖x.1-x.2‖^γ * G x := by
    simp only [e]
    exact i₁.add i₂
  obtain ⟨k₁,k₂⟩ := collide hh hGm hGi
  have e₂ (z : Collision) : rateAt (power γ b) z * G (fst z.1,snd z.1) = forth γ b g z * (w (fst z.1) + w (snd z.1)) := by
    have : forth γ b g z = rateAt (power γ b) z * (g (fst z.1) * g (snd z.1)) := rfl
    rw [this]
    simp only [G]
    ring
  refine ⟨k₁.congr (ae_of_all _ e₂),?_⟩
  rw [← integral_congr_ae (ae_of_all _ e₂),k₂]
  refine mul_le_mul_of_nonneg_left ?_ (whole_nn b)
  simp only [e]
  rw [integral_add i₁ i₂]
  linarith

/-- The jump of a test function below a fair weight. -/
theorem jump_fair (hw : Fair w) (hφ : ∀ v, |φ v| ≤ w v) (z : Collision) : |jump φ z| ≤ 2*(w (fst z.1) + w (snd z.1)) := by
  have h₁ := abs_le.mp (hφ (z.1.1 + (1/2:ℝ) • (‖z.1.2‖ • z.2.val)))
  have h₂ := abs_le.mp (hφ (z.1.1 - (1/2:ℝ) • (‖z.1.2‖ • z.2.val)))
  have h₃ := abs_le.mp (hφ (fst z.1))
  have h₄ := abs_le.mp (hφ (snd z.1))
  have h₅ := hw.keep z
  have e : jump φ z = φ (z.1.1 + (1/2:ℝ) • (‖z.1.2‖ • z.2.val)) + φ (z.1.1 - (1/2:ℝ) • (‖z.1.2‖ • z.2.val)) - (φ (fst z.1) + φ (snd z.1)) := rfl
  rw [e]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem slice_meas {F : ℝ × Vel → ℝ} (h : Measurable F) : Measurable fun v => F (0,v) := h.comp (measurable_const.prodMk measurable_id)

theorem op_meas (hh : Kinetic.Hard γ b) (hg : Admissible g) : Measurable (hardQ (power γ b) g) := by
  let G : Path := fun _ => g
  have h₁ : Measurable (Function.uncurry G) := hg.1.comp measurable_snd
  have h₂ : Measurable fun x : ℝ × Vel => hardQ (power γ b) (G x.1) x.2 := hard_meas hh.2.2.1.1 h₁
  have h₃ : Measurable fun v : Vel => hardQ (power γ b) (G 0) v := slice_meas h₂
  exact h₃

theorem forth_jump (hg : Admissible g) (hw : Fair w) (hφ : ∀ v, |φ v| ≤ w v) (z : Collision) :
    ‖forth γ b g z * jump φ z‖ ≤ 2*(forth γ b g z * (w (fst z.1) + w (snd z.1))) := by
  have hfn := forth_nn (γ := γ) (b := b) hg z
  rw [norm_mul,Real.norm_of_nonneg hfn,Real.norm_eq_abs]
  calc _ ≤ forth γ b g z * (2*(w (fst z.1) + w (snd z.1))) := mul_le_mul_of_nonneg_left (jump_fair hw hφ z) hfn
    _ = _ := by ring

/-- The collision operator with a weight. -/
theorem wide_first (hh : Kinetic.Hard γ b) (hg : Admissible g) (hw : Fair w)
    (hJ : Integrable (fun z => forth γ b g z * (w (fst z.1) + w (snd z.1))) collisionLaw) {Q : Density} (hQ : hardQ (power γ b) g = Q) :
    (∫⁻ v, ENNReal.ofReal (w v * |Q v|)) ≤ ENNReal.ofReal (∫ z, forth γ b g z * (w (fst z.1) + w (snd z.1)) ∂collisionLaw) := by
  obtain ⟨A,hA⟩ := Free.ample_of_hard hh
  have hQm : Measurable Q := hQ ▸ op_meas hh hg
  have hn (n : ℕ) : (0:ℝ) ≤ n := Nat.cast_nonneg n
  let m (n : ℕ) (v : Vel) := min (w v) n
  have hmm (n) : Measurable (m n) := hw.meas.min measurable_const
  have hm0 (n v) : 0 ≤ m n v := le_min (hw.nn v) (hn n)
  have hone (n : ℕ) : (∫⁻ v, ENNReal.ofReal (m n v * |Q v|)) ≤ ENNReal.ofReal (∫ z, forth γ b g z * (w (fst z.1) + w (snd z.1)) ∂collisionLaw) := by
    let ψ (v : Vel) := m n v * sgn (Q v)
    have hψm : Measurable ψ := (hmm n).mul (sgn_meas.comp hQm)
    have hψ (v) : |ψ v| ≤ m n v := by
      simp only [ψ]
      rw [abs_mul,abs_of_nonneg (hm0 n v)]
      exact mul_le_of_le_one_right (hm0 n v) (sgn_le _)
    obtain ⟨i₁,e₁⟩ := Free.hard_test hA hg hψm (c := n) fun v => (hψ v).trans (min_le_right _ _)
    rw [hQ] at i₁ e₁
    have e₂ (v) : ψ v * Q v = m n v * |Q v| := by simp only [ψ]; rw [mul_assoc,sgn_mul]
    have i₂ : Integrable fun v => m n v * |Q v| := i₁.congr (ae_of_all _ e₂)
    rw [← ofReal_integral_eq_lintegral_ofReal i₂ (ae_of_all _ fun v => mul_nonneg (hm0 n v) (abs_nonneg _)),← integral_congr_ae (ae_of_all _ e₂),e₁]
    refine ENNReal.ofReal_le_ofReal ?_
    have h₁ := norm_integral_le_of_norm_le (hJ.const_mul 2) (ae_of_all _ (forth_jump (γ := γ) (b := b) hg hw fun v => (hψ v).trans (min_le_left _ _)))
    rw [integral_const_mul] at h₁
    have h₂ := (le_abs_self _).trans h₁
    linarith
  have hlim (v) : liminf (fun n : ℕ => ENNReal.ofReal (m n v * |Q v|)) atTop = ENNReal.ofReal (w v * |Q v|) := by
    refine Tendsto.liminf_eq (tendsto_const_nhds.congr' ?_)
    obtain ⟨N,hN⟩ := exists_nat_ge (w v)
    filter_upwards [eventually_ge_atTop N] with n hn'
    have : w v ≤ n := hN.trans (by exact_mod_cast hn')
    simp only [m]
    rw [min_eq_left this]
  rw [← lintegral_congr hlim]
  refine (lintegral_liminf_le fun n => ((hmm n).mul hQm.abs).ennreal_ofReal).trans ?_
  exact liminf_le_of_frequently_le' (Eventually.of_forall hone).frequently

/-- The weak form for test functions below the weight. -/
theorem wide_second (hh : Kinetic.Hard γ b) (hg : Admissible g) (hw : Fair w)
    (hJ : Integrable (fun z => forth γ b g z * (w (fst z.1) + w (snd z.1))) collisionLaw) {Q : Density} (hQ : hardQ (power γ b) g = Q)
    (hφm : Measurable φ) (hφ : ∀ v, |φ v| ≤ w v) : Integrable (fun v => φ v * Q v) ∧
      Integrable (fun z => forth γ b g z * jump φ z) collisionLaw ∧
      (∫ v, φ v * Q v) = (∫ z, forth γ b g z * jump φ z ∂collisionLaw) / 2 := by
  obtain ⟨A,hA⟩ := Free.ample_of_hard hh
  have hQm : Measurable Q := hQ ▸ op_meas hh hg
  have hwQ : Integrable fun v => w v * |Q v| := by
    refine ⟨(hw.meas.mul hQm.abs).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun v => mul_nonneg (hw.nn v) (abs_nonneg _))]
    exact (wide_first hh hg hw hJ hQ).trans_lt ENNReal.ofReal_lt_top
  have k₁ : Integrable fun v => φ v * Q v := hwQ.mono' (hφm.mul hQm).aestronglyMeasurable (ae_of_all _ fun v => by
    rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hφ v) (abs_nonneg _))
  have k₂ : Integrable (fun z => forth γ b g z * jump φ z) collisionLaw :=
    (hJ.const_mul 2).mono' ((forth_meas hh.2.2.1.1 hg.1).mul (jump_measurable hφm)).aestronglyMeasurable (ae_of_all _ (forth_jump hg hw hφ))
  refine ⟨k₁,k₂,?_⟩
  let ψ (n : ℕ) (v : Vel) : ℝ := if w v ≤ n then φ v else 0
  have hψm (n) : Measurable (ψ n) := Measurable.ite (measurableSet_le hw.meas measurable_const) hφm measurable_const
  have hψ (n v) : |ψ n v| ≤ |φ v| := by simp only [ψ]; split_ifs <;> simp
  have hψn (n v) : |ψ n v| ≤ n := by
    simp only [ψ]
    split_ifs with h
    · exact (hφ v).trans h
    · simp
  have hψl (v) : ∀ᶠ n in atTop, ψ n v = φ v := by
    obtain ⟨N,hN⟩ := exists_nat_ge (w v)
    filter_upwards [eventually_ge_atTop N] with n hn'
    exact if_pos (hN.trans (by exact_mod_cast hn'))
  have l₁ : Tendsto (fun n => ∫ v, ψ n v * Q v) atTop (𝓝 (∫ v, φ v * Q v)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n => ((hψm n).mul hQm).aestronglyMeasurable) hwQ
      (fun n => ae_of_all _ fun v => ?_) (ae_of_all _ fun v => ?_)
    · rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right ((hψ n v).trans (hφ v)) (abs_nonneg _)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hψl v] with n hn'
      rw [hn']
  have l₂ : Tendsto (fun n => ∫ z, forth γ b g z * jump (ψ n) z ∂collisionLaw) atTop (𝓝 (∫ z, forth γ b g z * jump φ z ∂collisionLaw)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n => ((forth_meas hh.2.2.1.1 hg.1).mul (jump_measurable (hψm n))).aestronglyMeasurable)
      (hJ.const_mul 2) (fun n => ae_of_all _ (forth_jump hg hw fun v => (hψ n v).trans (hφ v))) (ae_of_all _ fun z => ?_)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hψl (z.1.1 + (1/2:ℝ) • (‖z.1.2‖ • z.2.val)),hψl (z.1.1 - (1/2:ℝ) • (‖z.1.2‖ • z.2.val)),
      hψl (z.1.1 + (1/2:ℝ) • z.1.2),hψl (z.1.1 - (1/2:ℝ) • z.1.2)] with n a₁ a₂ a₃ a₄
    have : jump (ψ n) z = jump φ z := by
      simp only [jump,pairTest]
      rw [a₁,a₂,a₃,a₄]
    rw [this]
  have l₃ (n : ℕ) : (∫ v, ψ n v * Q v) = (∫ z, forth γ b g z * jump (ψ n) z ∂collisionLaw)/2 := by
    have := (Free.hard_test hA hg (hψm n) (hψn n)).2
    rwa [hQ] at this
  exact tendsto_nhds_unique l₁ ((l₂.div_const 2).congr fun n => (l₃ n).symm)

/-- One collision for the difference of two states, tested with its sign. -/
theorem one_collision {h₁ h₂ k₁ k₂ w₁ w₂ p₁ p₂ q₁ q₂ : ℝ} (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂) (hp₁ : p₁ * h₁ = w₁ * |h₁|) (hp₂ : p₂ * h₂ = w₂ * |h₂|)
    (hq₁ : |p₁| ≤ w₁) (hq₂ : |p₂| ≤ w₂) (hq : |q₁ + q₂| ≤ w₁ + w₂) :
    (h₁*k₂ + k₁*h₂)/2 * (q₁ + q₂ - (p₁ + p₂)) ≤ |h₁| * (k₂*w₂) + |h₂| * (k₁*w₁) := by
  have a₁ : h₁ * (q₁+q₂) ≤ |h₁| * (w₁+w₂) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hq (abs_nonneg _)
  have a₂ : h₂ * (q₁+q₂) ≤ |h₂| * (w₁+w₂) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hq (abs_nonneg _)
  have a₃ : -(h₁*p₂) ≤ |h₁| * w₂ := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hq₂ (abs_nonneg _)
  have a₄ : -(h₂*p₁) ≤ |h₂| * w₁ := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hq₁ (abs_nonneg _)
  have b₁ : h₁ * (q₁+q₂-(p₁+p₂)) ≤ 2*(|h₁| * w₂) := by linarith
  have b₂ : h₂ * (q₁+q₂-(p₁+p₂)) ≤ 2*(|h₂| * w₁) := by linarith
  have c₁ := mul_le_mul_of_nonneg_left b₁ hk₂
  have c₂ := mul_le_mul_of_nonneg_left b₂ hk₁
  linarith

/-- The drift of the weighted distance at one time. -/
theorem drift_le (hh : Kinetic.Hard γ b) (hf : Admissible f) (hg : Admissible g) (hw : Fair w)
    (hif : Integrable fun v => haste γ v * (w v * f v)) (hig : Integrable fun v => haste γ v * (w v * g v)) :
    (∫ v, w v * sgn (f v - g v) * (hardQ (power γ b) f v - hardQ (power γ b) g v)) ≤
      whole b * ((∫ v, haste γ v * |f v - g v|) * ∫ v, haste γ v * (w v * (f v + g v))) := by
  let φ (v : Vel) := w v * sgn (f v - g v)
  have hφm : Measurable φ := hw.meas.mul (sgn_meas.comp (hf.1.sub hg.1))
  have hφ (v) : |φ v| ≤ w v := by
    simp only [φ]
    rw [abs_mul,abs_of_nonneg (hw.nn v)]
    exact mul_le_of_le_one_right (hw.nn v) (sgn_le _)
  have hφh (v) : φ v * (f v - g v) = w v * |f v - g v| := by simp only [φ]; rw [mul_assoc,sgn_mul]
  obtain ⟨Qf,hQf⟩ : ∃ Q, hardQ (power γ b) f = Q := ⟨_,rfl⟩
  obtain ⟨Qg,hQg⟩ : ∃ Q, hardQ (power γ b) g = Q := ⟨_,rfl⟩
  rw [hQf,hQg]
  obtain ⟨i₁,i₂,i₃⟩ := wide_second hh hf hw (forth_wide hh hf hw hif).1 hQf hφm hφ
  obtain ⟨j₁,j₂,j₃⟩ := wide_second hh hg hw (forth_wide hh hg hw hig).1 hQg hφm hφ
  let p (v : Vel) := |f v - g v|
  let q (v : Vel) := w v * (f v + g v)
  have hpm : Measurable p := (hf.1.sub hg.1).abs
  have hqm : Measurable q := hw.meas.mul (hf.1.add hg.1)
  have hq0 (v) : 0 ≤ q v := mul_nonneg (hw.nn v) (add_nonneg (hf.2.1 v) (hg.2.1 v))
  have hpi : Integrable fun v => haste γ v * p v := by
    refine ((haste_int hh.1 hh.2.1 hf).add (haste_int hh.1 hh.2.1 hg)).mono' ((haste_meas γ).mul hpm).aestronglyMeasurable (ae_of_all _ fun v => ?_)
    have h₁ : |f v - g v| ≤ f v + g v := abs_le.mpr ⟨by linarith [hf.2.1 v,hg.2.1 v],by linarith [hf.2.1 v,hg.2.1 v]⟩
    rw [Real.norm_of_nonneg (mul_nonneg (haste_nn γ v) (abs_nonneg _))]
    simp only [Pi.add_apply]
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left h₁ (haste_nn γ v)
  have hqi : Integrable fun v => haste γ v * q v := (hif.add hig).congr (ae_of_all _ fun v => by simp only [q,Pi.add_apply]; ring)
  obtain ⟨k₁,l₁⟩ := pair_int hh hpm hqm (fun v => abs_nonneg _) hq0 hpi hqi
  obtain ⟨k₂,l₂⟩ := pair_int hh hqm hpm hq0 (fun v => abs_nonneg _) hqi hpi
  let G (x : Vel × Vel) : ℝ := p x.1 * q x.2 + q x.1 * p x.2
  have hGm : Measurable G := ((hpm.comp measurable_fst).mul (hqm.comp measurable_snd)).add ((hqm.comp measurable_fst).mul (hpm.comp measurable_snd))
  have e (x : Vel × Vel) : ‖x.1-x.2‖^γ * G x = ‖x.1-x.2‖^γ * (p x.1 * q x.2) + ‖x.1-x.2‖^γ * (q x.1 * p x.2) := by simp only [G]; ring
  have hGi : Integrable fun x : Vel × Vel => ‖x.1-x.2‖^γ * G x := by
    simp only [e]
    exact k₁.add k₂
  obtain ⟨m₁,m₂⟩ := collide hh hGm hGi
  have hpt (z : Collision) : forth γ b f z * jump φ z - forth γ b g z * jump φ z ≤ rateAt (power γ b) z * G (fst z.1,snd z.1) := by
    have hq' : |φ (z.1.1 + (1/2:ℝ) • (‖z.1.2‖ • z.2.val)) + φ (z.1.1 - (1/2:ℝ) • (‖z.1.2‖ • z.2.val))| ≤ w (fst z.1) + w (snd z.1) := by
      rw [← hw.keep z]
      exact (abs_add_le _ _).trans (add_le_add (hφ _) (hφ _))
    have h₁ := one_collision (add_nonneg (hf.2.1 (fst z.1)) (hg.2.1 (fst z.1))) (add_nonneg (hf.2.1 (snd z.1)) (hg.2.1 (snd z.1)))
      (hφh (fst z.1)) (hφh (snd z.1)) (hφ _) (hφ _) hq'
    have h₂ := mul_le_mul_of_nonneg_left h₁ (rate_nonneg γ b z)
    have e₁ : forth γ b f z * jump φ z - forth γ b g z * jump φ z = rateAt (power γ b) z *
        (((f (fst z.1) - g (fst z.1)) * (f (snd z.1) + g (snd z.1)) + (f (fst z.1) + g (fst z.1)) * (f (snd z.1) - g (snd z.1)))/2 *
          (φ (z.1.1 + (1/2:ℝ) • (‖z.1.2‖ • z.2.val)) + φ (z.1.1 - (1/2:ℝ) • (‖z.1.2‖ • z.2.val)) - (φ (fst z.1) + φ (snd z.1)))) := by
      change rateAt (power γ b) z * (f (fst z.1) * f (snd z.1)) * (φ _ + φ _ - (φ (fst z.1) + φ (snd z.1))) -
        rateAt (power γ b) z * (g (fst z.1) * g (snd z.1)) * (φ _ + φ _ - (φ (fst z.1) + φ (snd z.1))) = _
      ring
    rw [e₁]
    refine h₂.trans (le_of_eq ?_)
    simp only [G,p,q]
    ring
  have h₁ := integral_mono (i₂.sub j₂) m₁ hpt
  have h₂ : (∫ z, (forth γ b f z * jump φ z - forth γ b g z * jump φ z) ∂collisionLaw) =
      (∫ z, forth γ b f z * jump φ z ∂collisionLaw) - ∫ z, forth γ b g z * jump φ z ∂collisionLaw := integral_sub i₂ j₂
  have h₃ : (∫ v, w v * sgn (f v - g v) * (Qf v - Qg v)) = (∫ v, φ v * Qf v) - ∫ v, φ v * Qg v := by
    rw [← integral_sub i₁ j₁]
    exact integral_congr_ae (ae_of_all _ fun v => by simp only [φ]; ring)
  have h₄ : (∫ x : Vel × Vel, ‖x.1-x.2‖^γ * G x) ≤ 2*((∫ v, haste γ v * p v) * ∫ v, haste γ v * q v) := by
    simp only [e]
    rw [integral_add k₁ k₂]
    linarith
  have h₅ := mul_le_mul_of_nonneg_left h₄ (whole_nn b)
  change (∫ z, (forth γ b f z * jump φ z - forth γ b g z * jump φ z) ∂collisionLaw) ≤ _ at h₁
  rw [h₂,m₂] at h₁
  rw [h₃,i₃,j₃]
  change _ ≤ whole b * ((∫ v, haste γ v * p v) * ∫ v, haste γ v * q v)
  change _ ≤ whole b * (∫ x : Vel × Vel, ‖x.1-x.2‖^γ * G x) at h₁
  linarith

end Kinetic.Kac.Hard.Uniq
end
