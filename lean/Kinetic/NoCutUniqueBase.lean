module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.NoCutCore
public import Kinetic.KacCasesB
public import Kinetic.CollisionSymmetry
public import Kinetic.AxialCancellation

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Kinetic.Unique Kinetic.Weak Kinetic.Graze Kinetic.Outside
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic.NoCut

variable {b β : ℝ → ℝ} {f : Path} {s t E M C K : ℝ} {φ : Density}

/-! ### Angular functions with a cut-off -/

/-- The angular function with a cut-off. -/
def lev (b : ℝ → ℝ) (n : ℕ) (θ : ℝ) : ℝ := min (max 0 (b θ)) n

theorem lev_nn (b : ℝ → ℝ) (n : ℕ) (θ : ℝ) : 0 ≤ lev b n θ := le_min (le_max_left _ _) (Nat.cast_nonneg n)
theorem lev_full (b : ℝ → ℝ) (n : ℕ) (θ : ℝ) : lev b n θ ≤ max 0 (b θ) := min_le_left _ _
theorem lev_meas (hb : Measurable b) (n : ℕ) : Measurable (lev b n) := (measurable_const.max hb).min measurable_const

theorem lev_rate (hb : Measurable b) (n : ℕ) : Rate (lev b n) := by
  refine ⟨lev_meas hb n,lev_nn b n,?_⟩
  refine (setLIntegral_mono' measurableSet_Ioo (g := fun _ => ENNReal.ofReal n) fun θ hθ => ENNReal.ofReal_le_ofReal ?_).trans_lt ?_
  · have h₁ := lev_nn b n θ
    have h₂ : lev b n θ ≤ n := min_le_right _ _
    have h₃ := Real.sin_le_one θ
    have h₄ := (Real.sin_pos_of_mem_Ioo hθ).le
    nlinarith
  · rw [setLIntegral_const,Real.volume_Ioo]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

theorem lev_limit (b : ℝ → ℝ) (θ : ℝ) : ∀ᶠ n : ℕ in atTop, lev b n θ = max 0 (b θ) := by
  filter_upwards [eventually_ge_atTop ⌈max 0 (b θ)⌉₊] with n hn
  exact min_eq_left ((Nat.le_ceil _).trans (by exact_mod_cast hn))

/-- The part that the cut-off leaves out, with the weight of a second moment. -/
def leakAt (b : ℝ → ℝ) (n : ℕ) (θ : ℝ) : ℝ := (max 0 (b θ) - lev b n θ) * θ^2

theorem leak_nn (b : ℝ → ℝ) (n : ℕ) (θ : ℝ) : 0 ≤ leakAt b n θ :=
  mul_nonneg (sub_nonneg.mpr (lev_full b n θ)) (sq_nonneg θ)

theorem leak_le (h0 : ∀ θ ∈ Ioo 0 Real.pi, 0 ≤ b θ) (n : ℕ) {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) :
    leakAt b n θ * Real.sin θ / 2 ≤ b θ * θ ^ (2:ℝ) * Real.sin θ / 2 := by
  have h₁ : leakAt b n θ ≤ b θ * θ ^ (2:ℝ) := by
    rw [Real.rpow_two]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg θ)
    rw [max_eq_right (h0 θ hθ)]
    linarith [lev_nn b n θ]
  have h₄ := (Real.sin_pos_of_mem_Ioo hθ).le
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ h₄) (by norm_num)

theorem leak_meas (hb : Measurable b) (n : ℕ) : Measurable (leakAt b n) :=
  ((measurable_const.max hb).sub (lev_meas hb n)).mul (measurable_id.pow_const 2)

theorem leak_rate (hb : Measurable b) (h0 : ∀ θ ∈ Ioo 0 Real.pi, 0 ≤ b θ) (h2 : angularMoment b 2 < ⊤) (n : ℕ) :
    Rate (leakAt b n) :=
  ⟨leak_meas hb n,leak_nn b n,(setLIntegral_mono' measurableSet_Ioo fun _ hθ => ENNReal.ofReal_le_ofReal (leak_le h0 n hθ)).trans_lt h2⟩

theorem leak_limit (hb : Measurable b) (h0 : ∀ θ ∈ Ioo 0 Real.pi, 0 ≤ b θ) (h2 : angularMoment b 2 < ⊤) :
    Tendsto (fun n => rateMass (leakAt b n)) atTop (𝓝 0) := by
  have h : Tendsto (fun n => ∫⁻ θ in Ioo (0:ℝ) Real.pi, ENNReal.ofReal (leakAt b n θ * Real.sin θ / 2)) atTop
      (𝓝 (∫⁻ _ in Ioo (0:ℝ) Real.pi, 0)) := by
    refine tendsto_lintegral_of_dominated_convergence (fun θ => ENNReal.ofReal (b θ * θ ^ (2:ℝ) * Real.sin θ / 2))
      (fun n => (((leak_meas hb n).mul Real.measurable_sin).div_const 2).ennreal_ofReal) (fun n => ?_) h2.ne ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
      exact ENNReal.ofReal_le_ofReal (leak_le h0 n hθ)
    · refine ae_of_all _ fun θ => ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [lev_limit b θ] with n hn
      simp [leakAt,hn]
  rw [lintegral_zero] at h
  have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  rwa [ENNReal.toReal_zero] at this

/-- A weak singularity gives a finite second moment. -/
theorem second_fin (h0 : ∀ θ ∈ Ioo 0 Real.pi, 0 ≤ b θ) (hw : WeakSingularity b) : angularMoment b 2 < ⊤ := by
  obtain ⟨κ,hκ0,hκ2,hκ⟩ := hw
  have hle : angularMoment b 2 ≤ ENNReal.ofReal (Real.pi ^ (2-κ)) * angularMoment b κ := by
    unfold angularMoment
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioo fun θ hθ => ?_
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg Real.pi_pos.le _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h₁ : θ ^ (2:ℝ) ≤ Real.pi ^ (2-κ) * θ ^ κ := by
      have : θ ^ (2:ℝ) = θ ^ (2-κ) * θ ^ κ := by rw [← Real.rpow_add hθ.1]; ring_nf
      rw [this]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hθ.1.le hθ.2.le (by linarith)) (Real.rpow_nonneg hθ.1.le _)
    have h₄ := (Real.sin_pos_of_mem_Ioo hθ).le
    have h₅ := h0 θ hθ
    calc b θ * θ ^ (2:ℝ) * Real.sin θ / 2 = θ ^ (2:ℝ) * (b θ * Real.sin θ / 2) := by ring
      _ ≤ (Real.pi ^ (2-κ) * θ ^ κ) * (b θ * Real.sin θ / 2) := mul_le_mul_of_nonneg_right h₁ (by positivity)
      _ = _ := by ring
  exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hκ)

/-! ### Integrals over the time and the collisions -/

/-- Time and collisions. -/
def span (s t : ℝ) : Measure (ℝ × Collision) := (volume.restrict (Ioc s t)).prod collisionLaw

theorem timed_int (h : Rate β) (hst : s ≤ t) {J : ℝ × Collision → ℝ} (hJ : Measurable J) (hC : ∀ p, |J p| ≤ C)
    {H : ℝ × Pair → ℝ} (hH : Measurable H) (hi : ∀ τ ∈ Ioc s t, Integrable (fun p => H (τ,p)))
    (hK : ∀ τ ∈ Ioc s t, (∫ p, |H (τ,p)|) ≤ K) :
    Integrable (fun p : ℝ × Collision => β (impact p.2) * J p * H (p.1,p.2.1)) (span s t) ∧
    |∫ p, β (impact p.2) * J p * H (p.1,p.2.1) ∂span s t| ≤ rateMass β * C * K * (t-s) := by
  let := collision_sigma_finite
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC (0,((0,0),unitDir 0)))
  have hR0 : 0 ≤ rateMass β := ENNReal.toReal_nonneg
  let G (p : ℝ × Collision) := β (impact p.2) * J p * H (p.1,p.2.1)
  have hGm : Measurable G := ((h.meas.comp (impact_meas.comp measurable_snd)).mul hJ).mul (hH.comp (by fun_prop))
  have h₁ (τ) (hτ : τ ∈ Ioc s t) := rate_int (Φ := fun z => J (τ,z)) (C := C) (H := fun p => H (τ,p)) h
    (hJ.comp measurable_prodMk_left) (fun z => hC _) (hH.comp measurable_prodMk_left) (hi τ hτ)
  have h₂ (τ) (hτ : τ ∈ Ioc s t) : (∫ z, ‖G (τ,z)‖ ∂collisionLaw) ≤ rateMass β * C * K := by
    have h₃ := rate_int (Φ := fun _ => C) (C := C) (H := fun p => |H (τ,p)|) h measurable_const (fun z => (abs_of_nonneg hC0).le)
      (hH.comp measurable_prodMk_left).abs (hi τ hτ).abs
    refine (integral_mono (h₁ τ hτ).1.norm h₃.1 fun z => ?_).trans ?_
    · simp only [G,Real.norm_eq_abs,abs_mul,abs_of_nonneg (h.nn _)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hC _) (h.nn _)) (abs_nonneg _)
    · rw [h₃.2]
      have e : (∫ p : Pair, (∫ σ, β (angle p.2 σ) * C ∂sphereLaw) * |H (τ,p)|) = ∫ p : Pair, rateMass β * C * |H (τ,p)| := by
        refine integral_congr_ae ?_
        filter_upwards [pair_norm_pos] with p hp
        rw [integral_mul_const,rate_total h (norm_pos_iff.mp hp)]
      rw [e,integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hK τ hτ) (mul_nonneg hR0 hC0)
  have hint : Integrable G (span s t) := by
    refine (integrable_prod_iff hGm.aestronglyMeasurable).mpr ⟨?_,?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
      exact (h₁ τ hτ).1
    · refine Integrable.of_bound (hGm.aestronglyMeasurable.norm.integral_prod_right') (rateMass β * C * K) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      exact h₂ τ hτ
  refine ⟨hint,?_⟩
  change |∫ p, G p ∂span s t| ≤ _
  rw [span,integral_prod _ hint,← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (C := rateMass β * C * K) (by simp) fun τ hτ => ?_).trans (le_of_eq ?_)
  · exact (norm_integral_le_integral_norm _).trans (h₂ τ hτ)
  · rw [Measure.real,Real.volume_Ioc,ENNReal.toReal_ofReal (by linarith)]

/-! ### The equation for the kernel with a cut-off, up to a small error -/

/-- What the uniqueness uses about a solution. -/
structure Course (b : ℝ → ℝ) (E : ℝ) (f : Path) : Prop where
  meas : Measurable (Function.uncurry f)
  adm : ∀ t ≥ 0, Admissible (f t)
  one : ∀ t ≥ 0, mass (f t) = 1
  hot : ∀ t ≥ 0, energy (f t) = E
  cont : ∀ φ : Vel → ℝ, Continuous φ → (∃ C, ∀ x, |φ x| ≤ C) → ContinuousOn (fun t => ∫ v, φ v * f t v) (Ici 0)
  eq : ∀ T > 0, ContinuityB f (naturalFlux (power 0 b) f) T

/-- The collisions with the cut-off, before the exchange. -/
def gust (b : ℝ → ℝ) (f : Path) (n : ℕ) (φ : Density) (p : ℝ × Collision) : ℝ :=
  lev b n (impact p.2) * jump φ p.2 * incoming (f p.1) p.2

theorem jump_measurable (h : Measurable φ) : Measurable (jump φ) := by
  unfold jump pairTest
  exact ((h.comp (by fun_prop)).add (h.comp (by fun_prop))).sub
    ((h.comp (by fun_prop)).add (h.comp (by fun_prop)))

theorem Course.pair (h : Course b E f) : Measurable (fun p : ℝ × Pair => binaryDensity (f p.1) p.2) := by
  unfold binaryDensity pairValue
  exact (h.meas.comp (measurable_fst.prodMk (by fun_prop))).mul (h.meas.comp (measurable_fst.prodMk (by fun_prop)))

theorem Course.unit (h : Course b E f) {τ : ℝ} (hτ : 0 ≤ τ) : (∫ p, |binaryDensity (f τ) p|) = 1 := by
  have := binary_total (f τ)
  rw [h.one τ hτ,one_pow] at this
  rw [← this]
  exact integral_congr_ae (ae_of_all _ fun p => abs_of_nonneg (mul_nonneg ((h.adm τ hτ).2.1 _) ((h.adm τ hτ).2.1 _)))

theorem Course.wide (h : Course b E f) {τ : ℝ} (hτ : 0 ≤ τ) :
    Integrable (fun p : Pair => ‖p.2‖^2 * binaryDensity (f τ) p) ∧ (∫ p : Pair, |‖p.2‖^2 * binaryDensity (f τ) p|) ≤ 1 + 4*E := by
  have ha := h.adm τ hτ
  have hn (p : Pair) : 0 ≤ ‖p.2‖^2 * binaryDensity (f τ) p := mul_nonneg (sq_nonneg _) (mul_nonneg (ha.2.1 _) (ha.2.1 _))
  obtain ⟨h₁,h₂⟩ := binary_moment ha
  refine ⟨h₁,?_⟩
  rw [integral_congr_ae (ae_of_all _ fun p => abs_of_nonneg (hn p))]
  have hE : 0 ≤ E := by rw [← h.hot τ hτ]; exact energy_nn ha
  have h₃ : ENNReal.ofReal (∫ p : Pair, ‖p.2‖^2 * binaryDensity (f τ) p) ≤ ENNReal.ofReal (1+4*E) := by
    rw [ofReal_integral_eq_lintegral_ofReal h₁ (ae_of_all _ hn)]
    refine ((lintegral_mono fun p => ENNReal.ofReal_le_ofReal ?_).trans h₂).trans (le_of_eq ?_)
    · exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (ha.2.1 _) (ha.2.1 _))
    · rw [h.one τ hτ,h.hot τ hτ]
      norm_num
  exact (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp h₃

theorem Course.gust_int (h : Course b E f) (hb : Measurable b) (h0 : 0 ≤ s) (hst : s ≤ t) (hφ : Measurable φ) (hC : ∀ v, |φ v| ≤ C)
    (n : ℕ) : Integrable (gust b f n φ) (span s t) :=
  (timed_int (lev_rate hb n) hst ((jump_measurable hφ).comp measurable_snd) (fun p => Kac.jump_bound hC p.2) h.pair
    (fun τ hτ => binary_integrable (h.adm τ (h0.trans hτ.1.le)).2.2.1)
    (fun τ hτ => (h.unit (h0.trans hτ.1.le)).le)).1

/-- The equation with the cut-off for a test function. -/
theorem Course.cut_test (h : Course b E f) (hb : Measurable b) (hb0 : ∀ θ ∈ Ioo 0 Real.pi, 0 ≤ b θ) (hb2 : angularMoment b 2 < ⊤)
    (h0 : 0 ≤ s) (hst : s < t) (hφ : IsTest φ) (hM : 0 ≤ M) (hG : GradientBound φ M) (n : ℕ) :
    |(∫ v, φ v * f t v) - (∫ v, φ v * f s v) - (∫ p, gust b f n φ p ∂span s t)/2| ≤
      3*M*rateMass (leakAt b n)*(1+4*E)*(t-s) := by
  let := collision_sigma_finite
  obtain ⟨C,hC⟩ := test_bound hφ
  have hφm : Measurable φ := hφ.1.continuous.measurable
  obtain ⟨hi,he⟩ := h.eq t (h0.trans_lt hst) s t h0 hst le_rfl φ hφ
  have hG' (m : ℕ) := h.gust_int hb h0 hst.le hφm hC m
  have hgm (m : ℕ) : Measurable (gust b f m φ) :=
    (((lev_meas hb m).comp (impact_meas.comp measurable_snd)).mul ((jump_measurable hφm).comp measurable_snd)).mul
      (h.pair.comp (f := fun p : ℝ × Collision => (p.1,p.2.1)) (by fun_prop))
  -- the exchange
  have hex (m : ℕ) : (∫ p, lev b m (impact p.2) * (incoming (f p.1) p.2 - outgoing (f p.1) p.2) * jump φ p.2 ∂span s t) =
      2 * ∫ p, gust b f m φ p ∂span s t := by
    obtain ⟨h₁,h₂⟩ := timed_symmetry (μ := volume.restrict (Ioc s t)) reverse_preserving (hgm m) (hG' m)
    have h₁' : Integrable (fun p : ℝ × Collision => gust b f m φ (p.1,reverseCollision p.2)) (span s t) := h₁
    have h₂' : (∫ p, gust b f m φ (p.1,reverseCollision p.2) ∂span s t) = ∫ p, gust b f m φ p ∂span s t := h₂
    rw [two_mul]
    conv_rhs => arg 2; rw [← h₂']
    rw [← integral_add (hG' m) h₁']
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    have e : incoming (f p.1) (reverseCollision p.2) = outgoing (f p.1) p.2 := rfl
    simp only [gust,reverse_angle,reverse_jump,e]
    ring
  -- the axial symmetry
  have hdiff (m : ℕ) (hm : n ≤ m) : |(∫ p, gust b f m φ p ∂span s t) - ∫ p, gust b f n φ p ∂span s t| ≤
      6*M*rateMass (leakAt b n)*(1+4*E)*(t-s) := by
    let D (p : ℝ × Collision) := gust b f m φ p - gust b f n φ p
    have hD : Integrable D (span s t) := (hG' m).sub (hG' n)
    obtain ⟨h₁,h₂⟩ := timed_symmetry (μ := volume.restrict (Ioc s t)) axialFlip_preserving ((hgm m).sub (hgm n)) hD
    have h₁' : Integrable (fun p : ℝ × Collision => D (p.1,axialFlip p.2)) (span s t) := h₁
    have h₂' : (∫ p, D (p.1,axialFlip p.2) ∂span s t) = ∫ p, D p ∂span s t := h₂
    have h₃ : 2 * (∫ p, D p ∂span s t) = ∫ p, (D p + D (p.1,axialFlip p.2)) ∂span s t := by
      rw [integral_add hD h₁',h₂',two_mul]
    obtain ⟨h₄,h₅⟩ := timed_int (leak_rate hb hb0 hb2 n) hst.le (J := fun _ => 3*M) measurable_const
      (fun _ => (abs_of_nonneg (by positivity)).le) (H := fun p => ‖p.2.2‖^2 * binaryDensity (f p.1) p.2)
      ((measurable_snd.snd.norm.pow_const 2).mul h.pair) (fun τ hτ => (h.wide (h0.trans hτ.1.le)).1)
      (fun τ hτ => (h.wide (h0.trans hτ.1.le)).2)
    have h₆ : |∫ p, (D p + D (p.1,axialFlip p.2)) ∂span s t| ≤ rateMass (leakAt b n) * (3*M) * (1+4*E) * (t-s) := by
      refine le_trans ?_ ((le_abs_self _).trans h₅)
      refine abs_integral_le_integral_abs.trans (integral_mono_ae (hD.add h₁').abs h₄ ?_)
      have hpos : ∀ᵐ p ∂span s t, p.1 ∈ Ioc s t :=
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
      filter_upwards [hpos] with p hp
      have ha := h.adm p.1 (h0.trans hp.1.le)
      have e : D p + D (p.1,axialFlip p.2) = (lev b m (impact p.2) - lev b n (impact p.2)) * axialJump φ p.2 * incoming (f p.1) p.2 := by
        have e₁ : impact (axialFlip p.2) = impact p.2 := axialTurn_angle _ _
        have e₂ : incoming (f p.1) (axialFlip p.2) = incoming (f p.1) p.2 := rfl
        have e₃ : axialJump φ p.2 = jump φ p.2 + jump φ (axialFlip p.2) := rfl
        simp only [D,gust,e₁,e₂,e₃]
        ring
      change |D p + D (p.1,axialFlip p.2)| ≤ _
      have hF : 0 ≤ incoming (f p.1) p.2 := mul_nonneg (ha.2.1 _) (ha.2.1 _)
      have hl₁ : 0 ≤ lev b m (impact p.2) - lev b n (impact p.2) :=
        sub_nonneg.mpr (min_le_min_left _ (by exact_mod_cast hm))
      have hl₂ : lev b m (impact p.2) - lev b n (impact p.2) ≤ max 0 (b (impact p.2)) - lev b n (impact p.2) :=
        sub_le_sub_right (lev_full _ _ _) _
      rw [e,abs_mul,abs_mul,abs_of_nonneg hF,abs_of_nonneg hl₁]
      have h₇ := axialJump_bound hφ hM hG p.2
      calc _ ≤ (max 0 (b (impact p.2)) - lev b n (impact p.2)) * (3 * M * impact p.2 ^ 2 * ‖p.2.1.2‖^2) * incoming (f p.1) p.2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul hl₂ h₇ (abs_nonneg _) (hl₁.trans hl₂)) hF
        _ = _ := by simp only [leakAt]; change _ = _ * _ * (_ * incoming (f p.1) p.2); ring
    have h₈ : (∫ p, D p ∂span s t) = (∫ p, gust b f m φ p ∂span s t) - ∫ p, gust b f n φ p ∂span s t := integral_sub (hG' m) (hG' n)
    rw [← h₈]
    rw [← h₃,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at h₆
    have hE : 0 ≤ E := by rw [← h.hot s h0]; exact energy_nn (h.adm s h0)
    have hr : 0 ≤ rateMass (leakAt b n) := ENNReal.toReal_nonneg
    have : 0 ≤ rateMass (leakAt b n) * M * (1+4*E) * (t-s) := by
      have := sub_nonneg.mpr hst.le
      positivity
    nlinarith
  -- the limit without a cut-off
  have hlim : Tendsto (fun m => (∫ p, lev b m (impact p.2) * (incoming (f p.1) p.2 - outgoing (f p.1) p.2) * jump φ p.2 ∂span s t))
      atTop (𝓝 (∫ p, naturalFlux (power 0 b) f p.1 p.2 * jump φ p.2 ∂span s t)) := by
    obtain ⟨-,hx,hy⟩ := joint_inputs (γ := 0) hb h.meas
    have e (p : ℝ × Collision) : naturalFlux (power 0 b) f p.1 p.2 =
        max 0 (b (impact p.2)) * (incoming (f p.1) p.2 - outgoing (f p.1) p.2) := by
      change ‖p.2.1.2‖ ^ (0:ℝ) * max 0 (b (impact p.2)) * _ = _
      rw [Real.rpow_zero,one_mul]
    refine tendsto_integral_of_dominated_convergence (fun p => |naturalFlux (power 0 b) f p.1 p.2 * jump φ p.2|)
      (fun m => ?_) hi.abs (fun m => ae_of_all _ fun p => ?_) (ae_of_all _ fun p => ?_)
    · exact ((((lev_meas hb m).comp (impact_meas.comp measurable_snd)).mul (hx.sub hy)).mul
        ((jump_measurable hφm).comp measurable_snd)).aestronglyMeasurable
    · rw [e,Real.norm_eq_abs,abs_mul,abs_mul,abs_mul,abs_mul,abs_of_nonneg (lev_nn _ _ _),abs_of_nonneg (le_max_left 0 (b (impact p.2)))]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (lev_full _ _ _) (abs_nonneg _)) (abs_nonneg _)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [lev_limit b (impact p.2)] with m hm
      rw [hm,e]
  have hval : (∫ v, φ v * f t v) - (∫ v, φ v * f s v) = (∫ p, naturalFlux (power 0 b) f p.1 p.2 * jump φ p.2 ∂span s t)/4 := by
    rw [span,integral_prod _ hi,← he]
    have i₁ (r : ℝ) (hr : 0 ≤ r) : Integrable (fun v => φ v * f r v) :=
      (h.adm r hr).2.2.1.bdd_mul hφm.aestronglyMeasurable (ae_of_all _ fun v => hC v)
    rw [← integral_sub (i₁ t (h0.trans hst.le)) (i₁ s h0)]
    exact integral_congr_ae (ae_of_all _ fun v => by ring)
  have hlim' : Tendsto (fun m => |(∫ p, gust b f m φ p ∂span s t)/2 - (∫ p, gust b f n φ p ∂span s t)/2|) atTop
      (𝓝 |(∫ v, φ v * f t v) - (∫ v, φ v * f s v) - (∫ p, gust b f n φ p ∂span s t)/2|) := by
    refine Tendsto.abs (Tendsto.sub_const ?_ _)
    rw [hval]
    refine (hlim.div_const 4).congr fun m => ?_
    rw [hex m]
    ring
  refine le_of_tendsto hlim' ?_
  filter_upwards [eventually_ge_atTop n] with m hm
  have := hdiff m hm
  rw [← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith

end Kinetic.NoCut
end
