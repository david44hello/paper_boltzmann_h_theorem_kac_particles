module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.NoCutUniqueWave
public import Kinetic.KacCasesXu

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Kinetic.Unique Kinetic.Weak Kinetic.Graze Kinetic.Outside Kinetic.Transport
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic.NoCut

variable {b : ℝ → ℝ} {f g : Path} {f₀ : Density} {s t T E M C α : ℝ} {u w : Density} {ξ : Vel}

/-- A solution in the sense of the theorem has the properties that the uniqueness uses. -/
theorem course_of_weak (h : conservativeWeak (power 0 b) f₀ f) : Course b (energy f₀) f :=
  ⟨h.2.1,fun t ht => (h.2.2.1 t ht).1,fun t ht => (h.2.2.1 t ht).2.1,fun t ht => (h.2.2.1 t ht).2.2.2,h.2.2.2.1,h.2.2.2.2⟩

/-! ### The distance of two states -/

/-- The Fourier transforms of two states differ at most by a multiple of the square of the frequency. -/
def Beside (u w : Density) (m : ℝ) : Prop := ∀ (ξ : Vel) (α : ℝ), |tone u ξ α - tone w ξ α| ≤ m * ‖ξ‖^2

theorem wave_taylor (ξ : Vel) (α : ℝ) (v : Vel) :
    |wave ξ α v - Real.cos α + inner ℝ ξ v * Real.sin α| ≤ 3 * ‖ξ‖^2 * ‖v‖^2 := by
  let x : ℝ := inner ℝ ξ v
  have hx : x^2 ≤ ‖ξ‖^2 * ‖v‖^2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm ξ v) 2
    rw [sq_abs,mul_pow] at this
    exact this
  have h₁ : |Real.cos x - 1| ≤ x^2 := by
    have h₁ := Real.one_sub_sq_div_two_le_cos (x := x)
    have h₂ := Real.cos_le_one x
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg x],by nlinarith [sq_nonneg x]⟩
  have h₂ : |x - Real.sin x| ≤ 2*x^2 := by
    rcases le_total |x| 1 with h | h
    · refine (Real.abs_sub_sin_le x).trans ?_
      have h₀ := abs_nonneg x
      have e : x^2 = |x|^2 := (sq_abs x).symm
      rw [e]
      have : |x|^3 ≤ |x|^2 := by
        calc |x|^3 = |x|^2 * |x| := by ring
          _ ≤ |x|^2 * 1 := mul_le_mul_of_nonneg_left h (sq_nonneg _)
          _ = _ := mul_one _
      nlinarith [sq_nonneg |x|]
    · have h₃ := (abs_sub x (Real.sin x)).trans (add_le_add le_rfl (Real.abs_sin_le_one x))
      have e : x^2 = |x|^2 := (sq_abs x).symm
      rw [e]
      nlinarith
  have e : wave ξ α v - Real.cos α + x * Real.sin α = (Real.cos x - 1) * Real.cos α + (x - Real.sin x) * Real.sin α := by
    change Real.cos (x + α) - Real.cos α + x * Real.sin α = _
    rw [Real.cos_add]
    ring
  change |wave ξ α v - Real.cos α + x * Real.sin α| ≤ _
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  have h₃ := mul_le_mul h₁ (Real.abs_cos_le_one α) (abs_nonneg _) (sq_nonneg x)
  have h₄ := mul_le_mul h₂ (Real.abs_sin_le_one α) (abs_nonneg _) (by positivity)
  nlinarith

/-- States with the same mass and momentum. -/
theorem beside_start (hu : Admissible u) (hw : Admissible w) (hm : mass u = mass w) (hp : momentum u = momentum w) :
    Beside u w (3*(energy u + energy w)) := by
  have key {z : Density} (hz : Admissible z) (ξ : Vel) (α : ℝ) :
      |tone z ξ α - Real.cos α * mass z + Real.sin α * inner ℝ ξ (momentum z)| ≤ 3*‖ξ‖^2*energy z := by
    have hv : Integrable (fun v => z v • v) := by
      have h₁ : Integrable (fun v => z v + ‖v‖^2 * z v) := hz.2.2.1.add hz.2.2.2
      refine h₁.mono' (hz.1.smul measurable_id).aestronglyMeasurable (ae_of_all _ fun v => ?_)
      have h0 := hz.2.1 v
      rw [norm_smul,Real.norm_of_nonneg h0]
      nlinarith [norm_nonneg v,sq_nonneg (‖v‖-1),mul_nonneg h0 (sq_nonneg (‖v‖-1)),mul_nonneg h0 (norm_nonneg v)]
    have i₁ := wave_int hz ξ α
    have i₂ : Integrable (fun v => Real.cos α * z v) := hz.2.2.1.const_mul _
    have i₃ : Integrable (fun v => Real.sin α * inner ℝ ξ (z v • v)) := (hv.const_inner ξ).const_mul _
    have e : tone z ξ α - Real.cos α * mass z + Real.sin α * inner ℝ ξ (momentum z) =
        ∫ v, ((wave ξ α v * z v - Real.cos α * z v) + Real.sin α * inner ℝ ξ (z v • v)) := by
      have i₁₂ : Integrable (fun v => wave ξ α v * z v - Real.cos α * z v) := i₁.sub i₂
      rw [integral_add i₁₂ i₃,integral_sub i₁ i₂,integral_const_mul,integral_const_mul,integral_inner hv]
      rfl
    rw [e]
    unfold energy
    rw [← integral_const_mul]
    refine abs_integral_le_integral_abs.trans (integral_mono ((i₁.sub i₂).add i₃).abs (hz.2.2.2.const_mul _) fun v => ?_)
    have h₁ := mul_le_mul_of_nonneg_right (wave_taylor ξ α v) (hz.2.1 v)
    have e₂ : (wave ξ α v * z v - Real.cos α * z v) + Real.sin α * inner ℝ ξ (z v • v) =
        (wave ξ α v - Real.cos α + inner ℝ ξ v * Real.sin α) * z v := by
      rw [real_inner_smul_right]
      ring
    change |(wave ξ α v * z v - Real.cos α * z v) + Real.sin α * inner ℝ ξ (z v • v)| ≤ _
    rw [e₂,abs_mul,abs_of_nonneg (hz.2.1 v)]
    refine h₁.trans (le_of_eq ?_)
    ring
  intro ξ α
  have h₁ := abs_le.mp (key hu ξ α)
  have h₂ := abs_le.mp (key hw ξ α)
  rw [hm,hp] at h₁
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

theorem twin_int (hu : Admissible u) (hw : Admissible w) (p q : Vel) (α : ℝ) :
    Integrable (fun z : Vel × Vel => Real.cos (inner ℝ p z.1 + inner ℝ q z.2 + α) * (u z.1 * w z.2)) :=
  (hu.2.2.1.mul_prod hw.2.2.1).bdd_mul (c := 1) (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun z => Real.abs_cos_le_one _)

/-- The products at the two halves of a frequency stay beside each other. -/
theorem beside_twin (hu : Admissible u) (hw : Admissible w) (h1 : mass u = 1) (h2 : mass w = 1) (h : Beside u w M)
    (ξ : Vel) (σ : Direction) (α : ℝ) : |twin u ξ σ α - twin w ξ σ α| ≤ M * ‖ξ‖^2 := by
  let p := high ξ σ
  let q := low ξ σ
  let I (x y : Density) : ℝ := ∫ z : Vel × Vel, Real.cos (inner ℝ p z.1 + inner ℝ q z.2 + α) * (x z.1 * y z.2)
  have h₁ : |I u u - I w u| ≤ M * ‖p‖^2 := by
    have e (x : Density) (hx : Admissible x) : I x u = ∫ v₂, tone x p (inner ℝ q v₂ + α) * u v₂ := by
      refine (integral_prod_symm _ (twin_int hx hu p q α)).trans (integral_congr_ae (ae_of_all _ fun v₂ => ?_))
      simp only [tone,wave]
      rw [← integral_mul_const]
      refine integral_congr_ae (ae_of_all _ fun v₁ => ?_)
      simp only [add_assoc]
      ring
    have i (x : Density) (hx : Admissible x) : Integrable (fun v₂ => tone x p (inner ℝ q v₂ + α) * u v₂) := by
      refine (twin_int hx hu p q α).integral_prod_right.congr (ae_of_all _ fun v₂ => ?_)
      simp only [tone,wave]
      rw [← integral_mul_const]
      refine integral_congr_ae (ae_of_all _ fun v₁ => ?_)
      simp only [add_assoc]
      ring
    rw [e u hu,e w hw,← integral_sub (i u hu) (i w hw)]
    refine (abs_integral_le_integral_abs.trans (integral_mono ((i u hu).sub (i w hw)).abs (hu.2.2.1.const_mul (M*‖p‖^2)) fun v => ?_)).trans ?_
    · change |tone u p _ * u v - tone w p _ * u v| ≤ _
      rw [← sub_mul,abs_mul,abs_of_nonneg (hu.2.1 v)]
      exact mul_le_mul_of_nonneg_right (h p _) (hu.2.1 v)
    · rw [integral_const_mul]
      change _ * mass u ≤ _
      rw [h1,mul_one]
  have h₂ : |I w u - I w w| ≤ M * ‖q‖^2 := by
    have e (x : Density) (hx : Admissible x) : I w x = ∫ v₁, tone x q (inner ℝ p v₁ + α) * w v₁ := by
      refine (integral_prod _ (twin_int hw hx p q α)).trans (integral_congr_ae (ae_of_all _ fun v₁ => ?_))
      simp only [tone,wave]
      rw [← integral_mul_const]
      refine integral_congr_ae (ae_of_all _ fun v₂ => ?_)
      have : (inner ℝ p v₁ : ℝ) + inner ℝ q v₂ + α = inner ℝ q v₂ + (inner ℝ p v₁ + α) := by ring
      simp only [this]
      ring
    have i (x : Density) (hx : Admissible x) : Integrable (fun v₁ => tone x q (inner ℝ p v₁ + α) * w v₁) := by
      refine (twin_int hw hx p q α).integral_prod_left.congr (ae_of_all _ fun v₁ => ?_)
      simp only [tone,wave]
      rw [← integral_mul_const]
      refine integral_congr_ae (ae_of_all _ fun v₂ => ?_)
      have : (inner ℝ p v₁ : ℝ) + inner ℝ q v₂ + α = inner ℝ q v₂ + (inner ℝ p v₁ + α) := by ring
      simp only [this]
      ring
    rw [e u hu,e w hw,← integral_sub (i u hu) (i w hw)]
    refine (abs_integral_le_integral_abs.trans (integral_mono ((i u hu).sub (i w hw)).abs (hw.2.2.1.const_mul (M*‖q‖^2)) fun v => ?_)).trans ?_
    · change |tone u q _ * w v - tone w q _ * w v| ≤ _
      rw [← sub_mul,abs_mul,abs_of_nonneg (hw.2.1 v)]
      exact mul_le_mul_of_nonneg_right (h q _) (hw.2.1 v)
    · rw [integral_const_mul]
      change _ * mass w ≤ _
      rw [h2,mul_one]
  change |I u u - I w w| ≤ _
  rw [← halves ξ σ,mul_add]
  refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans (add_le_add h₁ h₂))
  congr 1
  ring

/-! ### The comparison in time -/

theorem Course.tone_cont (h : Course b E f) (ξ : Vel) (α : ℝ) : ContinuousOn (fun t => tone (f t) ξ α) (Ici 0) :=
  h.cont _ (wave_cont ξ α) ⟨1,wave_le ξ α⟩

/-- One step: a bound for the distance that holds on an interval improves itself. -/
theorem beside_step (hf : Course b E f) (hg : Course b E g) (hb : Measurable b) (hb0 : ∀ θ ∈ Ioo 0 Real.pi, 0 ≤ b θ)
    (hb2 : angularMoment b 2 < ⊤) (n : ℕ) {A κ : ℝ} (hA : 0 ≤ A) (hκ0 : 0 < κ)
    (hκ : 12*rateMass (leakAt b n)*(1+4*E) ≤ κ) (hstart : ∀ ξ α, tone (f 0) ξ α = tone (g 0) ξ α)
    (h : ∀ τ ∈ Icc 0 T, Beside (f τ) (g τ) (A + κ*τ)) :
    ∀ τ ∈ Icc 0 T, Beside (f τ) (g τ) (A*(1-Real.exp (-rateMass (lev b n)*τ)) + κ*τ) := by
  intro t₀ ht₀ ξ α
  rcases eq_or_ne ξ 0 with rfl | hξ
  · have e (x : Density) : tone x 0 α = Real.cos α * mass x := by
      unfold tone wave mass
      simp only [inner_zero_left,zero_add]
      rw [integral_const_mul]
    rw [e,e,hf.one t₀ ht₀.1,hg.one t₀ ht₀.1]
    simp
  let Λ := rateMass (lev b n)
  have hΛ : 0 ≤ Λ := ENNReal.toReal_nonneg
  have hξ2 : 0 < ‖ξ‖^2 := by have := norm_pos_iff.mpr hξ; positivity
  let y (τ : ℝ) := tone (f τ) ξ α - tone (g τ) ξ α
  let F (x : Path) (τ : ℝ) := (∫ σ, lev b n (angle ξ σ) * twin (x τ) ξ σ α ∂sphereLaw) - Λ * tone (x τ) ξ α
  have hyc : ContinuousOn y (Ici 0) := (hf.tone_cont ξ α).sub (hg.tone_cont ξ α)
  let err := 6*‖ξ‖^2*rateMass (leakAt b n)*(1+4*E)
  have herr : err ≤ κ/2*‖ξ‖^2 := by
    have := mul_le_mul_of_nonneg_right hκ hξ2.le
    simp only [err]
    linarith
  -- the integrated equation of the difference
  have heq (x z : ℝ) (hx : 0 ≤ x) (hz : x < z) : IntegrableOn (fun τ => F f τ - F g τ) (Ioc x z) ∧
      |y z - y x - ∫ τ in Ioc x z, (F f τ - F g τ)| ≤ err*(z-x) := by
    obtain ⟨i₁,e₁⟩ := hf.wave_eq hb hb0 hb2 hx hz n hξ α
    obtain ⟨i₂,e₂⟩ := hg.wave_eq hb hb0 hb2 hx hz n hξ α
    refine ⟨i₁.sub i₂,?_⟩
    have : (∫ τ in Ioc x z, (F f τ - F g τ)) = (∫ τ in Ioc x z, F f τ) - ∫ τ in Ioc x z, F g τ := integral_sub i₁ i₂
    rw [this]
    have h₁ := abs_le.mp e₁
    have h₂ := abs_le.mp e₂
    simp only [y,err]
    exact abs_le.mpr ⟨by linarith [h₁.1,h₂.2],by linarith [h₁.2,h₂.1]⟩
  -- the gain part of the difference
  have hgain (τ : ℝ) (hτ : τ ∈ Icc 0 T) : |(F f τ - F g τ) + Λ * y τ| ≤ Λ * ((A+κ*τ)*‖ξ‖^2) := by
    let := sphere_prob
    have hm : 0 ≤ (A+κ*τ)*‖ξ‖^2 := mul_nonneg (add_nonneg hA (mul_nonneg hκ0.le hτ.1)) hξ2.le
    have hlm : Measurable (fun σ => lev b n (angle ξ σ)) := (lev_meas hb n).comp (Graze.angle_meas _)
    have hln (θ) : |lev b n θ| ≤ n := by rw [abs_of_nonneg (lev_nn _ _ _)]; exact min_le_right _ _
    have hli : Integrable (fun σ => lev b n (angle ξ σ)) sphereLaw := Integrable.of_bound hlm.aestronglyMeasurable n (ae_of_all _ fun σ => hln _)
    have htm (x : Density) (hx : Admissible x) : Measurable (fun σ => twin x ξ σ α) := by
      have hxm := hx.1
      unfold twin
      refine (StronglyMeasurable.integral_prod_right (f := fun σ : Direction => fun z : Vel × Vel =>
        Real.cos (inner ℝ (high ξ σ) z.1 + inner ℝ (low ξ σ) z.2 + α) * (x z.1 * x z.2)) ?_).measurable
      refine Measurable.stronglyMeasurable (Measurable.mul (Continuous.measurable ?_) ((hxm.comp (by fun_prop)).mul (hxm.comp (by fun_prop))))
      unfold high low
      fun_prop
    have htb (x : Density) (hx : Admissible x) (h1 : mass x = 1) (σ : Direction) : |twin x ξ σ α| ≤ 1 := by
      unfold twin
      have i₁ : Integrable (fun z : Vel × Vel => x z.1 * x z.2) := hx.2.2.1.mul_prod hx.2.2.1
      refine (abs_integral_le_integral_abs.trans (integral_mono (twin_int hx hx _ _ α).abs i₁ fun z => ?_)).trans (le_of_eq ?_)
      · change |Real.cos _ * (x z.1 * x z.2)| ≤ _
        rw [abs_mul,abs_of_nonneg (mul_nonneg (hx.2.1 _) (hx.2.1 _))]
        exact mul_le_of_le_one_left (mul_nonneg (hx.2.1 _) (hx.2.1 _)) (Real.abs_cos_le_one _)
      · refine (integral_prod_mul (μ := (volume : Measure Vel)) (ν := (volume : Measure Vel)) x x).trans ?_
        change mass x * mass x = 1
        rw [h1,one_mul]
    have hti (x : Density) (hx : Admissible x) (h1 : mass x = 1) : Integrable (fun σ => lev b n (angle ξ σ) * twin x ξ σ α) sphereLaw := by
      refine Integrable.of_bound (hlm.mul (htm x hx)).aestronglyMeasurable (n*1) (ae_of_all _ fun σ => ?_)
      rw [norm_mul]
      exact mul_le_mul (hln _) (htb x hx h1 σ) (abs_nonneg _) (Nat.cast_nonneg n)
    have haf := hf.adm τ hτ.1
    have hag := hg.adm τ hτ.1
    have h1f := hf.one τ hτ.1
    have h1g := hg.one τ hτ.1
    have e : (F f τ - F g τ) + Λ * y τ = ∫ σ, lev b n (angle ξ σ) * (twin (f τ) ξ σ α - twin (g τ) ξ σ α) ∂sphereLaw := by
      simp only [mul_sub]
      rw [integral_sub (hti _ haf h1f) (hti _ hag h1g)]
      simp only [F,y]
      ring
    rw [e]
    have i₂ : Integrable (fun σ => lev b n (angle ξ σ) * (twin (f τ) ξ σ α - twin (g τ) ξ σ α)) sphereLaw := by
      simp only [mul_sub]
      exact (hti _ haf h1f).sub (hti _ hag h1g)
    refine (abs_integral_le_integral_abs.trans (integral_mono i₂.abs (hli.mul_const ((A+κ*τ)*‖ξ‖^2)) fun σ => ?_)).trans (le_of_eq ?_)
    · change |lev b n _ * _| ≤ _
      rw [abs_mul,abs_of_nonneg (lev_nn _ _ _)]
      exact mul_le_mul_of_nonneg_left (beside_twin haf hag h1f h1g (h τ hτ) ξ σ α) (lev_nn _ _ _)
    · rw [integral_mul_const,rate_total (lev_rate hb n) hξ]
  -- the comparison
  let B (τ : ℝ) := (A*(1-Real.exp (-Λ*τ)) + κ*τ)*‖ξ‖^2
  let B' (τ : ℝ) := (A*(Λ*Real.exp (-Λ*τ)) + κ)*‖ξ‖^2
  let D (τ : ℝ) := -Λ*|y τ| + Λ*((A+κ*τ)*‖ξ‖^2) + err
  have hBd (x : ℝ) : HasDerivAt B (B' x) x := by
    have h₁ : HasDerivAt (fun τ => Real.exp (-Λ*τ)) (Real.exp (-Λ*x) * (-Λ*1)) x := ((hasDerivAt_id x).const_mul (-Λ)).exp
    have h₂ := ((((hasDerivAt_const x (1:ℝ)).sub h₁).const_mul A).add ((hasDerivAt_id x).const_mul κ)).mul_const (‖ξ‖^2)
    refine h₂.congr_deriv ?_
    simp only [B']
    ring
  have key := image_norm_le_of_liminf_right_slope_norm_lt_deriv_boundary (a := 0) (b := T) (f := y) (f' := D)
    (hyc.mono fun x hx => hx.1) (fun x hx r hr => ?_) (B := B) (B' := B') ?_ (fun x _ => (hBd x).continuousAt.continuousWithinAt)
    (fun x _ => (hBd x).hasDerivWithinAt) (fun x hx he => ?_)
  · have := key ht₀
    rwa [Real.norm_eq_abs] at this
  · -- slopes
    obtain ⟨ε,hε,hε'⟩ : ∃ ε > 0, D x + Λ*ε + Λ*(κ*ε*‖ξ‖^2) < r := by
      have hl : Tendsto (fun ε : ℝ => D x + Λ*ε + Λ*(κ*ε*‖ξ‖^2)) (𝓝[>] 0) (𝓝 (D x + Λ*0 + Λ*(κ*0*‖ξ‖^2))) := by
        refine Tendsto.mono_left (Continuous.tendsto (by fun_prop) 0) nhdsWithin_le_nhds
      have hl' : D x + Λ*0 + Λ*(κ*0*‖ξ‖^2) < r := by simpa using hr
      obtain ⟨ε,h₁,h₂⟩ := ((hl.eventually (gt_mem_nhds hl')).and self_mem_nhdsWithin).exists
      exact ⟨ε,h₂,h₁⟩
    have hcx := hyc x hx.1
    obtain ⟨δ,hδ,hδ'⟩ := Metric.continuousWithinAt_iff.mp hcx (ε/4) (by positivity)
    have hev : ∀ᶠ z in 𝓝[>] x, slope (norm ∘ y) x z < r := by
      have h₁ : ∀ᶠ z in 𝓝[>] x, z < min (min (x+δ) (x+ε)) T := 
        nhdsWithin_le_nhds (Iio_mem_nhds (lt_min (lt_min (by linarith) (by linarith)) hx.2))
      filter_upwards [h₁,self_mem_nhdsWithin] with z hz hxz
      have hxz' : x < z := hxz
      have hz₁ : z < x+δ := hz.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      have hz₂ : z < x+ε := hz.trans_le ((min_le_left _ _).trans (min_le_right _ _))
      have hz₃ : z < T := hz.trans_le (min_le_right _ _)
      obtain ⟨i₁,e₁⟩ := heq x z hx.1 hxz'
      have hnear (τ : ℝ) (hτ : τ ∈ Icc x z) : |y τ - y x| < ε/4 := by
        have := hδ' (show τ ∈ Ici (0:ℝ) from hx.1.trans hτ.1) (by
          rw [Real.dist_eq,abs_of_nonneg (by linarith [hτ.1])]
          linarith [hτ.2])
        rwa [Real.dist_eq] at this
      -- one sign at a time
      have hone (c : ℝ) (hc : c = 1 ∨ c = -1) : c * y z ≤ |y x| + (z-x)*(D x + Λ*ε + Λ*(κ*ε*‖ξ‖^2)) ∨ c * y z < |y z| := by
        by_cases hcz : c * y z = |y z|
        · left
          have hcabs (p : ℝ) : c*p ≤ |p| := by
            rcases hc with rfl | rfl
            · rw [one_mul]; exact le_abs_self p
            · rw [neg_one_mul]; exact neg_le_abs p
          have hclow (p : ℝ) : -|p| ≤ c*p := by
            rcases hc with rfl | rfl
            · rw [one_mul]; exact neg_abs_le p
            · rw [neg_one_mul]; linarith [le_abs_self p]
          have hI : c * (∫ τ in Ioc x z, (F f τ - F g τ)) ≤
              (z-x)*(-Λ*|y x| + Λ*((A+κ*x)*‖ξ‖^2) + Λ*ε + Λ*(κ*ε*‖ξ‖^2)) := by
            rw [← integral_const_mul]
            have hc' : (∫ _ in Ioc x z, (-Λ*|y x| + Λ*((A+κ*x)*‖ξ‖^2) + Λ*ε + Λ*(κ*ε*‖ξ‖^2))) =
                (z-x)*(-Λ*|y x| + Λ*((A+κ*x)*‖ξ‖^2) + Λ*ε + Λ*(κ*ε*‖ξ‖^2)) := by
              rw [setIntegral_const,Measure.real,Real.volume_Ioc,ENNReal.toReal_ofReal (by linarith),smul_eq_mul]
            rw [← hc']
            refine setIntegral_mono_on (i₁.const_mul c) (by simp) measurableSet_Ioc fun τ hτ => ?_
            have hτ' : τ ∈ Icc 0 T := ⟨hx.1.trans hτ.1.le,hτ.2.trans hz₃.le⟩
            have a₁ := hgain τ hτ'
            have a₂ := hcabs ((F f τ - F g τ) + Λ * y τ)
            have a₃ := hnear τ ⟨hτ.1.le,hτ.2⟩
            have a₄ := hnear z ⟨hxz'.le,le_rfl⟩
            have a₅ : |y x| - ε ≤ c * y τ := by
              have b₁ := hclow (y τ - y z)
              have b₂ : |y τ - y z| ≤ ε/4 + ε/4 := by
                have := abs_sub_le (y τ) (y x) (y z)
                rw [abs_sub_comm (y x) (y z)] at this
                linarith
              have b₃ : |y x| ≤ |y z| + ε/4 := by
                have := abs_sub_abs_le_abs_sub (y x) (y z)
                rw [abs_sub_comm (y x) (y z)] at this
                linarith
              have b₄ := hcabs (y x - y τ)
              have b₅ := abs_sub_comm (y x) (y τ)
              have b₆ : c * (y τ - y z) = c * y τ - c * y z := by ring
              have b₇ : |y z| ≤ |y z| := le_rfl
              have b₈ := hclow (y τ - y x)
              have b₉ : c*(y τ - y x) = c*y τ - c*y x := by ring
              have b₁₀ : |y z| - ε/4 ≤ c * y x := by
                have d₁ := hcabs (y z - y x)
                have d₂ : c*(y z - y x) = c*y z - c*y x := by ring
                linarith
              have b₁₁ : |y x| ≤ c * y x + ε := by linarith
              by_cases hs : c * y x = |y x|
              · linarith
              · have hs' : c * y x = -|y x| := by
                  rcases hc with rfl | rfl
                  · rcases abs_cases (y x) with h' | h'
                    · exact absurd (by rw [one_mul]; exact h'.1.symm) hs
                    · rw [h'.1]; ring
                  · rcases abs_cases (y x) with h' | h'
                    · rw [h'.1]; ring
                    · exact absurd (by rw [h'.1]; ring) hs
                have h0 := abs_nonneg (y x)
                have h00 := abs_nonneg (y z)
                linarith
            have a₆ := mul_le_mul_of_nonneg_left a₅ hΛ
            have a₇ : Λ * ((A+κ*τ)*‖ξ‖^2) ≤ Λ*((A+κ*x)*‖ξ‖^2) + Λ*(κ*ε*‖ξ‖^2) := by
              rw [← mul_add]
              refine mul_le_mul_of_nonneg_left ?_ hΛ
              rw [← add_mul]
              refine mul_le_mul_of_nonneg_right ?_ hξ2.le
              have : κ*τ ≤ κ*(x+ε) := mul_le_mul_of_nonneg_left (by linarith [hτ.2]) hκ0.le
              linarith
            have a₈ : c*((F f τ - F g τ) + Λ * y τ) = c*(F f τ - F g τ) + Λ*(c*y τ) := by ring
            change c*(F f τ - F g τ) ≤ _
            linarith
          have a₁ := hcabs (y z - y x - ∫ τ in Ioc x z, (F f τ - F g τ))
          have a₂ := hcabs (y x)
          have a₃ : c*(y z - y x - ∫ τ in Ioc x z, (F f τ - F g τ)) = c*y z - c*y x - c*∫ τ in Ioc x z, (F f τ - F g τ) := by ring
          have a₄ : (z-x)*(D x + Λ*ε + Λ*(κ*ε*‖ξ‖^2)) = (z-x)*(-Λ*|y x| + Λ*((A+κ*x)*‖ξ‖^2) + Λ*ε + Λ*(κ*ε*‖ξ‖^2)) + err*(z-x) := by
            simp only [D]
            ring
          linarith
        · right
          refine lt_of_le_of_ne ?_ hcz
          rcases hc with rfl | rfl
          · rw [one_mul]; exact le_abs_self _
          · rw [neg_one_mul]; exact neg_le_abs _
      have hfin : |y z| ≤ |y x| + (z-x)*(D x + Λ*ε + Λ*(κ*ε*‖ξ‖^2)) := by
        rcases abs_cases (y z) with h' | h'
        · rcases hone 1 (Or.inl rfl) with h'' | h''
          · rw [one_mul] at h''; rw [h'.1]; exact h''
          · rw [one_mul,h'.1] at h''; exact absurd h'' (lt_irrefl _)
        · rcases hone (-1) (Or.inr rfl) with h'' | h''
          · rw [neg_one_mul] at h''; rw [h'.1]; exact h''
          · rw [neg_one_mul,h'.1] at h''; exact absurd h'' (lt_irrefl _)
      rw [slope_def_field]
      change (|y z| - |y x|)/(z-x) < r
      rw [div_lt_iff₀ (by linarith)]
      have := mul_lt_mul_of_pos_left hε' (show 0 < z-x by linarith)
      linarith
    exact hev.frequently
  · simp only [y,B]
    rw [hstart ξ α]
    simp
  · rw [Real.norm_eq_abs] at he
    simp only [D,B']
    rw [he]
    simp only [B]
    have : -Λ*((A*(1-Real.exp (-Λ*x)) + κ*x)*‖ξ‖^2) + Λ*((A+κ*x)*‖ξ‖^2) = A*(Λ*Real.exp (-Λ*x))*‖ξ‖^2 := by ring
    rw [this]
    have h₂ : 0 < κ/2*‖ξ‖^2 := by positivity
    nlinarith

/-- Two solutions have the same Fourier transform at all times. -/
theorem tones_agree (hf : Course b E f) (hg : Course b E g) (hb : Measurable b) (hb0 : ∀ θ ∈ Ioo 0 Real.pi, 0 ≤ b θ)
    (hb2 : angularMoment b 2 < ⊤) (hp : ∀ t ≥ 0, momentum (f t) = momentum (g t))
    (hstart : ∀ ξ α, tone (f 0) ξ α = tone (g 0) ξ α) {t : ℝ} (ht : 0 ≤ t) (ξ : Vel) (α : ℝ) : tone (f t) ξ α = tone (g t) ξ α := by
  have hE : 0 ≤ E := by rw [← hf.hot 0 le_rfl]; exact energy_nn (hf.adm 0 le_rfl)
  -- a fixed cut-off
  have hfix (n : ℕ) (κ : ℝ) (hκ0 : 0 < κ) (hκ : 12*rateMass (leakAt b n)*(1+4*E) ≤ κ) : |tone (f t) ξ α - tone (g t) ξ α| ≤ κ*t*‖ξ‖^2 := by
    let Λ := rateMass (lev b n)
    have hΛ : 0 ≤ Λ := ENNReal.toReal_nonneg
    let q := 1 - Real.exp (-Λ*t)
    have hq1 : q < 1 := by have := Real.exp_pos (-Λ*t); simp only [q]; linarith
    have hq0 : 0 ≤ q := by
      have : Real.exp (-Λ*t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      simp only [q]; linarith
    let A₀ := 3*(E+E)
    have hA₀ : 0 ≤ A₀ := by positivity
    have hj (j : ℕ) : ∀ τ ∈ Icc 0 t, Beside (f τ) (g τ) (A₀*q^j + κ*τ) := by
      induction j with
      | zero =>
        intro τ hτ ξ α
        have h₁ := beside_start (hf.adm τ hτ.1) (hg.adm τ hτ.1) ((hf.one τ hτ.1).trans (hg.one τ hτ.1).symm) (hp τ hτ.1) ξ α
        rw [hf.hot τ hτ.1,hg.hot τ hτ.1] at h₁
        refine h₁.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
        rw [pow_zero,mul_one]
        have := mul_nonneg hκ0.le hτ.1
        simp only [A₀]
        linarith
      | succ j ih =>
        intro τ hτ ξ α
        have hA : 0 ≤ A₀*q^j := mul_nonneg hA₀ (pow_nonneg hq0 j)
        have h₁ := beside_step hf hg hb hb0 hb2 n hA hκ0 hκ hstart ih τ hτ ξ α
        refine h₁.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
        have h₂ : 1 - Real.exp (-Λ*τ) ≤ q := by
          have : Real.exp (-Λ*t) ≤ Real.exp (-Λ*τ) := Real.exp_le_exp.mpr (by nlinarith [hτ.2])
          simp only [q]; linarith
        have h₃ := mul_le_mul_of_nonneg_left h₂ hA
        have e : A₀*q^(j+1) = A₀*q^j*q := by ring
        rw [e]
        linarith
    have hl : Tendsto (fun j : ℕ => (A₀*q^j + κ*t)*‖ξ‖^2) atTop (𝓝 ((A₀*0 + κ*t)*‖ξ‖^2)) :=
      (((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul A₀).add_const _).mul_const _
    have := ge_of_tendsto' hl fun j => hj j t ⟨ht,le_rfl⟩ ξ α
    simpa using this
  have hlim : Tendsto (fun n : ℕ => (12*rateMass (leakAt b n)*(1+4*E) + 1/((n:ℝ)+1))*t*‖ξ‖^2) atTop (𝓝 ((12*0*(1+4*E)+0)*t*‖ξ‖^2)) :=
    (((((leak_limit hb hb0 hb2).const_mul 12).mul_const _).add tendsto_one_div_add_atTop_nhds_zero_nat).mul_const _).mul_const _
  have h₀ := ge_of_tendsto' hlim fun n => hfix n (12*rateMass (leakAt b n)*(1+4*E) + 1/((n:ℝ)+1)) (by
    have h₁ : 0 ≤ rateMass (leakAt b n) := ENNReal.toReal_nonneg
    positivity) (by
    have : 0 < 1/((n:ℝ)+1) := by positivity
    linarith)
  have h₁ : |tone (f t) ξ α - tone (g t) ξ α| ≤ 0 := by simpa using h₀
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h₁)

/-- The Fourier transform determines the state. -/
theorem equal_of_tones (hu : Admissible u) (hw : Admissible w) (h1 : mass u = 1) (h2 : mass w = 1)
    (h : ∀ ξ α, tone u ξ α = tone w ξ α) : u =ᵐ[volume] w := by
  let := Kac.densityLaw_prob hu h1
  let := Kac.densityLaw_prob hw h2
  have hc (x : Density) (hx : Admissible x) (hp : IsProbabilityMeasure (densityLaw x)) (ξ : Vel) :
      charFun (densityLaw x) ξ = (tone x ξ 0 : ℂ) + (tone x ξ (-(Real.pi/2)) : ℂ) * Complex.I := by
    have e (α : ℝ) : tone x ξ α = ∫ v, wave ξ α v ∂densityLaw x := (Kac.densityLaw_integral hx.1 hx.2.1 _).symm
    have i (α : ℝ) : Integrable (fun v => wave ξ α v) (densityLaw x) :=
      Integrable.of_bound (wave_cont ξ α).aestronglyMeasurable 1 (ae_of_all _ fun v => wave_le ξ α v)
    rw [e,e,charFun_apply,← integral_complex_ofReal,← integral_complex_ofReal,← integral_mul_const,
      ← integral_add (i 0).ofReal ((i _).ofReal.mul_const _)]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    simp only [wave,add_zero]
    rw [← sub_eq_add_neg,Real.cos_sub_pi_div_two,real_inner_comm,Complex.exp_mul_I]
    push_cast
    rfl
  have hm : densityLaw u = densityLaw w := Measure.ext_of_charFun (funext fun ξ => by
    rw [hc u hu inferInstance,hc w hw inferInstance,h,h])
  have h₁ := (withDensity_eq_iff hu.1.ennreal_ofReal.aemeasurable hw.1.ennreal_ofReal.aemeasurable
    (by
      have := (Kac.densityLaw_prob hu h1).measure_univ
      unfold densityLaw at this
      rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at this
      rw [this]
      exact ENNReal.one_ne_top)).mp hm
  filter_upwards [h₁] with v hv
  exact (ENNReal.ofReal_eq_ofReal_iff (hu.2.1 v) (hw.2.1 v)).mp hv

/-- Maxwell molecules without a cut-off: there is only one solution with a constant momentum and energy. -/
theorem weak_unique (hb : Measurable b) (hb0 : ∀ θ ∈ Ioo 0 Real.pi, 0 ≤ b θ) (hb2 : angularMoment b 2 < ⊤)
    (hf : conservativeWeak (power 0 b) f₀ f) (hg : conservativeWeak (power 0 b) f₀ g) {t : ℝ} (ht : 0 ≤ t) :
    f t =ᵐ[volume] g t := by
  have cf := course_of_weak hf
  have cg := course_of_weak hg
  refine equal_of_tones (cf.adm t ht) (cg.adm t ht) (cf.one t ht) (cg.one t ht) fun ξ α => ?_
  refine tones_agree cf cg hb hb0 hb2 (fun t ht => ((hf.2.2.1 t ht).2.2.1).trans ((hg.2.2.1 t ht).2.2.1).symm) (fun ξ α => ?_) ht ξ α
  have h₁ : f 0 =ᵐ[volume] g 0 := hf.1.trans hg.1.symm
  exact integral_congr_ae (h₁.mono fun v hv => by simp only [hv])

theorem unique_maxwell (h : Steep 0 b) {f₀ : Density} (_h0 : ProbState f₀) : UniqueThrough (noncutoff 0 b f₀) ⊤ :=
  fun _ hf _ hg _ ht => weak_unique h.ang.1 h.ang.2.1 (second_fin h.ang.2.1 h.weak) hf.1 hg.1 ht.1

end Kinetic.NoCut
end
