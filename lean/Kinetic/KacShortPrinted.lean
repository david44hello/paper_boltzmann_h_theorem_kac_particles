module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacShortPrintedTime
public import Kinetic.KacShortPrintedBand
public import Kinetic.KacShortPrintedHolo

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ComplexConjugate ContDiff
namespace Kinetic.Short

/-! ### The statement -/

/-- The change `Δ` of the logarithm in a collision, for the relative velocity `k` and the direction `σ`. -/
def logChange (ρ : Density) (v : Vel) (q : Vel × Direction) : ℝ :=
  ρ (v - (1/2:ℝ) • q.1 + (1/2:ℝ) • (‖q.1‖ • q.2.val)) + ρ (v - (1/2:ℝ) • q.1 - (1/2:ℝ) • (‖q.1‖ • q.2.val)) - ρ v - ρ (v - q.1)

def logIntegrand (γ : ℝ) (b : ℝ → ℝ) (M ρ : Density) (v : Vel) (q : Vel × Direction) : ℝ :=
  ‖q.1‖ ^ γ * max 0 (b (angle q.1 q.2)) * M (v - q.1) * Real.exp (ρ (v - q.1)) * (Real.exp (logChange ρ v q) - 1)

/-- The right side of the equation for the logarithm. -/
def logOperator (γ : ℝ) (b : ℝ → ℝ) (M ρ : Density) (v : Vel) : ℝ :=
  ∫ q, logIntegrand γ b M ρ v q ∂((volume : Measure Vel).prod sphereLaw)

/-- The strip of half width `r` around the real velocities. -/
def strip (r : ℝ) : Set ComplexVel := {z | ‖(WithLp.toLp 2 (fun i => (z i).im) : Vel)‖ < r}

def realPoint (v : Vel) : ComplexVel := WithLp.toLp 2 fun i => (v i : ℂ)

/-- Bounded holomorphic functions in a strip. -/
def InStrip (r : ℝ) (F : ComplexVel → ℂ) : Prop := DifferentiableOn ℂ F (strip r) ∧ ∃ C : ℝ, ∀ z ∈ strip r, ‖F z‖ ≤ C

/-- The supremum norm in the strip is at most `ε`. -/
def StripLe (r : ℝ) (F : ComplexVel → ℂ) (ε : ℝ) : Prop := ∀ z ∈ strip r, ‖F z‖ ≤ ε

/-- Proposition 7.3(a) with its last sentence. -/
def ShortRough : Prop := ∀ (γ : ℝ) (b : ℝ → ℝ) (M ρ₀ : Density), -3 < γ → γ < 0 → Measurable b → (∀ θ ∈ Ioo 0 Real.pi, 0 ≤ b θ) →
  angularMoment b 0 < ⊤ → ExactMaxwellian M → BoundedJet ρ₀ → ∃ T > 0, ∃ ρ : Path, ρ 0 =ᵐ[volume] ρ₀ ∧
    TimeC1 SobolevLe T ρ (fun t => logOperator γ b M (ρ t)) ∧
    (∀ t ∈ Icc 0 T, ∀ v, Integrable (logIntegrand γ b M (ρ t) v) ((volume : Measure Vel).prod sphereLaw)) ∧
    HSolB (power γ b) (fun t v => M v * Real.exp (ρ t v)) T ∧ ∃ K, ∀ t ∈ Icc 0 T, SobolevLe (ρ t) K

/-- Proposition 7.3(b) with its last sentence. -/
def ShortHolomorphic : Prop := ∀ (γ : ℝ) (b : ℝ → ℝ) (M : Density) (κ r₀ : ℝ) (F₀ : ComplexVel → ℂ), -4 < γ → γ < 0 → Measurable b →
  (∀ θ ∈ Ioo 0 Real.pi, 0 ≤ b θ) → 0 ≤ κ → κ < 1 → κ ≤ |γ| → angularMoment b κ < ⊤ → ExactMaxwellian M → 0 < r₀ → InStrip r₀ F₀ →
  (∀ v, (F₀ (realPoint v)).im = 0) → ∃ T > 0, ∃ (F F' : ℝ → ComplexVel → ℂ) (ρ : Path), (∀ z ∈ strip (r₀/4), F 0 z = F₀ z) ∧
    TimeC1 (StripLe (r₀/4)) T F F' ∧ (∀ t ∈ Icc 0 T, InStrip (r₀/4) (F t) ∧ InStrip (r₀/4) (F' t)) ∧
    (∀ t ∈ Icc 0 T, ∀ v, F t (realPoint v) = (ρ t v : ℂ) ∧ F' t (realPoint v) = (logOperator γ b M (ρ t) v : ℂ) ∧
      Integrable (logIntegrand γ b M (ρ t) v) ((volume : Measure Vel).prod sphereLaw)) ∧
    (∀ n : ℕ, ∃ C, ∀ t ∈ Icc 0 T, ContDiff ℝ n (ρ t) ∧ ∀ v, ‖iteratedFDeriv ℝ n (ρ t) v‖ ≤ C) ∧
    HSolB (power γ b) (fun t v => M v * Real.exp (ρ t v)) T ∧ ∃ K, ∀ t ∈ Icc 0 T, SobolevLe (ρ t) K

/-- Proposition 7.3. -/
def propShort : Prop := ShortRough ∧ ShortHolomorphic

/-! ### The operator on the real velocities -/

variable {G : Gas} {K T W κ κ₁ : ℝ} {ρ : Density} {f : ComplexVel → ℂ}

theorem log_point (hf : ∀ x : Vel, f (up x) = (ρ x : ℂ)) (v : Vel) (q : Vel × Direction) :
    (G.rate q : ℂ) * G.bulk (up v + up (-q.1)) * net f (up v) q = ((logIntegrand G.γ G.b G.M ρ v q : ℝ) : ℂ) := by
  have hj : jump ρ (((1/2:ℝ) • (v + (v - q.1)),q.1),q.2) = logChange ρ v q := by
    unfold jump pairTest logChange
    simp only
    have e₁ : (1/2:ℝ) • (v + (v - q.1)) = v - (1/2:ℝ) • q.1 := by module
    have e₂ : v - (1/2:ℝ) • q.1 + (1/2:ℝ) • q.1 = v := by module
    have e₃ : v - (1/2:ℝ) • q.1 - (1/2:ℝ) • q.1 = v - q.1 := by module
    rw [e₁,e₂,e₃]; ring
  unfold net
  rw [real_gap hf,hj,← up_add,G.bulk_up,hf,← sub_eq_add_neg]
  unfold logIntegrand
  change ((‖q.1‖ ^ G.γ * max 0 (G.b (angle q.1 q.2)) : ℝ) : ℂ) * _ * _ = _
  push_cast
  ring

/-- The complex operator on the real velocities. -/
theorem log_operator (hl : Load G W (tilt κ₁ κ)) (h0 : 0 ≤ κ) (h1 : κ ≤ κ₁) (h2 : κ₁ ≤ 1) (hR : Round K ρ) (hm : Measurable f)
    (hf : ∀ x : Vel, f (up x) = (ρ x : ℂ)) (v : Vel) :
    G.N f (up v) = (logOperator G.γ G.b G.M ρ v : ℂ) ∧ Integrable (logIntegrand G.γ G.b G.M ρ v) ((volume : Measure Vel).prod sphereLaw) := by
  have hnear : Near K f (up v) := fun y => by rw [← up_add,hf,Complex.norm_real]; exact hR.bdd _
  have hint := (N_int hl hm (E := 1) (z := up v) (by rw [im_up]; simp) hnear zero_le_one (ae_of_all _ (round_gap hR hf h0 h1 h2 v))).1
  simp_rw [log_point hf] at hint
  refine ⟨?_,by simpa using hint.re⟩
  unfold Gas.N logOperator
  simp_rw [log_point hf]
  exact integral_ofReal

theorem time_pick {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) (c : ℝ) (hc : 0 < c) : ∃ δ > 0, ∀ x : ℝ, |x| < δ → |x| ≤ 1/C ∧ c*(C*|x|) ≤ ε := by
  refine ⟨min (1/C) (ε/(c*C)),lt_min (by positivity) (by positivity),fun x hx => ⟨(hx.trans_le (min_le_left _ _)).le,?_⟩⟩
  have := (hx.trans_le (min_le_right _ _)).le
  rw [le_div_iff₀ (by positivity)] at this
  linarith

/-! ### Part (a) -/

theorem short_rough : ShortRough := by
  intro γ b M ρ₀ h3 hγ hbm hbp ha ⟨m,hm,u,θ,hθ,hM⟩ hj
  subst hM
  let G : Gas := ⟨m,u,θ,γ,b,hm,hθ,hbm⟩
  obtain ⟨L,f,hR,hf⟩ := round_version hj
  have hLc : Continuous f := by
    refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal L) fun v w => ?_).continuous
    rw [Real.coe_toNNReal _ hR.nn,Real.dist_eq,dist_eq_norm]
    have := hR.lip w (v-w)
    rwa [add_sub_cancel] at this
  let r₀ (z : ComplexVel) : ℂ := (f (re z) : ℂ)
  have hr₀ (v) : r₀ (up v) = (f v : ℂ) := by simp only [r₀,re_up]
  obtain ⟨T,K,r,hs⟩ := first_case G hbp h3 hγ.le ha (r₀ := r₀) (L := L)
    (Complex.continuous_ofReal.comp (hLc.comp re_cont)).measurable
    (fun x => by rw [hr₀,Complex.norm_real]; exact hR.bdd x) (fun x => by rw [hr₀,Complex.conj_ofReal])
    ⟨fun x k => by rw [hr₀,hr₀,← Complex.ofReal_sub,Complex.norm_real]; exact hR.lip x k,fun x k => by
      rw [hr₀,hr₀,hr₀]
      have e : (f (x+k) : ℂ) + (f (x-k) : ℂ) - 2 * (f x : ℂ) = ((f (x+k) + f (x-k) - 2 * f x : ℝ) : ℂ) := by push_cast; ring
      rw [e,Complex.norm_real]
      exact hR.bend x k⟩
  obtain ⟨W,hW⟩ := load_tilt G hbp (κ₁ := 0) (κ := 0) le_rfl le_rfl zero_le_one (show -3 < γ+0 by linarith) (show γ+0 ≤ 0 by linarith) ha
  obtain ⟨W',hW'⟩ := load_tilt G.warm hbp (κ₁ := 0) (κ := 0) le_rfl le_rfl zero_le_one (show -3 < γ+0 by linarith) (show γ+0 ≤ 0 by linarith) ha
  have hT := hs.pos
  obtain ⟨ρ,g,hcont,hRd,hgm,hgb,heq,hreal,hgN⟩ := solved_field hs
  obtain ⟨C,hC,hN,hd⟩ := solved_derivative hs hW hW'
  have hop (t) (ht : t ∈ Icc 0 T) (v) := log_operator hW le_rfl le_rfl zero_le_one (hRd t) (slice_vel hs.meas t) (fun x => hreal t ht x) v
  refine ⟨T,hT,ρ,?_,fun t ht => ⟨⟨_,round_sobolev (hRd t)⟩,⟨_,round_sobolev (flat_round (hN t ht) fun x => (hop t ht x).1)⟩,fun ε hε => ?_⟩,
    fun t ht v => (hop t ht v).2,solved_hsol hbp le_rfl le_rfl zero_le_one hW hT hs.meas hcont hRd hgm hgb heq hreal hgN,_,fun t _ => round_sobolev (hRd t)⟩
  · filter_upwards [hf] with v hv
    have := heq v 0 ⟨le_rfl,hT.le⟩
    rw [intervalIntegral.integral_same,add_zero,hr₀,Complex.ofReal_re] at this
    rw [this,hv]
  · obtain ⟨δ,hδ,hpick⟩ := time_pick hC hε 20 (by norm_num)
    refine ⟨δ,hδ,fun s hs' hst => ?_⟩
    obtain ⟨p₁,p₂⟩ := hpick _ hst
    obtain ⟨d₁,d₂⟩ := hd t ht s hs' p₁
    have mono {u : Density} {a a' : ℝ} (h : SobolevLe u a) (haa : a ≤ a') : SobolevLe u a' := by
      obtain ⟨p,A,hj,hb⟩ := h
      exact ⟨p,A,hj,hb.mono fun v hv => hv.trans haa⟩
    constructor
    · refine mono (round_sobolev (flat_round (u := ρ s - ρ t - (s-t) • logOperator γ b (maxwellian m u θ) (ρ t)) d₂ fun x => ?_)) ?_
      · rw [hreal s hs' x,hreal t ht x,(hop t ht x).1]
        simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
        push_cast; rfl
      · have := mul_le_mul_of_nonneg_right p₂ (abs_nonneg (s-t))
        calc _ = 20*(C*|s-t|)*|s-t| := by ring
          _ ≤ _ := this
    · refine mono (round_sobolev (flat_round (u := logOperator γ b (maxwellian m u θ) (ρ s) - logOperator γ b (maxwellian m u θ) (ρ t)) d₁ fun x => ?_)) p₂
      rw [(hop s hs' x).1,(hop t ht x).1]
      simp only [Pi.sub_apply]
      push_cast; rfl

/-! ### Part (b) -/

/-- A holomorphic function that is real on the real velocities is symmetric. -/
theorem strip_symmetric {r : ℝ} {F : ComplexVel → ℂ} (hF : DifferentiableOn ℂ F (tube r)) (hv : ∀ v, (F (up v)).im = 0) {z : ComplexVel}
    (hz : z ∈ tube r) : F (bar z) = conj (F z) := by
  have hz' : ‖im z‖ < r := hz
  have hr : 0 < r := (norm_nonneg _).trans_lt hz'
  have hopen : IsOpen (tube r) := isOpen_lt im_cont.norm continuous_const
  let x := re z
  let y := im z
  have hzxy : z = up x + Complex.I • up y := by ext i; simp [x,y,up,re,im]; exact (Complex.re_add_im (z i)).symm.trans (by ring)
  let D : Set ℂ := {s | abs s.im * ‖y‖ < r}
  have hDo : IsOpen D := isOpen_lt (by fun_prop) continuous_const
  have hDc : Convex ℝ D := by
    intro a ha b hb α β hα hβ hαβ
    change |(α • a + β • b).im| * ‖y‖ < r
    have h₁ : |(α • a + β • b).im| ≤ α*|a.im| + β*|b.im| := by
      simp only [Complex.add_im,Complex.real_smul,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul,abs_of_nonneg hα,abs_of_nonneg hβ]
    have h₂ := mul_le_mul_of_nonneg_right h₁ (norm_nonneg y)
    have ha' : |a.im| * ‖y‖ < r := ha
    have hb' : |b.im| * ‖y‖ < r := hb
    refine lt_of_le_of_lt h₂ ?_
    rcases hα.eq_or_lt with h | h
    · rw [← h] at hαβ ⊢
      rw [zero_add] at hαβ
      rw [hαβ]; linarith
    · have := mul_lt_mul_of_pos_left ha' h
      have := mul_le_mul_of_nonneg_left hb'.le hβ
      calc (α*|a.im| + β*|b.im|)*‖y‖ = α*(|a.im| * ‖y‖) + β*(|b.im| * ‖y‖) := by ring
        _ < α*r + β*r := by linarith
        _ = r := by rw [← add_mul,hαβ,one_mul]
  have hin {s : ℂ} (hs : s ∈ D) : up x + s • up y ∈ tube r := by
    change ‖im (up x + s • up y)‖ < r
    rw [im_slice,im_up,zero_add,norm_smul]; exact hs
  have hconj {s : ℂ} (hs : s ∈ D) : conj s ∈ D := by
    change |(conj s).im| * ‖y‖ < r
    rw [Complex.conj_im,abs_neg]; exact hs
  let φ (s : ℂ) : ℂ := F (up x + s • up y)
  have hφ : ∀ s ∈ D, DifferentiableAt ℂ φ s := fun s hs => by
    have a : DifferentiableAt ℂ (fun s : ℂ => up x + s • up y) s := (differentiableAt_id.smul_const _).const_add _
    exact DifferentiableAt.comp s (hF.differentiableAt (hopen.mem_nhds (hin hs))) a
  let ψ : ℂ → ℂ := conj ∘ φ ∘ conj
  have hψ : ∀ s ∈ D, DifferentiableAt ℂ ψ s := fun s hs => by
    have := (hφ _ (hconj hs)).conj_conj
    rwa [Complex.conj_conj] at this
  have aφ : AnalyticOnNhd ℂ φ D := DifferentiableOn.analyticOnNhd (fun s hs => (hφ s hs).differentiableWithinAt) hDo
  have aψ : AnalyticOnNhd ℂ ψ D := DifferentiableOn.analyticOnNhd (fun s hs => (hψ s hs).differentiableWithinAt) hDo
  have h0 : (0:ℂ) ∈ D := by change |(0:ℂ).im| * ‖y‖ < r; simpa using hr
  have hreal (t : ℝ) : φ (t : ℂ) = ψ (t : ℂ) := by
    simp only [ψ,φ,Function.comp_apply,Complex.conj_ofReal]
    rw [← up_smul,← up_add]
    exact (Complex.conj_eq_iff_im.mpr (hv _)).symm
  have hfreq : ∃ᶠ s in 𝓝[≠] (0:ℂ), φ s = ψ s := by
    have ht : Tendsto (fun n : ℕ => ((1/((n:ℝ)+1) : ℝ) : ℂ)) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun n => Complex.ofReal_ne_zero.mpr (by positivity)⟩
      have := (Complex.continuous_ofReal.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      rwa [Complex.ofReal_zero] at this
    exact ht.frequently (Frequently.of_forall fun n => hreal _)
  have heq := aφ.eqOn_of_preconnected_of_frequently_eq aψ hDc.isPreconnected h0 hfreq
  have hI : Complex.I ∈ D := by change |Complex.I.im| * ‖y‖ < r; simpa using hz'
  have h₁ := heq hI
  simp only [ψ,φ,Function.comp_apply] at h₁
  have hb : bar z = up x + (conj Complex.I) • up y := by
    rw [hzxy]; ext i; simp [bar,up]
  rw [hb,hzxy] at *
  have h₂ := congrArg conj h₁
  rw [Complex.conj_conj] at h₂
  exact h₂.symm

theorem short_holomorphic : ShortHolomorphic := by
  intro γ b M κ R F₀ h4 hγ hbm hbp h0 h1 h2 ha ⟨m,hm,u,θ,hθ,hM⟩ hR ⟨hF,L,hL⟩ hreal₀
  subst hM
  let G : Gas := ⟨m,u,θ,γ,b,hm,hθ,hbm⟩
  have hF' : DifferentiableOn ℂ F₀ (tube R) := hF
  have hL' : ∀ z ∈ tube R, ‖F₀ z‖ ≤ L := hL
  have hv' : ∀ v, (F₀ (up v)).im = 0 := hreal₀
  rw [abs_of_neg hγ] at h2
  let x := max 0 (-γ-3)
  have hx0 : 0 ≤ x := le_max_left _ _
  have hx1 : x < 1 := max_lt one_pos (by linarith)
  have hx2 : -γ-3 ≤ x := le_max_right _ _
  let κ₁ := max κ ((1+x)/2)
  have k₁ : κ ≤ κ₁ := le_max_left _ _
  have k₂ : κ₁ < 1 := max_lt h1 (by linarith)
  have k₃ : (1+x)/2 ≤ κ₁ := le_max_right _ _
  have g₃ : -3 < γ + κ₁ := by linarith
  have g₄ : γ + κ ≤ 0 := by linarith
  have hopen : IsOpen (tube R) := isOpen_lt im_cont.norm continuous_const
  classical
  let r₀ : ComplexVel → ℂ := (tube R).piecewise F₀ 0
  have hin {z : ComplexVel} (hz : z ∈ tube R) : r₀ z = F₀ z := piecewise_eq_of_mem _ _ _ hz
  have hbar {z : ComplexVel} (hz : z ∈ tube R) : bar z ∈ tube R := by
    change ‖im (bar z)‖ < R
    rw [im_bar,norm_neg]; exact hz
  have hsl : Sliced R r₀ := by
    intro z hz e
    obtain ⟨δ,hδ,_,_,hl⟩ := Wide.line_room hz e
    have hev : (fun s : ℂ => r₀ (z + s • up e)) =ᶠ[𝓝 0] fun s => F₀ (z + s • up e) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)] with s hs
      exact hin (hl s hs).1
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
    have a : DifferentiableAt ℂ (fun s : ℂ => z + s • up e) 0 := (differentiableAt_id.smul_const _).const_add _
    have b : DifferentiableAt ℂ F₀ ((fun s : ℂ => z + s • up e) 0) := by
      simp only [zero_smul,add_zero]
      exact hF'.differentiableAt (hopen.mem_nhds hz)
    exact DifferentiableAt.comp 0 b a
  obtain ⟨T,K,r,hs⟩ := Wide.band_solution G hbp h0 k₁ k₂ g₃ g₄ ha hR (r₀ := r₀) (L := L)
    (hF'.continuousOn.measurable_piecewise continuousOn_const hopen.measurableSet)
    (fun z hz => by rw [hin hz]; exact hL' z hz)
    (fun z hz => by rw [hin hz,hin (hbar hz)]; exact strip_symmetric hF' hv' hz) hsl
  have hT := hs.pos
  obtain ⟨W,hW⟩ := load_tilt G hbp h0 k₁ k₂.le g₃ g₄ ha
  obtain ⟨W',hW'⟩ := load_tilt G.warm hbp h0 k₁ k₂.le g₃ g₄ ha
  obtain ⟨C,hC0,hCb,hCd⟩ := hs.derivative hR hW h0 k₁ k₂.le
  have hR2 : 0 < R/2 := by positivity
  have q₂ {z : ComplexVel} (hz : z ∈ tube (R/4)) : z ∈ tube (R/2) := Wide.tube_mono hz (by linarith)
  have hK : 0 ≤ K := (norm_nonneg _).trans (hs.bdd 0 ⟨le_rfl,hT.le⟩ _ (tube_axis hR2 0))
  -- the real part as a solution in the earlier sense
  let K' := max (max K C) (max (4*K/(R/2)) (128*K/(R/2)^2))
  have b₁ : K ≤ K' := (le_max_left _ _).trans (le_max_left _ _)
  have b₂ : C ≤ K' := (le_max_right _ _).trans (le_max_left _ _)
  have b₃ : 4*K/(R/2) ≤ K' := (le_max_left _ _).trans (le_max_right _ _)
  have b₄ : 128*K/(R/2)^2 ≤ K' := (le_max_right _ _).trans (le_max_right _ _)
  have hsol : Solved G T K' r₀ r := by
    refine ⟨hT,hs.meas,fun t ht v => (hs.bdd t ht _ (tube_axis hR2 v)).trans b₁,fun t ht v => ?_,fun t ht => ?_,
      fun t ht v => (hCb t ⟨ht.1.le,ht.2.le⟩ _ (tube_axis (by positivity) v)).trans b₂,fun t ht v => hs.eq t ht _ (tube_axis hR2 v)⟩
    · have := hs.sym t ht (up v) (tube_axis hR2 v)
      rw [bar_up] at this
      exact this.symm
    · have h := (hs.slice t ht).tame hR2 (hs.bdd t ht)
      exact ⟨fun v k => (h.first v k).trans (mul_le_mul_of_nonneg_right b₃ (norm_nonneg _)),
        fun v k => (h.second v k).trans (mul_le_mul_of_nonneg_right b₄ (sq_nonneg _))⟩
  obtain ⟨ρ,g,hcont,hRd,hgm,hgb,heq,hreal,hgN⟩ := solved_field hsol
  have hop (t) (ht : t ∈ Icc 0 T) (v) := log_operator hW h0 k₁ k₂.le (hRd t) (slice_vel hs.meas t) (fun x => hreal t ht x) v
  refine ⟨T,hT,fun t z => r (t,z),fun t => G.N fun z => r (t,z),ρ,fun z hz => ?_,fun t ht => ⟨⟨K,fun z hz => hs.bdd t ht z (q₂ hz)⟩,
    ⟨C,hCb t ht⟩,fun ε hε => ?_⟩,fun t ht => ⟨⟨?_,K,fun z hz => hs.bdd t ht z (q₂ hz)⟩,?_,C,hCb t ht⟩,
    fun t ht v => ⟨hreal t ht v,(hop t ht v).1,(hop t ht v).2⟩,fun n => ?_,
    solved_hsol hbp h0 k₁ k₂.le hW hT hs.meas hcont hRd hgm hgb heq hreal hgN,_,fun t _ => round_sobolev (hRd t)⟩
  · have := hs.eq 0 ⟨le_rfl,hT.le⟩ z (q₂ hz)
    rw [Ioc_self,setIntegral_empty,add_zero,hin (Wide.tube_mono (hz : z ∈ tube (R/4)) (by linarith))] at this
    exact this
  · obtain ⟨δ,hδ,hpick⟩ := time_pick (C := C+1) (by positivity) hε 1 one_pos
    refine ⟨δ,hδ,fun s hs' hst => ?_⟩
    have p := (hpick _ hst).2
    rw [one_mul] at p
    have hn := abs_nonneg (s-t)
    constructor
    · intro z hz
      have := (hCd t ht s hs' z hz).2
      have e : ((fun z => r (s,z)) - (fun z => r (t,z)) - (s-t) • (G.N fun z => r (t,z))) z =
          r (s,z) - r (t,z) - ((s-t : ℝ) : ℂ) * G.N (fun z => r (t,z)) z := by
        simp only [Pi.sub_apply,Pi.smul_apply,Complex.real_smul]
      rw [e]
      refine this.trans ?_
      have h₁ := mul_le_mul_of_nonneg_right p hn
      nlinarith [sq_nonneg |s-t|]
    · intro z hz
      refine ((hCd t ht s hs' z hz).1).trans (le_trans ?_ p)
      nlinarith
  · exact (Wide.Sliced_holo (hs.slice t ht) (hs.bdd t ht)).mono fun z hz => q₂ hz
  · have hN := Wide.N_slice (R := R) G hW' h0 k₁ k₂.le (by linarith : R/2 ≤ R) (slice_vel hs.meas t) (hs.slice t ht) (hs.bdd t ht)
    exact Wide.Sliced_holo (hN.mono (by linarith : R/4 ≤ R/2)) (hCb t ht)
  · obtain ⟨C',hC'⟩ := Wide.real_smooth n (R/2) K hR2
    refine ⟨‖Complex.reCLM‖*C',fun t ht => ?_⟩
    obtain ⟨s₁,s₂⟩ := hC' _ (hs.slice t ht) (hs.bdd t ht)
    have e : ρ t = Complex.reCLM ∘ fun v : Vel => r (t,up v) := funext fun v => by
      simp only [Function.comp_apply,Complex.reCLM_apply,hreal t ht v,Complex.ofReal_re]
    rw [e]
    refine ⟨Complex.reCLM.contDiff.comp s₁,fun v => ?_⟩
    exact (ContinuousLinearMap.norm_iteratedFDeriv_comp_left Complex.reCLM (s₁.contDiffAt (x := v)) le_rfl).trans
      (mul_le_mul_of_nonneg_left (s₂ v) (norm_nonneg _))

/-- Proposition 7.3, both parts and the last sentence. -/
theorem prop_short : propShort := ⟨short_rough,short_holomorphic⟩

end Kinetic.Short
end
