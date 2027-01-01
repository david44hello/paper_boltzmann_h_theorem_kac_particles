module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacShortPrintedStrip

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ComplexConjugate
namespace Kinetic.Short.Wide

/-- A solution of the integrated equation in half of the strip of the initial state. -/
structure Band (G : Gas) (T K R : ℝ) (r₀ : ComplexVel → ℂ) (r : ℝ × ComplexVel → ℂ) : Prop where
  pos : 0 < T
  meas : Measurable r
  bdd : ∀ t ∈ Icc 0 T, ∀ z ∈ tube (R/2), ‖r (t,z)‖ ≤ K
  sym : ∀ t ∈ Icc 0 T, ∀ z ∈ tube (R/2), r (t,bar z) = conj (r (t,z))
  slice : ∀ t ∈ Icc 0 T, Sliced (R/2) fun z => r (t,z)
  eq : ∀ t ∈ Icc 0 T, ∀ z ∈ tube (R/2), r (t,z) = r₀ z + ∫ τ in Ioc 0 t, G.N (fun z => r (τ,z)) z

/-- The solution in a strip of half the width. -/
theorem band_solution (G : Gas) (hp : ∀ θ ∈ Ioo 0 Real.pi, 0 ≤ G.b θ) {κ κ₁ R L : ℝ} (h0 : 0 ≤ κ) (h1 : κ ≤ κ₁) (h2 : κ₁ < 1)
    (h3 : -3 < G.γ + κ₁) (h4 : G.γ + κ ≤ 0) (ha : angularMoment G.b κ < ⊤) (hR : 0 < R)
    {r₀ : ComplexVel → ℂ} (hm : Measurable r₀) (hb : ∀ z ∈ tube R, ‖r₀ z‖ ≤ L) (hsym : ∀ z ∈ tube R, r₀ (bar z) = conj (r₀ z))
    (hs : Sliced R r₀) : ∃ T K r, Band G T K R r₀ r := by
  have hL : 0 ≤ L := (norm_nonneg _).trans (hb _ (tube_axis hR 0))
  let K := L+1
  have hK : 0 ≤ K := by positivity
  have hκ₁ : 0 ≤ κ₁ := h0.trans h1
  obtain ⟨W,hW⟩ := load_tilt G hp h0 h1 h2.le h3 h4 ha
  obtain ⟨W',hW'⟩ := load_tilt G.warm hp h0 h1 h2.le h3 h4 ha
  have hW0 := hW.w0
  let E := Real.exp (R^2/(2*G.θ))
  have hE : 0 ≤ E := (Real.exp_pos _).le
  let S := 2*max 1 R*(R/2)^(-κ₁)/(1-κ₁)
  have hS : 0 ≤ S := div_nonneg (by positivity) (by linarith)
  let A₁ := E*(Real.exp (5*K)*K)*W*S
  let A₂ := E*(Real.exp (13*K)*(K+1))*W*S
  have hA₁ : 0 ≤ A₁ := by positivity
  have hA₂ : 0 ≤ A₂ := by positivity
  let T := 1/(1+A₁+2*A₂)
  have hT : 0 < T := by positivity
  have hTD : T*(1+A₁+2*A₂) = 1 := by simp only [T]; field_simp
  have hTn : 0 ≤ T := hT.le
  have t₁ : A₁*T ≤ 1 := by nlinarith [mul_nonneg hTn hA₂]
  have t₂ : A₂*T ≤ 1/2 := by nlinarith [mul_nonneg hTn hA₁]
  have hradle {t : ℝ} (ht : t ∈ Icc 0 T) : rad R T t ≤ R := by
    have := rad_anti hR hT ht.1
    simpa [rad] using this
  have hradpos {t : ℝ} (ht : t ∈ Icc 0 T) : 0 < rad R T t := lt_of_lt_of_le (by positivity) (rad_half hR hT ht.2)
  have hsub {t : ℝ} (ht : t ∈ Icc 0 T) : tube (rad R T t) ⊆ tube R := fun z (hz : ‖im z‖ < _) => lt_of_lt_of_le hz (hradle ht)
  let V (t : ℝ) : Set ComplexVel := tube (rad R T t)
  let c (τ : ℝ) (z : ComplexVel) : ℝ := cost R κ₁ (rad R T τ-‖im z‖)
  have hF : Frame G T K E W (S*T) (tilt κ₁ κ) V (fun t => Sliced (rad R T t)) c := by
    refine ⟨hW,fun t _ z hz v => tube_shift hz v,fun s _ t _ hst z (hz : ‖im z‖ < _) => lt_of_lt_of_le hz (rad_anti hR hT hst),?_,
      fun t ht z hz => ?_,fun t _ z hz => ?_,fun t _ z hz τ hτ => ?_,fun t ht z hz => (cost_time hR hT ht hκ₁ h2 hz).1,
      fun t ht z hz => (cost_time hR hT ht hκ₁ h2 hz).2,?_,?_,?_,?_,?_⟩
    · have hr : Continuous (fun p : ℝ × ComplexVel => rad R T p.1) := by unfold rad; fun_prop
      exact (measurableSet_Icc.preimage measurable_fst).inter
        (isOpen_lt ((im_cont.comp continuous_snd).norm) hr).measurableSet
    · have hz' : ‖im z‖ < R := hsub ht hz
      refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ (by have := G.hθ; positivity))
      nlinarith [norm_nonneg (im z)]
    · change ‖im (bar z)‖ < _
      rw [im_bar,norm_neg]; exact hz
    · have h₁ := rad_anti hR hT hτ.2.le
      have h₂ : ‖im z‖ < rad R T t := hz
      exact cost_nn _ _ (by linarith)
    · intro t ht τ hτ f hf hfb z hz q
      have hτ' : τ ∈ Icc 0 T := ⟨hτ.1.le,hτ.2.le.trans ht.2⟩
      exact gap_bound hf hfb (lt_of_lt_of_le hz (rad_anti hR hT hτ.2.le)) h0 h1 h2.le (hradle hτ') q
    · intro t ht τ hτ f h hf hh δ hd z hz q
      have hτ' : τ ∈ Icc 0 T := ⟨hτ.1.le,hτ.2.le.trans ht.2⟩
      exact gap_bound (hf.sub hh) hd (lt_of_lt_of_le hz (rad_anti hR hT hτ.2.le)) h0 h1 h2.le (hradle hτ') q
    · calc _ = A₁*T := by simp only [A₁]; ring
        _ ≤ 1 := t₁
    · calc _ = A₂*T := by simp only [A₂]; ring
        _ ≤ 1/2 := t₂
    · intro u r hu ⟨ε,hε,hn⟩ t ht
      exact sliced_limit (fun n => (hu n).more t ht) hε fun n z hz => hn n (t,z) ⟨ht,hz⟩
  obtain ⟨r,hG,he⟩ := frame_solution hF (K₀ := L) (r₀ := r₀) le_rfl hE hm (fun t ht z hz => hb z (hsub ht hz))
    (fun t ht z hz => hsym z (hsub ht hz)) (fun t ht => hs.mono (hradle ht)) (by
      intro r hG t ht z hz e
      have hσ : 0 < rad R T t-‖im z‖ := sub_pos.mpr hz
      obtain ⟨δ,hδ,_,_,hr⟩ := line_room hz e
      have hev : (fun s : ℂ => step G T V r₀ r (t,z + s • up e)) =ᶠ[𝓝 0]
          fun s => r₀ (z + s • up e) + ∫ τ in Ioo 0 t, G.N (fun z => r (τ,z)) (z + s • up e) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)] with s hs'
        rw [← integral_Ioc_eq_integral_Ioo]
        exact if_pos ⟨ht,(hr s hs').1⟩
      refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
      refine (hs z (hsub ht hz) e).add (holo_integral (μ := volume.restrict (Ioo 0 t)) (H := fun s τ => G.N (fun z => r (τ,z)) (z + s • up e))
        (b := fun _ => E*(Real.exp (5*K)*K)*W*cost R κ₁ ((rad R T t-‖im z‖)/2)) hδ (fun s _ => (N_time G hG.meas _).aestronglyMeasurable)
        (integrableOn_const (by simp)) ?_ ?_)
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ s hs'
        obtain ⟨hin,hroom⟩ := hr s hs'
        refine (frame_N hF hG ht hτ hin).trans (mul_le_mul_of_nonneg_left (cost_anti hκ₁ (by positivity) ?_) (by positivity))
        have := rad_anti hR hT hτ.2.le
        linarith
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ s hs'
        have hτ' : τ ∈ Icc 0 T := ⟨hτ.1.le,hτ.2.le.trans ht.2⟩
        have hN := N_slice G hW' h0 h1 h2.le (hradle hτ') (hG.meas.comp measurable_prodMk_left) (hG.more τ hτ') (hG.bdd τ hτ')
        exact (hN.at (lt_of_lt_of_le (hr s hs').1 (rad_anti hR hT hτ.2.le))).differentiableWithinAt)
  have hhalf {t : ℝ} (ht : t ∈ Icc 0 T) : tube (R/2) ⊆ V t := fun z (hz : ‖im z‖ < _) => lt_of_lt_of_le hz (rad_half hR hT ht.2)
  exact ⟨T,K,r,hT,hG.meas,fun t ht z hz => hG.bdd t ht z (hhalf ht hz),fun t ht z hz => hG.sym t ht z (hhalf ht hz),
    fun t ht => (hG.more t ht).mono (rad_half hR hT ht.2),fun t ht z hz => he t ht z (hhalf ht hz)⟩

/-! ### Regularity in the time -/

section
variable {G : Gas} {T K R W κ κ₁ : ℝ} {r₀ : ComplexVel → ℂ} {r : ℝ × ComplexVel → ℂ}

/-- The collision operator at the times of the solution: a bound and continuity in the smaller strips. -/
theorem Band.rate (h : Band G T K R r₀ r) (hR : 0 < R) (hl : Load G W (tilt κ₁ κ)) (h0 : 0 ≤ κ) (h1 : κ ≤ κ₁) (h2 : κ₁ ≤ 1) :
    ∃ C, 0 ≤ C ∧ (∀ t ∈ Icc 0 T, ∀ z ∈ tube (3*R/8), ‖G.N (fun z => r (t,z)) z‖ ≤ C) ∧
      ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ∀ δ, (∀ z ∈ tube (3*R/8), ‖r (t,z) - r (s,z)‖ ≤ δ) → ∀ z ∈ tube (R/4),
        ‖G.N (fun z => r (t,z)) z - G.N (fun z => r (s,z)) z‖ ≤ C*δ := by
  have hK : 0 ≤ K := (norm_nonneg _).trans (h.bdd 0 ⟨le_rfl,h.pos.le⟩ _ (tube_axis (by positivity) 0))
  have hW := hl.w0
  have hκ₁ := h0.trans h1
  let E := Real.exp (R^2/(2*G.θ))
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hE {z : ComplexVel} (hz : ‖im z‖ < R) : Real.exp (‖im z‖^2/(2*G.θ)) ≤ E :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz.le 2) (by have := G.hθ; positivity))
  let c := cost R κ₁ (R/8)
  have hc : 0 ≤ c := cost_nn _ _ (by positivity)
  let C := max (E*(Real.exp (5*K)*K*c)*W) (E*(Real.exp (13*K)*(K+1)*c)*W)
  refine ⟨C,le_max_of_le_left (by positivity),fun t ht z hz => ?_,fun s hs t ht δ hδ z hz => ?_⟩
  · have hz8 : ‖im z‖ < 3*R/8 := hz
    have hz2 : z ∈ tube (R/2) := by change ‖im z‖ < R/2; linarith
    have hg (q) := gap_bound (h.slice t ht) (h.bdd t ht) hz2 h0 h1 h2 (by linarith : R/2 ≤ R) q
    have hcost : cost R κ₁ (R/2-‖im z‖) ≤ c := cost_anti hκ₁ (by positivity) (by linarith)
    refine (N_int hl (h.meas.comp measurable_prodMk_left) (hE (by linarith)) (fun v => h.bdd t ht _ (tube_shift hz2 v)) hc
      (ae_of_all _ fun q => (hg q).trans ?_)).2.trans (le_max_left _ _)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcost (tilt_nn _ _ _)) hK
  · have hz4 : ‖im z‖ < R/4 := hz
    have hz8 : z ∈ tube (3*R/8) := by change ‖im z‖ < 3*R/8; linarith
    have hz2 : z ∈ tube (R/2) := by change ‖im z‖ < R/2; linarith
    have hsub : tube (3*R/8) ⊆ tube (R/2) := fun w (hw : ‖im w‖ < _) => by change ‖im w‖ < R/2; linarith
    have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hδ z hz8)
    have hcost₁ : cost R κ₁ (R/2-‖im z‖) ≤ c := cost_anti hκ₁ (by positivity) (by linarith)
    have hcost₂ : cost R κ₁ (3*R/8-‖im z‖) ≤ c := cost_anti hκ₁ (by positivity) (by linarith)
    have hg (t : ℝ) (ht : t ∈ Icc 0 T) (q) : ‖gap (fun z => r (t,z)) z q‖ ≤ K*(c*tilt κ₁ κ q) :=
      (gap_bound (h.slice t ht) (h.bdd t ht) hz2 h0 h1 h2 (by linarith : R/2 ≤ R) q).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcost₁ (tilt_nn _ _ _)) hK)
    have hd (q) : ‖gap (fun z => r (t,z) - r (s,z)) z q‖ ≤ δ*(c*tilt κ₁ κ q) :=
      (gap_bound (((h.slice t ht).sub (h.slice s hs)).mono (by linarith : 3*R/8 ≤ R/2)) hδ hz8 h0 h1 h2 (by linarith : 3*R/8 ≤ R) q).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcost₂ (tilt_nn _ _ _)) hδ0)
    have := N_diff hl (h.meas.comp measurable_prodMk_left) (h.meas.comp measurable_prodMk_left) (hE (by linarith))
      (fun v => h.bdd t ht _ (tube_shift hz2 v)) (fun v => h.bdd s hs _ (tube_shift hz2 v)) (fun v => hδ _ (tube_shift hz8 v)) hc
      (ae_of_all _ (hg t ht)) (ae_of_all _ (hg s hs)) (ae_of_all _ hd)
    refine this.trans ((le_of_eq ?_).trans (mul_le_mul_of_nonneg_right (le_max_right (E*(Real.exp (5*K)*K*c)*W) _) hδ0))
    ring

theorem Band.int (h : Band G T K R r₀ r) {C : ℝ} {z : ComplexVel} (hb : ∀ t ∈ Icc 0 T, ‖G.N (fun z => r (t,z)) z‖ ≤ C) {s t : ℝ}
    (hs : 0 ≤ s) (ht : t ≤ T) : IntegrableOn (fun τ => G.N (fun z => r (τ,z)) z) (Ioc s t) :=
  Measure.integrableOn_of_bounded (M := C) (by simp) (N_time G h.meas z).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioc).mono fun τ hτ => hb τ ⟨hs.trans hτ.1.le,hτ.2.trans ht⟩)

theorem Band.diff (h : Band G T K R r₀ r) {C : ℝ} {z : ComplexVel} (hz : z ∈ tube (R/2)) (hb : ∀ t ∈ Icc 0 T, ‖G.N (fun z => r (t,z)) z‖ ≤ C)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) : r (t,z) - r (s,z) = ∫ τ in Ioc s t, G.N (fun z => r (τ,z)) z := by
  have i₁ := h.int hb le_rfl (hst.trans ht)
  have i₂ := h.int hb hs ht
  rw [h.eq t ⟨hs.trans hst,ht⟩ z hz,h.eq s ⟨hs,hst.trans ht⟩ z hz,← Ioc_union_Ioc_eq_Ioc hs hst,
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc i₁ i₂]
  ring

/-- The solution is Lipschitz continuous in the time. -/
theorem Band.lip (h : Band G T K R r₀ r) {C : ℝ} {z : ComplexVel} (hz : z ∈ tube (R/2)) (hb : ∀ t ∈ Icc 0 T, ‖G.N (fun z => r (t,z)) z‖ ≤ C)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) : ‖r (t,z) - r (s,z)‖ ≤ C*|t-s| := by
  have key {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hst : s ≤ t) : ‖r (t,z) - r (s,z)‖ ≤ C*(t-s) := by
    rw [h.diff hz hb hs.1 hst ht.2]
    have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc s t) (f := fun τ => G.N (fun z => r (τ,z)) z) (C := C) (by simp)
      fun τ hτ => hb τ ⟨hs.1.trans hτ.1.le,hτ.2.trans ht.2⟩
    rwa [Real.volume_real_Ioc_of_le hst] at this
  rcases le_total s t with hst | hst
  · rw [abs_of_nonneg (by linarith)]; exact key hs ht hst
  · rw [abs_of_nonpos (by linarith),norm_sub_rev]
    exact (key ht hs hst).trans (le_of_eq (by ring))

/-- The derivative in the time, uniformly in the strip of a quarter of the width. -/
theorem Band.derivative (h : Band G T K R r₀ r) (hR : 0 < R) (hl : Load G W (tilt κ₁ κ)) (h0 : 0 ≤ κ) (h1 : κ ≤ κ₁) (h2 : κ₁ ≤ 1) :
    ∃ C, 0 ≤ C ∧ (∀ t ∈ Icc 0 T, ∀ z ∈ tube (R/4), ‖G.N (fun z => r (t,z)) z‖ ≤ C) ∧ ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ∀ z ∈ tube (R/4),
      ‖G.N (fun z => r (t,z)) z - G.N (fun z => r (s,z)) z‖ ≤ C*|t-s| ∧
      ‖r (t,z) - r (s,z) - ((t-s : ℝ) : ℂ) * G.N (fun z => r (s,z)) z‖ ≤ C*|t-s|^2 := by
  obtain ⟨C,hC,hb,hd⟩ := h.rate hR hl h0 h1 h2
  have sub₁ : tube (R/4) ⊆ tube (3*R/8) := fun w (hw : ‖im w‖ < _) => by change ‖im w‖ < _; linarith
  have sub₂ : tube (3*R/8) ⊆ tube (R/2) := fun w (hw : ‖im w‖ < _) => by change ‖im w‖ < _; linarith
  have hlip {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) {z : ComplexVel} (hz : z ∈ tube (R/4)) :
      ‖G.N (fun z => r (t,z)) z - G.N (fun z => r (s,z)) z‖ ≤ C^2*|t-s| :=
    (hd s hs t ht _ (fun w hw => h.lip (sub₂ hw) (fun τ hτ => hb τ hτ w hw) hs ht) z hz).trans (le_of_eq (by ring))
  refine ⟨C+C^2,by positivity,fun t ht z hz => (hb t ht z (sub₁ hz)).trans (by nlinarith),fun s hs t ht z hz => ⟨?_,?_⟩⟩
  · exact (hlip hs ht hz).trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
  have hbz (τ : ℝ) (hτ : τ ∈ Icc 0 T) := hb τ hτ z (sub₁ hz)
  have hz2 := sub₂ (sub₁ hz)
  have key {a b : ℝ} (ha : a ∈ Icc 0 T) (hb' : b ∈ Icc 0 T) (hab : a ≤ b) (hs' : s = a ∨ s = b) :
      ‖r (b,z) - r (a,z) - ((b-a : ℝ) : ℂ) * G.N (fun z => r (s,z)) z‖ ≤ C^2*(b-a)^2 := by
    have i := h.int hbz ha.1 hb'.2
    have e : r (b,z) - r (a,z) - ((b-a : ℝ) : ℂ) * G.N (fun z => r (s,z)) z =
        ∫ τ in Ioc a b, (G.N (fun z => r (τ,z)) z - G.N (fun z => r (s,z)) z) := by
      rw [integral_sub i (integrableOn_const (by simp)),h.diff hz2 hbz ha.1 hab hb'.2,setIntegral_const,Real.volume_real_Ioc_of_le hab]
      rfl
    rw [e]
    have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc a b) (f := fun τ => G.N (fun z => r (τ,z)) z - G.N (fun z => r (s,z)) z)
      (C := C^2*(b-a)) (by simp) fun τ hτ => by
        refine (hlip hs ⟨ha.1.trans hτ.1.le,hτ.2.trans hb'.2⟩ hz).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg C))
        rcases hs' with rfl | rfl
        · rw [abs_of_nonneg (by linarith [hτ.1])]; linarith [hτ.2]
        · rw [abs_of_nonpos (by linarith [hτ.2])]; linarith [hτ.1]
    rw [Real.volume_real_Ioc_of_le hab] at this
    exact this.trans (le_of_eq (by ring))
  rcases le_total s t with hst | hst
  · refine (key hs ht hst (Or.inl rfl)).trans ?_
    rw [sq_abs]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  · have a := key ht hs hst (Or.inr rfl)
    have e : r (t,z) - r (s,z) - ((t-s : ℝ) : ℂ) * G.N (fun z => r (s,z)) z = -(r (s,z) - r (t,z) - ((s-t : ℝ) : ℂ) * G.N (fun z => r (s,z)) z) := by
      push_cast; ring
    rw [e,norm_neg,sq_abs]
    refine a.trans ?_
    have : (s-t)^2 = (t-s)^2 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

end

end Kinetic.Short.Wide
end
