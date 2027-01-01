module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacShortStrip

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ComplexConjugate
namespace Kinetic.Short

theorem tube_axis {ρ : ℝ} (h : 0 < ρ) (x : Vel) : up x ∈ tube ρ := by
  change ‖im (up x)‖ < ρ
  rw [im_up,norm_zero]; exact h

/-- A bounded function with holomorphic slices has bounded increments on the real velocities. -/
theorem Sliced.tame {ρ K : ℝ} {f : ComplexVel → ℂ} (hρ : 0 < ρ) (hf : Sliced ρ f) (hb : ∀ z ∈ tube ρ, ‖f z‖ ≤ K) :
    Tame (4*K/ρ) (128*K/ρ^2) f := by
  have hK : 0 ≤ K := (norm_nonneg _).trans (hb _ (tube_axis hρ 0))
  have line (x h : Vel) (hh : h ≠ 0) (hs : ‖h‖ ≤ ρ/2) : ‖f (up (x+h)) - f (up x)‖ ≤ 4*K/ρ*‖h‖ ∧
      ‖f (up (x+h)) + f (up (x-h)) - 2 * f (up x)‖ ≤ 128*K/ρ^2*‖h‖^2 := by
    have hn : 0 < ‖h‖ := norm_pos_iff.mpr hh
    let e : Vel := (‖h‖⁻¹) • h
    have he : ‖e‖ = 1 := by simp only [e]; rw [norm_smul,norm_inv,norm_norm]; field_simp
    have hhe : h = ‖h‖ • e := by simp only [e]; rw [smul_smul,mul_inv_cancel₀ hn.ne',one_smul]
    have hin (t : ℂ) (ht : t ∈ Metric.ball (0:ℂ) ρ) : up x + t • up e ∈ tube ρ := by
      rw [mem_ball_zero_iff] at ht
      exact tube_line (by rw [he,mul_one,im_up,norm_zero]; linarith)
    have hd : DifferentiableOn ℂ (fun t : ℂ => f (up x + t • up e)) (Metric.ball 0 ρ) := fun t ht => (hf.at (hin t ht)).differentiableWithinAt
    have hs' : ‖((‖h‖ : ℝ) : ℂ)‖ ≤ ρ/2 := by rw [Complex.norm_real,norm_norm]; exact hs
    have p₁ : up x + ((‖h‖ : ℝ) : ℂ) • up e = up (x+h) := by rw [← up_smul,← hhe,← up_add]
    have p₂ : up x + (-((‖h‖ : ℝ) : ℂ)) • up e = up (x-h) := by rw [neg_smul,← up_smul,← hhe,sub_eq_add_neg,up_add,up_neg]
    have h₁ := holo_first hρ hd (fun t ht => hb _ (hin t ht)) hs'
    have h₂ := holo_second hρ hd (fun t ht => hb _ (hin t ht)) hs'
    simp only [p₁,p₂,zero_smul,add_zero,Complex.norm_real,norm_norm] at h₁ h₂
    exact ⟨h₁,h₂⟩
  have hbx (x : Vel) : ‖f (up x)‖ ≤ K := hb _ (tube_axis hρ x)
  constructor
  · intro x h
    rcases eq_or_ne h 0 with rfl | hh
    · simp
    rcases le_total ‖h‖ (ρ/2) with hs | hs
    · exact (line x h hh hs).1
    · refine (norm_sub_le _ _).trans ((add_le_add (hbx _) (hbx _)).trans ?_)
      rw [div_mul_eq_mul_div,le_div_iff₀ hρ]
      nlinarith
  · intro x h
    rcases eq_or_ne h 0 with rfl | hh
    · simp only [add_zero,sub_zero,← two_mul,sub_self,norm_zero]; positivity
    rcases le_total ‖h‖ (ρ/2) with hs | hs
    · exact (line x h hh hs).2
    · have h₁ : ‖f (up (x+h)) + f (up (x-h)) - 2 * f (up x)‖ ≤ 4*K := by
        have a := norm_sub_le (f (up (x+h)) + f (up (x-h))) (2 * f (up x))
        have b := norm_add_le (f (up (x+h))) (f (up (x-h)))
        have c : ‖2 * f (up x)‖ = 2*‖f (up x)‖ := by rw [norm_mul]; norm_num
        linarith [hbx x,hbx (x+h),hbx (x-h)]
      refine h₁.trans ?_
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      have h₂ : ρ^2/4 ≤ ‖h‖^2 := by nlinarith
      nlinarith

theorem second_case (G : Gas) (hp : ∀ θ ∈ Ioo 0 Real.pi, 0 ≤ G.b θ) {κ κ₁ R L : ℝ} (h0 : 0 ≤ κ) (h1 : κ ≤ κ₁) (h2 : κ₁ < 1)
    (h3 : -3 < G.γ + κ₁) (h4 : G.γ + κ ≤ 0) (ha : angularMoment G.b κ < ⊤) (hR : 0 < R) (hR1 : R ≤ 1)
    {r₀ : ComplexVel → ℂ} (hm : Measurable r₀) (hb : ∀ z ∈ tube R, ‖r₀ z‖ ≤ L) (hsym : ∀ z ∈ tube R, r₀ (bar z) = conj (r₀ z))
    (hs : Sliced R r₀) : ∃ T K r, Solved G T K r₀ r := by
  have hL : 0 ≤ L := (norm_nonneg _).trans (hb _ (tube_axis hR 0))
  let K := L+1
  have hK : 0 ≤ K := by positivity
  have hκ₁ : 0 ≤ κ₁ := h0.trans h1
  obtain ⟨W,hW⟩ := load_tilt G hp h0 h1 h2.le h3 h4 ha
  obtain ⟨W',hW'⟩ := load_tilt G.warm hp h0 h1 h2.le h3 h4 ha
  have hW0 := hW.w0
  let E := Real.exp (1/(2*G.θ))
  have hE : 0 ≤ E := (Real.exp_pos _).le
  let S := 2*(R/2)^(-κ₁)/(1-κ₁)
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
  let c (τ : ℝ) (z : ComplexVel) : ℝ := cost κ₁ (rad R T τ-‖im z‖)
  have hF : Frame G T K E W (S*T) (tilt κ₁ κ) V (fun t => Sliced (rad R T t)) c := by
    refine ⟨hW,fun t _ z hz v => tube_shift hz v,fun s _ t _ hst z (hz : ‖im z‖ < _) => lt_of_lt_of_le hz (rad_anti hR hT hst),?_,
      fun t ht z hz => ?_,fun t _ z hz => ?_,fun t _ z hz τ hτ => ?_,fun t ht z hz => (cost_time hR hT ht hκ₁ h2 hz).1,
      fun t ht z hz => (cost_time hR hT ht hκ₁ h2 hz).2,?_,?_,?_,?_,?_⟩
    · have hr : Continuous (fun p : ℝ × ComplexVel => rad R T p.1) := by unfold rad; fun_prop
      exact (measurableSet_Icc.preimage measurable_fst).inter
        (isOpen_lt ((im_cont.comp continuous_snd).norm) hr).measurableSet
    · have hz' : ‖im z‖ < 1 := lt_of_lt_of_le (hsub ht hz) hR1
      refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ (by have := G.hθ; positivity))
      nlinarith [norm_nonneg (im z)]
    · change ‖im (bar z)‖ < _
      rw [im_bar,norm_neg]; exact hz
    · have h₁ := rad_anti hR hT hτ.2.le
      have h₂ : ‖im z‖ < rad R T t := hz
      exact cost_nn _ (by linarith)
    · intro t ht τ hτ f hf hfb z hz q
      have hτ' : τ ∈ Icc 0 T := ⟨hτ.1.le,hτ.2.le.trans ht.2⟩
      exact hf.gap_bound hfb (lt_of_lt_of_le hz (rad_anti hR hT hτ.2.le)) h0 h1 h2.le ((hradle hτ').trans hR1) q
    · intro t ht τ hτ f h hf hh δ hd z hz q
      have hτ' : τ ∈ Icc 0 T := ⟨hτ.1.le,hτ.2.le.trans ht.2⟩
      exact (hf.sub hh).gap_bound hd (lt_of_lt_of_le hz (rad_anti hR hT hτ.2.le)) h0 h1 h2.le ((hradle hτ').trans hR1) q
    · calc _ = A₁*T := by simp only [A₁]; ring
        _ ≤ 1 := t₁
    · calc _ = A₂*T := by simp only [A₂]; ring
        _ ≤ 1/2 := t₂
    · intro u r hu ⟨ε,hε,hn⟩ t ht
      exact Sliced.limit ((hradle ht).trans hR1) (fun n => (hu n).more t ht) hε fun n z hz => hn n (t,z) ⟨ht,hz⟩
  obtain ⟨r,hG,he⟩ := frame_solution hF (K₀ := L) (r₀ := r₀) le_rfl hE hm (fun t ht z hz => hb z (hsub ht hz))
    (fun t ht z hz => hsym z (hsub ht hz)) (fun t ht => hs.mono (hradle ht)) (by
      intro r hG t ht z hz e
      have hρ1 := (hradle ht).trans hR1
      have hσ : 0 < rad R T t-‖im z‖ := sub_pos.mpr hz
      obtain ⟨δ,hδ,_,_,hr⟩ := line_room hz hρ1 e
      have hev : (fun s : ℂ => step G T V r₀ r (t,z + s • up e)) =ᶠ[𝓝 0]
          fun s => r₀ (z + s • up e) + ∫ τ in Ioo 0 t, G.N (fun z => r (τ,z)) (z + s • up e) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)] with s hs'
        rw [← integral_Ioc_eq_integral_Ioo]
        exact if_pos ⟨ht,(hr s hs').1⟩
      refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
      refine (hs z (hsub ht hz) e).add (holo_integral (μ := volume.restrict (Ioo 0 t)) (H := fun s τ => G.N (fun z => r (τ,z)) (z + s • up e))
        (b := fun _ => E*(Real.exp (5*K)*K)*W*cost κ₁ ((rad R T t-‖im z‖)/2)) hδ (fun s _ => (N_time G hG.meas _).aestronglyMeasurable)
        (integrableOn_const (by simp)) ?_ ?_)
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ s hs'
        obtain ⟨hin,hroom⟩ := hr s hs'
        refine (frame_N hF hG ht hτ hin).trans (mul_le_mul_of_nonneg_left (cost_anti hκ₁ (by positivity) ?_) (by positivity))
        have := rad_anti hR hT hτ.2.le
        linarith
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ s hs'
        have hτ' : τ ∈ Icc 0 T := ⟨hτ.1.le,hτ.2.le.trans ht.2⟩
        have hN := N_slice G hW' h0 h1 h2.le ((hradle hτ').trans hR1) (hG.meas.comp measurable_prodMk_left) (hG.more τ hτ') (hG.bdd τ hτ')
        exact (hN.at (lt_of_lt_of_le (hr s hs').1 (rad_anti hR hT hτ.2.le))).differentiableWithinAt)
  let B₁ := E*(Real.exp (5*K)*K)*W*cost κ₁ (R/2)
  let B := max (max K B₁) (max (4*K/(R/2)) (128*K/(R/2)^2))
  have b₁ : K ≤ B := (le_max_left _ _).trans (le_max_left _ _)
  have b₂ : B₁ ≤ B := (le_max_right _ _).trans (le_max_left _ _)
  have b₃ : 4*K/(R/2) ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have b₄ : 128*K/(R/2)^2 ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  have axis {t : ℝ} (ht : t ∈ Icc 0 T) (x : Vel) : up x ∈ V t := tube_axis (hradpos ht) x
  refine ⟨T,B,r,hT,hG.meas,fun t ht x => (hG.bdd t ht _ (axis ht x)).trans b₁,fun t ht x => ?_,fun t ht => ?_,fun t ht x => ?_,
    fun t ht x => he t ht _ (axis ht x)⟩
  · have := hG.sym t ht (up x) (axis ht x)
    rw [bar_up] at this
    exact this.symm
  · have hhalf := rad_half hR hT ht.2
    have h := ((hG.more t ht).mono hhalf).tame (by positivity) fun z hz => hG.bdd t ht z (lt_of_lt_of_le hz hhalf)
    exact ⟨fun x h' => (h.first x h').trans (mul_le_mul_of_nonneg_right b₃ (norm_nonneg _)),
      fun x h' => (h.second x h').trans (mul_le_mul_of_nonneg_right b₄ (sq_nonneg _))⟩
  · have hTT : T ∈ Icc 0 T := ⟨hTn,le_rfl⟩
    refine (frame_N hF hG (t := T) hTT ht (axis hTT x)).trans (le_trans ?_ b₂)
    refine mul_le_mul_of_nonneg_left (cost_anti hκ₁ (by positivity) ?_) (by positivity)
    rw [im_up,norm_zero,sub_zero]
    exact rad_half hR hT ht.2.le

end Kinetic.Short
end
