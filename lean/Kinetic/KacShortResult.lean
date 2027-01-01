module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacShortSmooth
public import Kinetic.ChaosCases

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ComplexConjugate ContDiff
namespace Kinetic.Short
open Kinetic.Unique

/-- A mollified function with a bounded weak jet has bounded increments. -/
theorem mol_round {ρ : Density} {p : Vel → Covector} {A : Vel → Hessian} (h : WeakJet ρ p A) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ᵐ v, |ρ v| + ‖p v‖ + ‖A v‖ ≤ C) (n : ℕ) : Round (2*C) (mol n ρ) := by
  have h₀ : ∀ᵐ v, |ρ v| ≤ C := hb.mono fun v hv => by linarith [norm_nonneg (p v),norm_nonneg (A v)]
  have hs := mol_smooth n h.1.1
  have hd (v) : DifferentiableAt ℝ (mol n ρ) v := (hs.differentiable (by simp)) v
  have h₁ (k v : Vel) : |fderiv ℝ (mol n ρ) v k| ≤ C*‖k‖ := by
    rw [mol_fderiv n h.1]
    refine mol_bound n (hb.mono fun w hw => ?_) v
    exact ((p w).le_opNorm k).trans (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg (ρ w),norm_nonneg (A w)]) (norm_nonneg _))
  have h₂ (k v l : Vel) : |fderiv ℝ (mol n fun v => p v k) v l| ≤ C*‖k‖*‖l‖ := by
    rw [mol_fderiv n (h.2 k)]
    refine mol_bound n (hb.mono fun w hw => ?_) v
    have a := (A w k).le_opNorm l
    have b := (A w).le_opNorm k
    have c : ‖A w‖ ≤ C := by linarith [abs_nonneg (ρ w),norm_nonneg (p w)]
    exact a.trans (mul_le_mul_of_nonneg_right (b.trans (mul_le_mul_of_nonneg_right c (norm_nonneg _))) (norm_nonneg _))
  have lipschitz {f : Density} (hf : ∀ v, DifferentiableAt ℝ f v) {L : ℝ} (hL : 0 ≤ L) (hf' : ∀ v l, |fderiv ℝ f v l| ≤ L*‖l‖) (v w : Vel) :
      |f w - f v| ≤ L*‖w-v‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := univ) (fun x _ => hf x)
      (fun x _ => ContinuousLinearMap.opNorm_le_bound _ hL fun l => hf' x l) convex_univ (mem_univ v) (mem_univ w)
  refine ⟨fun v => (mol_bound n h₀ v).trans (by linarith),fun v k => ?_,fun v k => ?_⟩
  · have := lipschitz hd hC (fun v l => h₁ l v) v (v+k)
    rw [add_sub_cancel_left] at this
    exact this.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  · let D (v : Vel) : ℝ := fderiv ℝ (mol n ρ) v k
    have hD : D = mol n fun v => p v k := funext fun v => mol_fderiv n h.1 v k
    have hDd (v) : DifferentiableAt ℝ (mol n fun v => p v k) v := ((mol_smooth n (h.2 k).1).differentiable (by simp)) v
    have hDl (v w) : |D w - D v| ≤ C*‖k‖*‖w-v‖ := by
      rw [hD]
      exact lipschitz hDd (by positivity) (fun v l => h₂ k v l) v w
    let g (s : ℝ) : ℝ := mol n ρ (v + s • k) + mol n ρ (v - s • k)
    have hg (s : ℝ) : HasDerivAt g (D (v + s • k) - D (v - s • k)) s := by
      have a₁ : HasDerivAt (fun s : ℝ => v + s • k) k s := by simpa using ((hasDerivAt_id s).smul_const k).const_add v
      have a₂ : HasDerivAt (fun s : ℝ => v - s • k) (-k) s := by simpa using ((hasDerivAt_id s).smul_const k).const_sub v
      have b₁ := (hd (v + s • k)).hasFDerivAt.comp_hasDerivAt s a₁
      have b₂ := (hd (v - s • k)).hasFDerivAt.comp_hasDerivAt s a₂
      refine (b₁.add b₂).congr_deriv ?_
      simp only [D,map_neg]; ring
    have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g) (s := Icc 0 1) (C := 2*C*‖k‖^2)
      (fun s _ => (hg s).hasDerivWithinAt) (fun s hs => by
        rw [Real.norm_eq_abs]
        refine (hDl _ _).trans ?_
        have e : v + s • k - (v - s • k) = (2*s) • k := by module
        rw [e,norm_smul,Real.norm_of_nonneg (by linarith [hs.1])]
        have : C*‖k‖*(2*s*‖k‖) = 2*C*‖k‖^2*s := by ring
        rw [this]
        exact mul_le_of_le_one_right (by positivity) hs.2) (convex_Icc 0 1) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    simp only [g,one_smul,zero_smul,add_zero,sub_zero,norm_one,mul_one] at hm
    rw [← two_mul] at hm
    exact hm

/-- A bounded weak jet has a representative with bounded increments. -/
theorem round_version {ρ : Density} (h : BoundedJet ρ) : ∃ (L : ℝ) (f : Density), Round L f ∧ f =ᵐ[volume] ρ := by
  obtain ⟨p,A,hj,C₀,hb₀⟩ := h
  let C := max C₀ 0
  have hC : 0 ≤ C := le_max_right _ _
  have hb : ∀ᵐ v, |ρ v| + ‖p v‖ + ‖A v‖ ≤ C := hb₀.mono fun v hv => hv.trans (le_max_left _ _)
  have hR (n) := mol_round hj hC hb n
  have hl := mol_limit hj.1.1
  have hlim (v : Vel) : ∃ l, Tendsto (fun n => mol n ρ v) atTop (𝓝 l) := by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.mpr fun ε hε => ?_)
    have hdense := Measure.dense_of_ae hl
    obtain ⟨y,hy,hvy⟩ := hdense.exists_dist_lt v (show 0 < ε/(4*(2*C+1)) by positivity)
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff'.mp (Tendsto.cauchySeq hy) (ε/4) (by positivity)
    refine ⟨N,fun n hn => ?_⟩
    have a (m : ℕ) : |mol m ρ v - mol m ρ y| ≤ ε/4 := by
      have h₁ := (hR m).lip y (v-y)
      rw [add_sub_cancel] at h₁
      rw [dist_eq_norm] at hvy
      have h₂ := mul_le_mul_of_nonneg_left hvy.le (show 0 ≤ 2*C+1 by positivity)
      have h₃ : (2*C+1)*(ε/(4*(2*C+1))) = ε/4 := by field_simp
      have h₄ := norm_nonneg (v-y)
      linarith
    have b := hN n hn
    rw [Real.dist_eq] at b ⊢
    have a₁ := abs_le.mp (a n)
    have a₂ := abs_le.mp (a N)
    have b' := abs_lt.mp b
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  choose f hf using hlim
  refine ⟨2*C,f,⟨fun v => ?_,fun v k => ?_,fun v k => ?_⟩,?_⟩
  · exact le_of_tendsto (hf v).abs (Eventually.of_forall fun n => (hR n).bdd v)
  · exact le_of_tendsto ((hf _).sub (hf _)).abs (Eventually.of_forall fun n => (hR n).lip v k)
  · exact le_of_tendsto (((hf _).add (hf _)).sub ((hf _).const_mul 2)).abs (Eventually.of_forall fun n => (hR n).bend v k)
  · filter_upwards [hl] with v hv
    exact tendsto_nhds_unique (hf v) hv

/-- A bounded holomorphic function in a strip, made symmetric. -/
theorem strip_version {ρ : Density} (h : HolomorphicStrip ρ) : ∃ (R L : ℝ) (f : ComplexVel → ℂ), 0 < R ∧ R ≤ 1 ∧ Measurable f ∧
    (∀ z ∈ tube R, ‖f z‖ ≤ L) ∧ (∀ z ∈ tube R, f (bar z) = conj (f z)) ∧ Sliced R f ∧ ∀ v, f (up v) = (ρ v : ℂ) := by
  classical
  obtain ⟨r,hr,F,hF,⟨C,hC⟩,hv⟩ := h
  have hF' : DifferentiableOn ℂ F (tube r) := hF
  have hC' : ∀ z ∈ tube r, ‖F z‖ ≤ C := hC
  have hv' : ∀ v, F (up v) = (ρ v : ℂ) := hv
  let R := min r 1
  have hR : 0 < R := lt_min hr one_pos
  have hsub : tube R ⊆ tube r := fun z (hz : ‖im z‖ < R) => lt_of_lt_of_le hz (min_le_left _ _)
  have hopen (a : ℝ) : IsOpen (tube a) := isOpen_lt im_cont.norm continuous_const
  have hbar {z : ComplexVel} {a : ℝ} (hz : z ∈ tube a) : bar z ∈ tube a := by
    change ‖im (bar z)‖ < a
    rw [im_bar,norm_neg]; exact hz
  have hbb (z : ComplexVel) : bar (bar z) = z := by ext i; simp [bar]
  let g (z : ComplexVel) : ℂ := (F z + conj (F (bar z)))/2
  let f : ComplexVel → ℂ := (tube R).piecewise g 0
  have hfin {z : ComplexVel} (hz : z ∈ tube R) : f z = g z := piecewise_eq_of_mem _ _ _ hz
  have hgc : ContinuousOn g (tube R) := by
    have h₁ : ContinuousOn F (tube R) := hF'.continuousOn.mono hsub
    have h₂ : ContinuousOn (fun z => F (bar z)) (tube R) := h₁.comp bar_cont.continuousOn fun z hz => hbar hz
    exact (h₁.add (Complex.continuous_conj.comp_continuousOn h₂)).div_const _
  refine ⟨R,C,f,hR,min_le_right _ _,hgc.measurable_piecewise continuousOn_const (hopen R).measurableSet,fun z hz => ?_,fun z hz => ?_,
    fun z hz e => ?_,fun v => ?_⟩
  · rw [hfin hz]
    simp only [g]
    rw [norm_div]
    have a := norm_add_le (F z) (conj (F (bar z)))
    rw [RCLike.norm_conj] at a
    have b := hC' z (hsub hz)
    have c := hC' _ (hsub (hbar hz))
    norm_num
    linarith
  · rw [hfin hz,hfin (hbar hz)]
    simp only [g,hbb,map_div₀,map_add,Complex.conj_conj,map_ofNat]
    rw [add_comm]
  · obtain ⟨δ,hδ,_,_,hl⟩ := line_room hz (min_le_right _ _ : R ≤ 1) e
    have hev : (fun s : ℂ => f (z + s • up e)) =ᶠ[𝓝 0] fun s => g (z + s • up e) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)] with s hs
      exact hfin (hl s hs).1
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
    have line (w : ComplexVel) (hw : w ∈ tube r) : DifferentiableAt ℂ (fun s : ℂ => F (w + s • up e)) 0 := by
      have a : DifferentiableAt ℂ (fun s : ℂ => w + s • up e) 0 := (differentiableAt_id.smul_const _).const_add _
      have b : DifferentiableAt ℂ F ((fun s : ℂ => w + s • up e) 0) := by
        simp only [zero_smul,add_zero]
        exact hF'.differentiableAt ((hopen r).mem_nhds hw)
      exact DifferentiableAt.comp 0 b a
    have h₁ := line z (hsub hz)
    have h₂ := (line (bar z) (hsub (hbar hz))).conj_conj
    rw [map_zero] at h₂
    have e₂ : (fun s : ℂ => conj (F (bar (z + s • up e)))) = conj ∘ (fun s : ℂ => F (bar z + s • up e)) ∘ conj := by
      funext s
      simp only [Function.comp_apply]
      congr 2
      ext i; simp [bar,up]
    have h₃ : DifferentiableAt ℂ (fun s : ℂ => conj (F (bar (z + s • up e)))) 0 := by rw [e₂]; exact h₂
    exact (h₁.add h₃).div_const _
  · rw [hfin (tube_axis hR v)]
    simp only [g]
    rw [bar_up,hv',Complex.conj_ofReal]
    ring

/-- Proposition 7.3 in the form that Corollary 1.10 needs: a smooth solution exists for a short time. -/
theorem short_comparison_path : ShortComparisonPath := by
  intro γ b g hs hi
  obtain ⟨_,hγ,hb,_,_⟩ := hs
  obtain ⟨M,ρ,⟨m,hm,u,θ,hθ,rfl⟩,hg,hcase⟩ := hi
  let G : Gas := ⟨m,u,θ,γ,b,hm,hθ,hb.1⟩
  have hp : ∀ θ ∈ Ioo 0 Real.pi, 0 ≤ G.b θ := hb.2.1
  -- the end is the same in both cases
  have finish {κ κ₁ : ℝ} (h0 : 0 ≤ κ) (h1 : κ ≤ κ₁) (h2 : κ₁ ≤ 1) (h3 : -3 < γ + κ₁) (h4 : γ + κ ≤ 0) (ha : angularMoment b κ < ⊤)
      {r₀ : ComplexVel → ℂ} (hr : ∀ᵐ v, (r₀ (up v)).re = ρ v) (hsol : ∃ T K r, Solved G T K r₀ r) :
      ∃ T > 0, ∃ u' M R, fromData g u' ∧ Smooth γ (.boltzmann b) T u' M R := by
    obtain ⟨T,K,r,hr'⟩ := hsol
    obtain ⟨W,hW⟩ := load_tilt G hp h0 h1 h2 h3 h4 ha
    obtain ⟨u',R,hsm,hstart⟩ := smooth_of_solved hp h0 h1 h2 hW hr'
    refine ⟨T,hr'.pos,u',G.M,R,?_,hsm⟩
    filter_upwards [hg,hr] with v h₁ h₂
    rw [hstart v,h₂,h₁]
    rfl
  rcases hcase with ⟨h3,ha,hj⟩ | ⟨h3,hstrip,κ,h0,h1,h2,ha⟩
  · obtain ⟨L,f,hR,hf⟩ := round_version hj
    have hL : LipschitzWith (Real.toNNReal L) f := by
      refine LipschitzWith.of_dist_le_mul fun v w => ?_
      rw [Real.coe_toNNReal _ hR.nn,Real.dist_eq,dist_eq_norm]
      have := hR.lip w (v-w)
      rwa [add_sub_cancel] at this
    let r₀ (z : ComplexVel) : ℂ := (f (re z) : ℂ)
    have hr₀ (v) : r₀ (up v) = (f v : ℂ) := by simp only [r₀,re_up]
    have hsol := first_case G hp h3 hγ.le ha (r₀ := r₀) (L := L)
      (Complex.continuous_ofReal.comp (hL.continuous.comp re_cont)).measurable
      (fun x => by rw [hr₀,Complex.norm_real]; exact hR.bdd x) (fun x => by rw [hr₀,Complex.conj_ofReal])
      ⟨fun x k => by rw [hr₀,hr₀,← Complex.ofReal_sub,Complex.norm_real]; exact hR.lip x k,fun x k => by
        rw [hr₀,hr₀,hr₀]
        have e : (f (x+k) : ℂ) + (f (x-k) : ℂ) - 2 * (f x : ℂ) = ((f (x+k) + f (x-k) - 2 * f x : ℝ) : ℂ) := by push_cast; ring
        rw [e,Complex.norm_real]
        exact hR.bend x k⟩
    exact finish le_rfl le_rfl zero_le_one (by linarith) (by linarith) ha (hf.mono fun v hv => by rw [hr₀,Complex.ofReal_re]; exact hv) hsol
  · obtain ⟨R,L,f,hR,hR1,hfm,hfb,hfs,hfh,hfv⟩ := strip_version hstrip
    rw [abs_of_neg hγ] at h2
    let x := max 0 (-γ-3)
    have hx0 : 0 ≤ x := le_max_left _ _
    have hx1 : x < 1 := max_lt one_pos (by linarith)
    have hx2 : -γ-3 ≤ x := le_max_right _ _
    let κ₁ := max κ ((1+x)/2)
    have k₁ : κ ≤ κ₁ := le_max_left _ _
    have k₂ : κ₁ < 1 := max_lt h1 (by linarith)
    have k₃ : (1+x)/2 ≤ κ₁ := le_max_right _ _
    have hsol := second_case G hp h0 k₁ k₂ (show -3 < γ + κ₁ by linarith) (show γ + κ ≤ 0 by linarith) ha hR hR1 hfm hfb hfs hfh
    exact finish h0 k₁ k₂.le (by linarith) (by linarith) ha (ae_of_all _ fun v => by rw [hfv,Complex.ofReal_re]) hsol

end Kinetic.Short
end
