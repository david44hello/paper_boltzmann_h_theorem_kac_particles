module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacShortPrintedDiff
public import Kinetic.KacShortPrintedSol

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ComplexConjugate
namespace Kinetic.Short

/-- The norm of `W^{2,∞}` is at most `ε`. -/
def SobolevLe (u : Density) (ε : ℝ) : Prop := ∃ p A, WeakJet u p A ∧ ∀ᵐ v, |u v| + ‖p v‖ + ‖A v‖ ≤ ε

/-- Once continuously differentiable on `[0,T]` for the norm that `small` describes, with the derivative `f'`. -/
def TimeC1 {V : Type*} [AddCommGroup V] [Module ℝ V] (small : V → ℝ → Prop) (T : ℝ) (f f' : ℝ → V) : Prop :=
  ∀ t ∈ Icc 0 T, (∃ K, small (f t) K) ∧ (∃ K, small (f' t) K) ∧ ∀ ε > 0, ∃ δ > 0, ∀ s ∈ Icc 0 T, |s-t| < δ →
    small (f s - f t - (s-t) • f' t) (ε*|s-t|) ∧ small (f' s - f' t) ε

theorem round_sobolev {K : ℝ} {u : Density} (h : Round K u) : SobolevLe u (20*K) := by
  have hL : Continuous u := by
    refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal K) fun v w => ?_).continuous
    rw [Real.coe_toNNReal _ h.nn,Real.dist_eq,dist_eq_norm]
    have := h.lip w (v-w)
    rwa [add_sub_cancel] at this
  obtain ⟨p,A,-,-,hj⟩ := jet_family (ρ := fun _ => u) (hL.comp continuous_snd) fun _ => h
  refine ⟨p 0,A 0,(hj 0).1,ae_of_all _ fun v => ?_⟩
  have := h.bdd v
  have := (hj 0).2 v
  linarith [this.1,this.2]

theorem flat_round {c : ℝ} {f : ComplexVel → ℂ} {u : Density} (h : Flat c f) (hf : ∀ x : Vel, f (up x) = (u x : ℂ)) : Round c u := by
  refine ⟨fun x => ?_,fun x k => ?_,fun x k => ?_⟩
  · have := h.bdd x
    rwa [hf,Complex.norm_real] at this
  · have := h.tame.first x k
    rwa [hf,hf,← Complex.ofReal_sub,Complex.norm_real] at this
  · have := h.tame.second x k
    rw [hf,hf,hf] at this
    have e : ((u (x+k) : ℝ) : ℂ) + (u (x-k) : ℝ) - 2 * (u x : ℝ) = ((u (x+k) + u (x-k) - 2 * u x : ℝ) : ℂ) := by push_cast; ring
    rwa [e,Complex.norm_real] at this

theorem Flat.mono {c c' : ℝ} {f : ComplexVel → ℂ} (h : Flat c f) (hc : c ≤ c') : Flat c' f :=
  ⟨fun x => (h.bdd x).trans hc,fun x k => (h.tame.first x k).trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _)),
    fun x k => (h.tame.second x k).trans (mul_le_mul_of_nonneg_right hc (sq_nonneg _))⟩

theorem Flat.congr {c : ℝ} {f g : ComplexVel → ℂ} (h : Flat c f) (he : ∀ x : Vel, f (up x) = g (up x)) : Flat c g :=
  ⟨fun x => by rw [← he]; exact h.bdd x,fun x k => by rw [← he,← he]; exact h.tame.first x k,
    fun x k => by rw [← he,← he,← he]; exact h.tame.second x k⟩

theorem Flat.neg {c : ℝ} {f : ComplexVel → ℂ} (h : Flat c f) : Flat c fun z => -f z := by
  refine ⟨fun x => by rw [norm_neg]; exact h.bdd x,fun x k => ?_,fun x k => ?_⟩
  · rw [show -f (up (x+k)) - -f (up x) = -(f (up (x+k)) - f (up x)) by ring,norm_neg]; exact h.tame.first x k
  · rw [show -f (up (x+k)) + -f (up (x-k)) - 2 * -f (up x) = -(f (up (x+k)) + f (up (x-k)) - 2 * f (up x)) by ring,norm_neg]
    exact h.tame.second x k

/-- The bounds pass through an integral over the time. -/
theorem flat_integral {c s t : ℝ} (hst : s ≤ t) {E : ℝ → ComplexVel → ℂ} (hE : ∀ τ ∈ Ioc s t, Flat c (E τ))
    (hi : ∀ x : Vel, IntegrableOn (fun τ => E τ (up x)) (Ioc s t)) : Flat (c*(t-s)) fun z => ∫ τ in Ioc s t, E τ z := by
  have vol {F : ℝ → ℂ} {a : ℝ} (h : ∀ τ ∈ Ioc s t, ‖F τ‖ ≤ a) : ‖∫ τ in Ioc s t, F τ‖ ≤ a*(t-s) := by
    have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc s t) (f := F) (by simp) h
    rwa [Real.volume_real_Ioc_of_le hst] at this
  refine ⟨fun x => vol fun τ hτ => (hE τ hτ).bdd x,fun x k => ?_,fun x k => ?_⟩
  · rw [← integral_sub (hi _) (hi _)]
    exact (vol fun τ hτ => (hE τ hτ).tame.first x k).trans (le_of_eq (by ring))
  · have i₁ : IntegrableOn (fun τ => E τ (up (x+k)) + E τ (up (x-k))) (Ioc s t) := (hi _).add (hi _)
    have e : (∫ τ in Ioc s t, E τ (up (x+k))) + (∫ τ in Ioc s t, E τ (up (x-k))) - 2 * ∫ τ in Ioc s t, E τ (up x) =
        ∫ τ in Ioc s t, (E τ (up (x+k)) + E τ (up (x-k)) - 2 * E τ (up x)) := by
      rw [integral_sub i₁ ((hi x).const_mul 2),integral_add (hi _) (hi _),integral_const_mul]
    rw [e]
    exact (vol fun τ hτ => (hE τ hτ).tame.second x k).trans (le_of_eq (by ring))

variable {G : Gas} {T K W W' : ℝ} {r₀ : ComplexVel → ℂ} {r : ℝ × ComplexVel → ℂ}

/-- The derivative in the time for the norm with two derivatives. -/
theorem solved_derivative (h : Solved G T K r₀ r) (hl : Load G W (tilt 0 0)) (hl' : Load G.warm W' (tilt 0 0)) :
    ∃ C, 0 < C ∧ (∀ t ∈ Icc 0 T, Flat C (G.N fun z => r (t,z))) ∧ ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, |t-s| ≤ 1/C →
      Flat (C*|t-s|) (fun z => G.N (fun z => r (t,z)) z - G.N (fun z => r (s,z)) z) ∧
      Flat (C*|t-s|^2) (fun z => r (t,z) - r (s,z) - ((t-s : ℝ) : ℂ) * G.N (fun z => r (s,z)) z) := by
  have hT := h.pos
  have hK : 0 ≤ K := (norm_nonneg _).trans (h.bdd 0 ⟨le_rfl,hT.le⟩ 0)
  have hfl (t) (ht : t ∈ Icc 0 T) : Flat (K+1) fun z => r (t,z) := Flat.mono ⟨h.bdd t ht,h.tame t ht⟩ (by linarith)
  have hm (t) : Measurable fun z => r (t,z) := slice_vel h.meas t
  obtain ⟨C₀,hC₀,hN,hd⟩ := N_flat G (K := K+1) hl hl' (by linarith)
  let N (t : ℝ) : ComplexVel → ℂ := G.N fun z => r (t,z)
  have hNf (t) (ht : t ∈ Icc 0 T) : Flat C₀ (N t) := hN _ (hm t) (hfl t ht)
  have hi (x : Vel) {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ T) : IntegrableOn (fun τ => N τ (up x)) (Ioc s t) :=
    Measure.integrableOn_of_bounded (M := C₀) (by simp) (N_time G h.meas (up x)).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioc).mono fun τ hτ => (hNf τ ⟨hs.trans hτ.1.le,hτ.2.trans ht⟩).bdd x)
  have hdiff (x : Vel) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) : r (t,up x) - r (s,up x) = ∫ τ in Ioc s t, N τ (up x) := by
    rw [h.eq t ⟨hs.trans hst,ht⟩ x,h.eq s ⟨hs,hst.trans ht⟩ x,← Ioc_union_Ioc_eq_Ioc hs hst,
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc (hi x le_rfl (hst.trans ht)) (hi x hs ht)]
    simp only [N]; ring
  have hstep {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hst : s ≤ t) : Flat (C₀*(t-s)) fun z => r (t,z) - r (s,z) :=
    (flat_integral hst (fun τ hτ => hNf τ ⟨hs.1.trans hτ.1.le,hτ.2.trans ht.2⟩) fun x => hi x hs.1 ht.2).congr
      fun x => (hdiff x hs.1 hst ht.2).symm
  have hstep' {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) : Flat (C₀*|t-s|) fun z => r (t,z) - r (s,z) := by
    rcases le_total s t with hst | hst
    · rw [abs_of_nonneg (by linarith)]; exact hstep hs ht hst
    · rw [abs_of_nonpos (by linarith)]
      have := (hstep ht hs hst).neg
      rw [show C₀ * -(t-s) = C₀*(s-t) by ring]
      exact this.congr fun x => by ring
  let C := C₀^2+C₀+1
  have hC : 0 < C := by positivity
  have hC₀C : C₀ ≤ C := by simp only [C]; nlinarith [sq_nonneg C₀]
  have hNd {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hst : |t-s| ≤ 1/C) : Flat (C₀^2*|t-s|) fun z => N t z - N s z := by
    have h₁ : C₀*|t-s| ≤ 2*(K+1) := by
      have h₂ : C*|t-s| ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hst hC.le
        rwa [mul_one_div_cancel hC.ne'] at this
      have h₃ := mul_le_mul_of_nonneg_right hC₀C (abs_nonneg (t-s))
      linarith
    exact (hd _ _ (hm t) (hm s) (hfl t ht) (hfl s hs) _ h₁ (hstep' hs ht)).mono (le_of_eq (by ring))
  refine ⟨C,hC,fun t ht => (hNf t ht).mono hC₀C,fun s hs t ht hst => ⟨(hNd hs ht hst).mono
    (mul_le_mul_of_nonneg_right (by simp only [C]; linarith) (abs_nonneg _)),?_⟩⟩
  have hfin : C₀^2*|t-s|^2 ≤ C*|t-s|^2 := mul_le_mul_of_nonneg_right (by simp only [C]; linarith) (sq_nonneg _)
  have key {a b : ℝ} (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) (hab : a ≤ b) (hl : b-a ≤ 1/C) (hs' : s = a ∨ s = b) :
      Flat (C₀^2*(b-a)*(b-a)) fun z => r (b,z) - r (a,z) - ((b-a : ℝ) : ℂ) * N s z := by
    refine (flat_integral (c := C₀^2*(b-a)) hab (E := fun τ z => N τ z - N s z) (fun τ hτ => ?_) fun x => ?_).congr fun x => ?_
    · have hτT : τ ∈ Icc 0 T := ⟨ha.1.trans hτ.1.le,hτ.2.trans hb.2⟩
      have hle : |τ-s| ≤ b-a := by
        rcases hs' with rfl | rfl
        · rw [abs_of_nonneg (by linarith [hτ.1])]; linarith [hτ.2]
        · rw [abs_of_nonpos (by linarith [hτ.2])]; linarith [hτ.1]
      exact (hNd hs hτT (hle.trans hl)).mono (mul_le_mul_of_nonneg_left hle (sq_nonneg _))
    · exact (hi x ha.1 hb.2).sub (integrableOn_const (by simp))
    · rw [integral_sub (hi x ha.1 hb.2) (integrableOn_const (by simp)),hdiff x ha.1 hab hb.2,setIntegral_const,Real.volume_real_Ioc_of_le hab]
      rfl
  rcases le_total s t with h' | h'
  · rw [abs_of_nonneg (by linarith)] at hst hfin ⊢
    exact (key hs ht h' hst (Or.inl rfl)).mono ((le_of_eq (by ring)).trans hfin)
  · rw [abs_of_nonpos (by linarith)] at hst hfin ⊢
    have a := (key ht hs h' (by linarith) (Or.inr rfl)).neg
    refine (a.mono ((le_of_eq (by ring)).trans hfin)).congr fun x => ?_
    simp only [N]
    push_cast
    ring

end Kinetic.Short
end
