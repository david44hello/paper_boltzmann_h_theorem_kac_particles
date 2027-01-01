module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacShortReal

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ComplexConjugate
namespace Kinetic.Short

/-- What both cases give: a solution of the integrated equation on the real velocities with bounded increments. -/
structure Solved (G : Gas) (T K : ℝ) (r₀ : ComplexVel → ℂ) (r : ℝ × ComplexVel → ℂ) : Prop where
  pos : 0 < T
  meas : Measurable r
  bdd : ∀ t ∈ Icc 0 T, ∀ x : Vel, ‖r (t,up x)‖ ≤ K
  real : ∀ t ∈ Icc 0 T, ∀ x : Vel, conj (r (t,up x)) = r (t,up x)
  tame : ∀ t ∈ Icc 0 T, Tame K K fun z => r (t,z)
  rate : ∀ t ∈ Ioo 0 T, ∀ x : Vel, ‖G.N (fun z => r (t,z)) (up x)‖ ≤ K
  eq : ∀ t ∈ Icc 0 T, ∀ x : Vel, r (t,up x) = r₀ (up x) + ∫ τ in Ioc 0 t, G.N (fun z => r (τ,z)) (up x)

def realAxis (_ : ℝ) : Set ComplexVel := {z | im z = 0}

theorem gap_tilt_zero {K : ℝ} (h : 0 ≤ K) {x : ℂ} (q : Vel × Direction) (hx : ‖x‖ ≤ 4*K) : ‖x‖ ≤ K*(1*tilt 0 0 q) := by
  unfold tilt
  simp only [ite_self,Real.rpow_zero]
  linarith

theorem Tame.limit {K₁ K₂ : ℝ} {u : ℕ → ComplexVel → ℂ} {f : ComplexVel → ℂ} (hu : ∀ n, Tame K₁ K₂ (u n))
    (hl : ∀ x : Vel, Tendsto (fun n => u n (up x)) atTop (𝓝 (f (up x)))) : Tame K₁ K₂ f :=
  ⟨fun x h => le_of_tendsto ((hl _).sub (hl _)).norm (Eventually.of_forall fun n => (hu n).first x h),
    fun x h => le_of_tendsto (((hl _).add (hl _)).sub ((hl _).const_mul 2)).norm (Eventually.of_forall fun n => (hu n).second x h)⟩

theorem first_case (G : Gas) (hp : ∀ θ ∈ Ioo 0 Real.pi, 0 ≤ G.b θ) (h3 : -3 < G.γ) (h4 : G.γ ≤ 0) (ha : angularMoment G.b 0 < ⊤)
    {r₀ : ComplexVel → ℂ} {L : ℝ} (hm : Measurable r₀) (hb : ∀ x : Vel, ‖r₀ (up x)‖ ≤ L) (hr : ∀ x : Vel, conj (r₀ (up x)) = r₀ (up x))
    (ht : Tame L L r₀) : ∃ T K r, Solved G T K r₀ r := by
  have hL : 0 ≤ L := (norm_nonneg _).trans (hb 0)
  let K := L+1
  have hK : 0 ≤ K := by positivity
  obtain ⟨W,hW⟩ := load_tilt G hp (κ₁ := 0) (κ := 0) le_rfl le_rfl zero_le_one (by linarith) (by linarith) ha
  obtain ⟨W',hW'⟩ := load_tilt G.warm hp (κ₁ := 0) (κ := 0) le_rfl le_rfl zero_le_one (by simpa [Gas.warm] using h3) (by simpa [Gas.warm] using h4) ha
  obtain ⟨C,hC,hN⟩ := N_tame G (K := K) hW' (fun q => by unfold tilt; simp) hK hK
  have hW0 := hW.w0
  let A₁ := Real.exp (5*K)*K*W
  let A₂ := Real.exp (13*K)*(K+1)*W
  have hA₁ : 0 ≤ A₁ := by positivity
  have hA₂ : 0 ≤ A₂ := by positivity
  let T := 1/(1+A₁+2*A₂+C)
  have hD : 0 < 1+A₁+2*A₂+C := by positivity
  have hT : 0 < T := by positivity
  have hTD : T*(1+A₁+2*A₂+C) = 1 := by simp only [T]; field_simp
  have hTn : 0 ≤ T := hT.le
  have t₁ : A₁*T ≤ 1 := by nlinarith [mul_nonneg hTn hA₂,mul_nonneg hTn hC]
  have t₂ : A₂*T ≤ 1/2 := by nlinarith [mul_nonneg hTn hA₁,mul_nonneg hTn hC]
  have t₃ : T*C ≤ 1 := by nlinarith [mul_nonneg hTn hA₁,mul_nonneg hTn hA₂]
  have onaxis {z : ComplexVel} (hz : im z = 0) : z = up (re z) := re_im_eq z hz
  have hF : Frame G T K 1 W T (tilt 0 0) realAxis (fun _ => Tame K K) (fun _ _ => 1) := by
    refine ⟨hW,fun t _ z hz v => ?_,fun _ _ _ _ _ => subset_rfl,?_,fun t _ z hz => ?_,fun t _ z hz => ?_,fun _ _ _ _ _ _ => zero_le_one,
      fun t _ z _ => ?_,fun t ht z _ => ?_,?_,?_,?_,?_,?_⟩
    · change im (z + up v) = 0
      rw [im_shift]; exact hz
    · exact (measurableSet_Icc.preimage measurable_fst).inter ((isClosed_eq im_cont continuous_const).measurableSet.preimage measurable_snd)
    · rw [show im z = 0 from hz]; simp
    · change im (bar z) = 0
      rw [im_bar,show im z = 0 from hz,neg_zero]
    · exact integrableOn_const (by simp)
    · simpa using (⟨ht.2,hTn⟩ : t ≤ T ∧ 0 ≤ T)
    · intro t _ τ _ f _ hfb z hz q
      exact gap_tilt_zero hK q (gap_size (fun v => hfb _ (by change im (z + up v) = 0; rw [im_shift]; exact hz)) q)
    · intro t _ τ _ f h _ _ δ hd z hz q
      have hn : Near δ (fun z => f z - h z) z := fun v => hd _ (by change im (z + up v) = 0; rw [im_shift]; exact hz)
      exact gap_tilt_zero ((norm_nonneg _).trans hn.self) q (gap_size hn q)
    · calc _ = A₁*T := by simp only [A₁]; ring
        _ ≤ 1 := t₁
    · calc _ = A₂*T := by simp only [A₂]; ring
        _ ≤ 1/2 := t₂
    · intro u r hu ⟨ε,hε,hn⟩ t ht
      refine Tame.limit (fun n => (hu n).more t ht) fun x => ?_
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (fun n => norm_nonneg _) (fun n => hn n (t,up x) ⟨ht,im_up x⟩) hε
  have hmono : Tame K K r₀ := ⟨fun x h => (ht.first x h).trans (mul_le_mul_of_nonneg_right (by simp only [K]; linarith) (norm_nonneg _)),
    fun x h => (ht.second x h).trans (mul_le_mul_of_nonneg_right (by simp only [K]; linarith) (sq_nonneg _))⟩
  obtain ⟨r,hG,he⟩ := frame_solution hF (K₀ := L) (r₀ := r₀) le_rfl zero_le_one hm
    (fun t _ z hz => by rw [onaxis hz]; exact hb _) (fun t _ z hz => by rw [onaxis hz,bar_up]; exact (hr _).symm) (fun t _ => hmono) (by
      intro r hG t ht'
      have hval (x : Vel) : step G T realAxis r₀ r (t,up x) = r₀ (up x) + ∫ τ in Ioc 0 t, G.N (fun z => r (τ,z)) (up x) :=
        if_pos ⟨ht',im_up x⟩
      have hi (x : Vel) := frame_int hF hG ht' (z := up x) (im_up x)
      have hNt (τ) (hτ : τ ∈ Ioc 0 t) : Tame C C (G.N fun z => r (τ,z)) := by
        have hτ' : τ ∈ Icc 0 T := ⟨hτ.1.le,hτ.2.trans ht'.2⟩
        exact hN _ (hG.meas.comp measurable_prodMk_left) (fun x => hG.bdd τ hτ' _ (im_up x)) (hG.more τ hτ')
      have hvol {c : ℝ} (hc : 0 ≤ c) {E : ℝ → ℂ} (hE : ∀ τ ∈ Ioc 0 t, ‖E τ‖ ≤ C*c) : ‖∫ τ in Ioc 0 t, E τ‖ ≤ c := by
        have h₁ := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc 0 t) (f := E) (by simp) hE
        rw [Real.volume_real_Ioc_of_le ht'.1,sub_zero] at h₁
        refine h₁.trans ?_
        have h₂ : C*t ≤ 1 := (mul_le_mul_of_nonneg_left ht'.2 hC).trans (by linarith)
        nlinarith
      constructor
      · intro x h
        simp only [hval]
        have e : r₀ (up (x+h)) + (∫ τ in Ioc 0 t, G.N (fun z => r (τ,z)) (up (x+h))) - (r₀ (up x) + ∫ τ in Ioc 0 t, G.N (fun z => r (τ,z)) (up x)) =
            (r₀ (up (x+h)) - r₀ (up x)) + ∫ τ in Ioc 0 t, (G.N (fun z => r (τ,z)) (up (x+h)) - G.N (fun z => r (τ,z)) (up x)) := by
          rw [integral_sub (hi _) (hi _)]; ring
        rw [e]
        refine (norm_add_le _ _).trans ((add_le_add (ht.first x h) (hvol (norm_nonneg h) fun τ hτ => (hNt τ hτ).first x h)).trans (le_of_eq ?_))
        simp only [K]; ring
      · intro x h
        simp only [hval]
        have i₁ : IntegrableOn (fun τ => G.N (fun z => r (τ,z)) (up (x+h)) + G.N (fun z => r (τ,z)) (up (x-h))) (Ioc 0 t) := (hi _).add (hi _)
        have e : r₀ (up (x+h)) + (∫ τ in Ioc 0 t, G.N (fun z => r (τ,z)) (up (x+h))) + (r₀ (up (x-h)) + ∫ τ in Ioc 0 t, G.N (fun z => r (τ,z)) (up (x-h))) -
            2 * (r₀ (up x) + ∫ τ in Ioc 0 t, G.N (fun z => r (τ,z)) (up x)) = (r₀ (up (x+h)) + r₀ (up (x-h)) - 2 * r₀ (up x)) +
              ∫ τ in Ioc 0 t, (G.N (fun z => r (τ,z)) (up (x+h)) + G.N (fun z => r (τ,z)) (up (x-h)) - 2 * G.N (fun z => r (τ,z)) (up x)) := by
          rw [integral_sub i₁ ((hi x).const_mul 2),integral_add (hi _) (hi _),integral_const_mul]; ring
        rw [e]
        refine (norm_add_le _ _).trans ((add_le_add (ht.second x h) (hvol (sq_nonneg _) fun τ hτ => (hNt τ hτ).second x h)).trans (le_of_eq ?_))
        simp only [K]; ring)
  let B := max K A₁
  have hKB : K ≤ B := le_max_left _ _
  refine ⟨T,B,r,hT,hG.meas,fun t ht x => (hG.bdd t ht _ (im_up x)).trans hKB,fun t ht x => ?_,fun t ht => ?_,fun t ht x => ?_,fun t ht x => he t ht _ (im_up x)⟩
  · have := hG.sym t ht (up x) (im_up x)
    rw [bar_up] at this
    exact this.symm
  · have h := hG.more t ht
    exact ⟨fun x h' => (h.first x h').trans (mul_le_mul_of_nonneg_right hKB (norm_nonneg _)),
      fun x h' => (h.second x h').trans (mul_le_mul_of_nonneg_right hKB (sq_nonneg _))⟩
  · have := frame_N hF hG (t := T) ⟨hTn,le_rfl⟩ ht (im_up x)
    refine this.trans ((le_of_eq ?_).trans (le_max_right K A₁))
    simp only [A₁]; ring

end Kinetic.Short
end
