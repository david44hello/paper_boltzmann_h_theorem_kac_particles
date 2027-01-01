module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacShortBase
public import Kinetic.KacShortStep
public import Kinetic.WeakPair

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ComplexConjugate
namespace Kinetic.Short

/-- The points of time and complex velocity where the solution is wanted. -/
def field (T : ℝ) (V : ℝ → Set ComplexVel) : Set (ℝ × ComplexVel) := {p | p.1 ∈ Icc 0 T ∧ p.2 ∈ V p.1}

/-- Functions of time and velocity with a bound, a reflection symmetry and a further property at each time. -/
structure Good (T K : ℝ) (V : ℝ → Set ComplexVel) (Q : ℝ → (ComplexVel → ℂ) → Prop) (r : ℝ × ComplexVel → ℂ) : Prop where
  meas : Measurable r
  bdd : ∀ t ∈ Icc 0 T, ∀ z ∈ V t, ‖r (t,z)‖ ≤ K
  sym : ∀ t ∈ Icc 0 T, ∀ z ∈ V t, r (t,bar z) = conj (r (t,z))
  more : ∀ t ∈ Icc 0 T, Q t fun z => r (t,z)

open Classical in
/-- The integrated equation. -/
def step (G : Gas) (T : ℝ) (V : ℝ → Set ComplexVel) (r₀ : ComplexVel → ℂ) (r : ℝ × ComplexVel → ℂ) (p : ℝ × ComplexVel) : ℂ :=
  if p ∈ field T V then r₀ p.2 + ∫ τ in Ioc 0 p.1, G.N (fun z => r (τ,z)) p.2 else 0

/-- The hypotheses of the iteration. -/
structure Frame (G : Gas) (T K E W Λ : ℝ) (l : Vel × Direction → ℝ) (V : ℝ → Set ComplexVel)
    (Q : ℝ → (ComplexVel → ℂ) → Prop) (c : ℝ → ComplexVel → ℝ) : Prop where
  load : Load G W l
  shift : ∀ t ∈ Icc 0 T, ∀ z ∈ V t, ∀ v : Vel, z + up v ∈ V t
  anti : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t → V t ⊆ V s
  meas : MeasurableSet (field T V)
  thin : ∀ t ∈ Icc 0 T, ∀ z ∈ V t, Real.exp (‖im z‖^2/(2*G.θ)) ≤ E
  refl : ∀ t ∈ Icc 0 T, ∀ z ∈ V t, bar z ∈ V t
  c0 : ∀ t ∈ Icc 0 T, ∀ z ∈ V t, ∀ τ ∈ Ioo 0 t, 0 ≤ c τ z
  cint : ∀ t ∈ Icc 0 T, ∀ z ∈ V t, IntegrableOn (fun τ => c τ z) (Ioo 0 t)
  cle : ∀ t ∈ Icc 0 T, ∀ z ∈ V t, (∫ τ in Ioo 0 t, c τ z) ≤ Λ
  jump : ∀ t ∈ Icc 0 T, ∀ τ ∈ Ioo 0 t, ∀ f, Q τ f → (∀ z ∈ V τ, ‖f z‖ ≤ K) → ∀ z ∈ V t, ∀ q, ‖gap f z q‖ ≤ K*(c τ z*l q)
  near : ∀ t ∈ Icc 0 T, ∀ τ ∈ Ioo 0 t, ∀ f h, Q τ f → Q τ h → ∀ δ, (∀ z ∈ V τ, ‖f z - h z‖ ≤ δ) →
    ∀ z ∈ V t, ∀ q, ‖gap (fun z => f z - h z) z q‖ ≤ δ*(c τ z*l q)
  small₁ : E*(Real.exp (5*K)*K)*W*Λ ≤ 1
  small₂ : E*(Real.exp (13*K)*(K+1))*W*Λ ≤ 1/2
  lim : ∀ (u : ℕ → ℝ × ComplexVel → ℂ) (r : ℝ × ComplexVel → ℂ), (∀ n, Good T K V Q (u n)) →
    (∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ n, ∀ p ∈ field T V, ‖u n p - r p‖ ≤ ε n) → ∀ t ∈ Icc 0 T, Q t fun z => r (t,z)

variable {G : Gas} {T K E W Λ : ℝ} {l : Vel × Direction → ℝ} {V : ℝ → Set ComplexVel}
    {Q : ℝ → (ComplexVel → ℂ) → Prop} {c : ℝ → ComplexVel → ℝ} {r₀ : ComplexVel → ℂ} {r s : ℝ × ComplexVel → ℂ}

theorem joint_integrand (G : Gas) (hr : Measurable r) : Measurable (fun p : (ℝ × ComplexVel) × (Vel × Direction) =>
    (G.rate p.2 : ℂ) * G.bulk (p.1.2 + up (-p.2.1)) * net (fun z => r (p.1.1,z)) p.1.2 p.2) := by
  have h₁ : Measurable (fun p : (ℝ × ComplexVel) × (Vel × Direction) => (G.rate p.2 : ℂ)) :=
    Complex.measurable_ofReal.comp (G.rate_meas.comp measurable_snd)
  have h₂ : Measurable (fun p : (ℝ × ComplexVel) × (Vel × Direction) => G.bulk (p.1.2 + up (-p.2.1))) :=
    (G.bulk_cont.comp ((continuous_snd.comp continuous_fst).add (up_cont.comp (continuous_fst.neg.comp continuous_snd)))).measurable
  have hs (y : Vel × Direction → Vel) (hy : Continuous y) : Measurable (fun p : (ℝ × ComplexVel) × (Vel × Direction) => r (p.1.1,p.1.2 + up (y p.2))) :=
    hr.comp ((continuous_fst.comp continuous_fst).prodMk ((continuous_snd.comp continuous_fst).add (up_cont.comp (hy.comp continuous_snd)))).measurable
  have h₀ : Measurable (fun p : (ℝ × ComplexVel) × (Vel × Direction) => r (p.1.1,p.1.2)) := hr.comp measurable_fst
  have hg : Measurable (fun p : (ℝ × ComplexVel) × (Vel × Direction) => gap (fun z => r (p.1.1,z)) p.1.2 p.2) :=
    (((hs _ one_cont).add (hs _ two_cont)).sub h₀).sub (hs _ (continuous_fst.neg))
  exact (h₁.mul h₂).mul ((hs _ (continuous_fst.neg)).cexp.mul (hg.cexp.sub_const 1))

theorem N_joint (G : Gas) (hr : Measurable r) : Measurable (fun p : ℝ × ComplexVel => G.N (fun z => r (p.1,z)) p.2) := by
  have := Kinetic.Weak.sphere_prob
  exact ((joint_integrand G hr).stronglyMeasurable.integral_prod_right (ν := (volume : Measure Vel).prod sphereLaw)).measurable

theorem slice_time {β : Type*} [MeasurableSpace β] {Ψ : ℝ × ComplexVel → β} (h : Measurable Ψ) (z : ComplexVel) :
    Measurable fun τ : ℝ => Ψ (τ,z) := h.comp (measurable_id.prodMk measurable_const)

theorem N_time (G : Gas) (hr : Measurable r) (z : ComplexVel) : Measurable (fun τ : ℝ => G.N (fun z => r (τ,z)) z) :=
  slice_time (N_joint G hr) z

theorem step_meas (h : Frame G T K E W Λ l V Q c) (h0 : Measurable r₀) (hr : Measurable r) : Measurable (step G T V r₀ r) := by
  classical
  unfold step
  refine Measurable.ite h.meas ((h0.comp measurable_snd).add ?_) measurable_const
  have hi : Measurable (fun p : (ℝ × ComplexVel) × ℝ => (Ioc 0 p.1.1).indicator (fun τ => G.N (fun z => r (τ,z)) p.1.2) p.2) := by
    have hm : Measurable (fun p : (ℝ × ComplexVel) × ℝ => G.N (fun z => r (p.2,z)) p.1.2) :=
      (N_joint G hr).comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
    have hs : MeasurableSet {p : (ℝ × ComplexVel) × ℝ | p.2 ∈ Ioc 0 p.1.1} :=
      (measurableSet_lt measurable_const measurable_snd).inter (measurableSet_le measurable_snd (measurable_fst.comp measurable_fst))
    exact hm.indicator hs
  have h₁ := (hi.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))).measurable
  have e : (fun p : ℝ × ComplexVel => ∫ τ in Ioc 0 p.1, G.N (fun z => r (τ,z)) p.2) =
      fun p : ℝ × ComplexVel => ∫ τ, (Ioc 0 p.1).indicator (fun τ => G.N (fun z => r (τ,z)) p.2) τ :=
    funext fun p => (integral_indicator measurableSet_Ioc).symm
  rw [e]
  exact h₁

section
variable (h : Frame G T K E W Λ l V Q c)
include h

theorem frame_sub {t τ : ℝ} (ht : t ∈ Icc 0 T) (hτ : τ ∈ Ioo 0 t) : τ ∈ Icc 0 T ∧ V t ⊆ V τ :=
  have hτ' : τ ∈ Icc 0 T := ⟨hτ.1.le,hτ.2.le.trans ht.2⟩
  ⟨hτ',h.anti τ hτ' t ht hτ.2.le⟩

theorem frame_N (hr : Good T K V Q r) {t τ : ℝ} (ht : t ∈ Icc 0 T) (hτ : τ ∈ Ioo 0 t) {z : ComplexVel} (hz : z ∈ V t) :
    ‖G.N (fun z => r (τ,z)) z‖ ≤ E*(Real.exp (5*K)*K)*W * c τ z := by
  obtain ⟨hτ',hsub⟩ := frame_sub h ht hτ
  have hn : Near K (fun z => r (τ,z)) z := fun v => hr.bdd τ hτ' _ (hsub (h.shift t ht z hz v))
  refine (N_int h.load (hr.meas.comp measurable_prodMk_left) (h.thin t ht z hz) hn (h.c0 t ht z hz τ hτ)
    (ae_of_all _ (h.jump t ht τ hτ _ (hr.more τ hτ') (hr.bdd τ hτ') z hz))).2.trans (le_of_eq (by ring))

theorem frame_int (hr : Good T K V Q r) {t : ℝ} (ht : t ∈ Icc 0 T) {z : ComplexVel} (hz : z ∈ V t) :
    IntegrableOn (fun τ => G.N (fun z => r (τ,z)) z) (Ioc 0 t) := by
  rw [integrableOn_Ioc_iff_integrableOn_Ioo]
  have hm := N_time G hr.meas z
  exact ((h.cint t ht z hz).const_mul (E*(Real.exp (5*K)*K)*W)).mono' hm.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioo).mono fun τ hτ => frame_N h hr ht hτ hz)

theorem frame_diff (hr : Good T K V Q r) (hs : Good T K V Q s) {δ : ℝ} (hδ : ∀ p ∈ field T V, ‖r p - s p‖ ≤ δ) {t τ : ℝ}
    (ht : t ∈ Icc 0 T) (hτ : τ ∈ Ioo 0 t) {z : ComplexVel} (hz : z ∈ V t) :
    ‖G.N (fun z => r (τ,z)) z - G.N (fun z => s (τ,z)) z‖ ≤ E*(Real.exp (13*K)*(K+1))*W*δ * c τ z := by
  obtain ⟨hτ',hsub⟩ := frame_sub h ht hτ
  have hn : Near K (fun z => r (τ,z)) z := fun v => hr.bdd τ hτ' _ (hsub (h.shift t ht z hz v))
  have hn' : Near K (fun z => s (τ,z)) z := fun v => hs.bdd τ hτ' _ (hsub (h.shift t ht z hz v))
  have hd : ∀ z ∈ V τ, ‖r (τ,z) - s (τ,z)‖ ≤ δ := fun z hz => hδ (τ,z) ⟨hτ',hz⟩
  have hn₂ : Near δ (fun z => r (τ,z) - s (τ,z)) z := fun v => hd _ (hsub (h.shift t ht z hz v))
  refine (N_diff h.load (hr.meas.comp measurable_prodMk_left) (hs.meas.comp measurable_prodMk_left) (h.thin t ht z hz) hn hn' hn₂
    (h.c0 t ht z hz τ hτ) (ae_of_all _ (h.jump t ht τ hτ _ (hr.more τ hτ') (hr.bdd τ hτ') z hz))
    (ae_of_all _ (h.jump t ht τ hτ _ (hs.more τ hτ') (hs.bdd τ hτ') z hz))
    (ae_of_all _ (h.near t ht τ hτ _ _ (hr.more τ hτ') (hs.more τ hτ') δ hd z hz))).trans (le_of_eq (by ring))

/-- The solution of the integrated equation. -/
theorem frame_solution {K₀ : ℝ} (hK : K₀ + 1 ≤ K) (hE : 0 ≤ E) (hm : Measurable r₀) (hb : ∀ t ∈ Icc 0 T, ∀ z ∈ V t, ‖r₀ z‖ ≤ K₀)
    (hsym : ∀ t ∈ Icc 0 T, ∀ z ∈ V t, r₀ (bar z) = conj (r₀ z)) (hQ : ∀ t ∈ Icc 0 T, Q t r₀)
    (hstep : ∀ r, Good T K V Q r → ∀ t ∈ Icc 0 T, Q t fun z => step G T V r₀ r (t,z)) :
    ∃ r, Good T K V Q r ∧ ∀ t ∈ Icc 0 T, ∀ z ∈ V t, r (t,z) = r₀ z + ∫ τ in Ioc 0 t, G.N (fun z => r (τ,z)) z := by
  have hW := h.load.w0
  have hstart : Good T K V Q fun p => r₀ p.2 := ⟨hm.comp measurable_snd,fun t ht z hz => (hb t ht z hz).trans (by linarith),
    hsym,fun t ht => hQ t ht⟩
  have hinc (r) (hr : Good T K V Q r) (p : ℝ × ComplexVel) (hp : p ∈ field T V) : ‖step G T V r₀ r p - r₀ p.2‖ ≤ 1 := by
    obtain ⟨ht,hz⟩ := hp
    have hK0 : 0 ≤ K := (norm_nonneg _).trans (hr.bdd _ ht _ hz)
    rw [step,if_pos ⟨ht,hz⟩,add_sub_cancel_left,integral_Ioc_eq_integral_Ioo]
    refine (norm_integral_le_of_norm_le ((h.cint _ ht _ hz).const_mul (E*(Real.exp (5*K)*K)*W))
      ((ae_restrict_mem measurableSet_Ioo).mono fun τ hτ => frame_N h hr ht hτ hz)).trans ?_
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (h.cle _ ht _ hz) (by positivity)).trans h.small₁
  have hkeep (r) (hr : Good T K V Q r) : Good T K V Q (step G T V r₀ r) := by
    refine ⟨step_meas h hm hr.meas,fun t ht z hz => ?_,fun t ht z hz => ?_,hstep r hr⟩
    · have h₁ := hinc r hr (t,z) ⟨ht,hz⟩
      have h₂ := norm_le_norm_add_norm_sub' (step G T V r₀ r (t,z)) (r₀ z)
      have h₃ := hb t ht z hz
      simp only at h₁
      linarith
    · rw [step,if_pos ⟨ht,h.refl t ht z hz⟩,step,if_pos ⟨ht,hz⟩,map_add,hsym t ht z hz]
      congr 1
      simp only
      rw [← integral_conj]
      refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ => ?_
      have hτ' : τ ∈ Icc 0 T := ⟨hτ.1.le,hτ.2.trans ht.2⟩
      refine N_bar G fun v => ?_
      have h₄ := hr.sym τ hτ' (z + up v) (h.anti τ hτ' t ht hτ.2 (h.shift t ht z hz v))
      rwa [bar_shift] at h₄
  have hcont (r s) (hr : Good T K V Q r) (hs : Good T K V Q s) (δ : ℝ) (hd : ∀ p ∈ field T V, ‖r p - s p‖ ≤ δ)
      (p : ℝ × ComplexVel) (hp : p ∈ field T V) : ‖step G T V r₀ r p - step G T V r₀ s p‖ ≤ δ/2 := by
    obtain ⟨ht,hz⟩ := hp
    have hK0 : 0 ≤ K := (norm_nonneg _).trans (hr.bdd _ ht _ hz)
    have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hd p ⟨ht,hz⟩)
    rw [step,step,if_pos ⟨ht,hz⟩,if_pos ⟨ht,hz⟩,add_sub_add_left_eq_sub,
      ← integral_sub (frame_int h hr ht hz) (frame_int h hs ht hz),integral_Ioc_eq_integral_Ioo]
    refine (norm_integral_le_of_norm_le ((h.cint _ ht _ hz).const_mul (E*(Real.exp (13*K)*(K+1))*W*δ))
      ((ae_restrict_mem measurableSet_Ioo).mono fun τ hτ => frame_diff h hr hs hd ht hτ hz)).trans ?_
    rw [integral_const_mul]
    have h₁ := mul_le_mul_of_nonneg_left (h.cle _ ht _ hz) (show 0 ≤ E*(Real.exp (13*K)*(K+1))*W*δ by positivity)
    have h₂ := mul_le_mul_of_nonneg_left h.small₂ hδ0
    linarith
  have hclose (u : ℕ → ℝ × ComplexVel → ℂ) (r : ℝ × ComplexVel → ℂ) (hu : ∀ n, Good T K V Q (u n)) (hr0 : ∀ p ∉ field T V, r p = 0)
      (he : ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ n, ∀ p ∈ field T V, ‖u n p - r p‖ ≤ ε n) : Good T K V Q r := by
    obtain ⟨ε,hε,hn⟩ := he
    have hpt (p) (hp : p ∈ field T V) : Tendsto (fun n => u n p) atTop (𝓝 (r p)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (fun n => norm_nonneg _) (fun n => hn n p hp) hε
    refine ⟨?_,fun t ht z hz => ?_,fun t ht z hz => ?_,h.lim u r hu ⟨ε,hε,hn⟩⟩
    · refine measurable_of_tendsto_metrizable (f := fun n => (field T V).indicator (u n)) (fun n => (hu n).meas.indicator h.meas)
        (tendsto_pi_nhds.mpr fun p => ?_)
      by_cases hp : p ∈ field T V
      · simp only [indicator_of_mem hp]
        exact hpt p hp
      · simp only [indicator_of_notMem hp,hr0 p hp]
        exact tendsto_const_nhds
    · exact le_of_tendsto (hpt (t,z) ⟨ht,hz⟩).norm (Eventually.of_forall fun n => (hu n).bdd t ht z hz)
    · have h₁ := hpt (t,bar z) ⟨ht,h.refl t ht z hz⟩
      have h₂ := (Complex.continuous_conj.tendsto _).comp (hpt (t,z) ⟨ht,hz⟩)
      refine tendsto_nhds_unique h₁ (h₂.congr fun n => ?_)
      exact ((hu n).sym t ht z hz).symm
  obtain ⟨r,hr,he⟩ := fixed_point (D := field T V) (G := Good T K V Q) (Φ := step G T V r₀) hstart hkeep
    (B := 1) (fun p hp => hinc _ hstart p hp) (fun r s hr hs δ hd p hp => hcont r s hr hs δ hd p hp) hclose
  refine ⟨r,hr,fun t ht z hz => ?_⟩
  have := he (t,z) ⟨ht,hz⟩
  rw [step,if_pos ⟨ht,hz⟩] at this
  exact this.symm

end

end Kinetic.Short
end
