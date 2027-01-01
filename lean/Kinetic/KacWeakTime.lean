module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacWeakFlux

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac
open Weak

variable {n m : ℕ} {γ θ C : ℝ} {b : ℝ → ℝ} {u : Vel} {φ : Fin m → Density} {ψ : (Fin m → ℝ) → ℝ}
  {r : ℝ≥0∞} {B : Kernel} {g : Density} {P : ℝ → Law (n+2)}

theorem cut_eq (γ : ℝ) (b : ℝ → ℝ) (hr : r ≠ ⊤) (z : Collision) : rateAt (cutoff γ b r) z =
    min (‖z.1.2‖^γ) r.toReal * min (max 0 (b (impact z))) r.toReal := by
  simp only [rateAt,cutoff,if_neg hr]
  rfl

theorem cut_meas (γ : ℝ) (hb : Measurable b) (hr : r ≠ ⊤) :
    Measurable (Function.uncurry (cutoff γ b r)) := by
  have hi : Measurable (fun p : Vel × Direction => impact (((0:Vel),p.1),p.2)) :=
    impact_meas.comp (by fun_prop)
  have he : Function.uncurry (cutoff γ b r) = fun p : Vel × Direction =>
      min (‖p.1‖^γ) r.toReal * min (max 0 (b (impact (((0:Vel),p.1),p.2)))) r.toReal := by
    funext p
    exact cut_eq γ b hr (((0:Vel),p.1),p.2)
  rw [he]
  have hn : Measurable (fun p : Vel × Direction => ‖p.1‖^γ) := by fun_prop
  exact (hn.min measurable_const).mul ((measurable_const.max (hb.comp hi)).min measurable_const)

theorem cut_nn (γ : ℝ) (b : ℝ → ℝ) (hr : r ≠ ⊤) (z : Collision) : 0 ≤ rateAt (cutoff γ b r) z := by
  rw [cut_eq γ b hr]
  exact mul_nonneg (le_min (Real.rpow_nonneg (norm_nonneg _) _) ENNReal.toReal_nonneg)
    (le_min (le_max_left _ _) ENNReal.toReal_nonneg)

theorem cut_le (γ : ℝ) (b : ℝ → ℝ) (hr : r ≠ ⊤) (z : Collision) :
    rateAt (cutoff γ b r) z ≤ rateAt (power γ b) z := by
  rw [cut_eq γ b hr]
  exact mul_le_mul (min_le_left _ _) (min_le_left _ _)
    (le_min (le_max_left _ _) ENNReal.toReal_nonneg) (Real.rpow_nonneg (norm_nonneg _) _)

theorem cut_calm (hr : r ≠ ⊤) {M : ℕ} (hM : (M:ℝ) ≤ r.toReal) {z : Collision} (hz : z ∈ lull γ b M) :
    rateAt (cutoff γ b r) z = rateAt (power γ b) z := by
  rw [cut_eq γ b hr,min_eq_left (hz.1.trans hM),min_eq_left (hz.2.trans hM)]
  rfl

theorem cloud_perm (π : Equiv.Perm (Fin (n+2))) (V : State (n+2)) : cloud (V ∘ π) = cloud V := by
  apply Subtype.ext
  change empirical (V ∘ π) = empirical V
  unfold empirical
  congr 1
  exact Equiv.sum_comp π fun i => Measure.dirac (V i)

/-- The rate of change of a functional through a set of collisions. -/
def current (B : Kernel) (ψ : (Fin m → ℝ) → ℝ) (φ : Fin m → Density) (S : Set Collision)
    (Q : Law (n+2)) : ℝ :=
  (∫ q, S.indicator (fun _ => 1) q.1 * (rateAt B q.1 * (before Q q - after Q q) * shift ψ φ q) ∂fullLaw n)/4

theorem observe_int {Q : Law (n+2)} (hQ : SymmetricProb Q) (hψ : ContDiff ℝ 1 ψ) (hφ : ∀ i, IsTest (φ i)) :
    Integrable (fun V => Q V * cyl ψ φ (cloud V)) := by
  obtain ⟨c,hc⟩ := cyl_bdd hψ hφ
  exact hQ.2.2.1.mul_bdd (c := c) (observable_meas hψ hφ).aestronglyMeasurable (ae_of_all _ fun V => hc _)

/-- The weak equation for a function of finitely many averages. No power of the number remains. -/
theorem cyl_balance (hs : ∀ t, 0 ≤ t → SymmetricProb (P t)) (hW : WeakMaster B P)
    (hψ : ContDiff ℝ 1 ψ) (hφ : ∀ i, IsTest (φ i)) {s t : ℝ} (h0 : 0 ≤ s) (hst : s ≤ t) :
    (∫ V, P t V * cyl ψ φ (cloud V)) - (∫ V, P s V * cyl ψ φ (cloud V)) =
      ∫ τ in Ioc s t, current B ψ φ univ (P τ) := by
  obtain ⟨c,hc⟩ := cyl_bdd hψ hφ
  have h := hW (fun V => cyl ψ φ (cloud V)) (observable_meas hψ hφ) ⟨c,fun V => hc _⟩
    (fun π V => by rw [cloud_perm]) s t h0 hst
  rw [← integral_sub (observe_int (hs t (h0.trans hst)) hψ hφ) (observe_int (hs s h0) hψ hφ)]
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun V => ?_)) (h.trans ?_)
  · dsimp only
    ring
  · rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun τ => ?_)
    dsimp only [current]
    rw [← integral_const_mul,← integral_div]
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    simp only [indicator_univ,one_mul,shift]
    ring

/-- One bound for the current through any symmetric set. -/
theorem current_bound (hl : -4 ≤ γ) (hu : γ < 0) (hb : Angular b) (hψ : ContDiff ℝ 1 ψ)
    (hφ : ∀ i, IsTest (φ i)) : ∃ A, 0 ≤ A ∧ ∀ (n : ℕ) (r : ℝ≥0∞) (Q : Law (n+2)), r ≠ ⊤ → SymmetricProb Q →
      productionN (cutoff γ b r) Q < ⊤ → ∀ S, MeasurableSet S → (∀ z, reverseCollision z ∈ S ↔ z ∈ S) →
      ∀ w, 0 ≤ w → heavy (load γ b φ S) Q ≤ ENNReal.ofReal w →
      Integrable (fun q => S.indicator (fun _ => 1) q.1 *
        (rateAt (cutoff γ b r) q.1 * (before Q q - after Q q) * shift ψ φ q)) (fullLaw n) ∧
      |current (cutoff γ b r) ψ φ S Q| ≤ A * Real.sqrt w * Real.sqrt (productionN (cutoff γ b r) Q).toReal := by
  obtain ⟨M,hM,h⟩ := tests_bound hφ
  obtain ⟨A,hA,_,hA'⟩ := coarse_step hψ M
  refine ⟨A * Real.sqrt 8,by positivity,fun n r Q hr hQ hD S hS hs w hw hW => ?_⟩
  obtain ⟨hi,hle⟩ := herd_flux hl hu hb hφ (cut_meas γ hb.1 hr) (cut_nn γ b hr) (cut_le γ b hr) hQ hS hs
    (shift_meas hψ hφ) hA (shift_bound hM h hA') hD hw hW
  refine ⟨hi,?_⟩
  rw [current,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 4),div_le_iff₀ (by norm_num)]
  refine (abs_integral_le_integral_abs.trans hle).trans ?_
  rw [Real.sqrt_mul (by norm_num)]
  have : 0 ≤ A * (Real.sqrt 8 * Real.sqrt w) * Real.sqrt (productionN (cutoff γ b r) Q).toReal := by positivity
  nlinarith

theorem joint_before (hP : Measurable (Function.uncurry P)) :
    Measurable (fun x : ℝ × (Collision × State n) => before (P x.1) x.2) :=
  hP.comp (measurable_fst.prodMk (coord_meas.comp measurable_snd))

theorem joint_after (hP : Measurable (Function.uncurry P)) :
    Measurable (fun x : ℝ × (Collision × State n) => after (P x.1) x.2) :=
  hP.comp (measurable_fst.prodMk (coord_after.comp measurable_snd))

theorem rate_joint {X : Type*} [MeasurableSpace X] (hB : Measurable (Function.uncurry B)) :
    Measurable (fun x : X × (Collision × State n) => rateAt B x.2.1) :=
  hB.comp (show Measurable (fun x : X × (Collision × State n) => (x.2.1.1.2,x.2.1.2)) by fun_prop)

theorem productionN_meas (hB : Measurable (Function.uncurry B)) (hP : Measurable (Function.uncurry P)) :
    Measurable (fun τ => productionN B (P τ)) := by
  haveI := full_sigma (n := n)
  have he (τ : ℝ) : productionN B (P τ) =
      (∫⁻ q, diss (rateAt B q.1) (after (P τ) q) (before (P τ) q) ∂fullLaw n) / 4 :=
    production_join hB (hP.comp measurable_prodMk_left)
  simp only [he]
  exact (Measurable.lintegral_prod_right' (ν := fullLaw n)
    (measurable_diss (rate_joint hB) (joint_after hP) (joint_before hP))).div_const 4

theorem current_meas (hB : Measurable (Function.uncurry B)) (hP : Measurable (Function.uncurry P))
    (hψ : ContDiff ℝ 1 ψ) (hφ : ∀ i, IsTest (φ i)) {S : Set Collision} (hS : MeasurableSet S) :
    Measurable (fun τ => current B ψ φ S (P τ)) := by
  haveI := full_sigma (n := n)
  have hm : Measurable (fun x : ℝ × (Collision × State n) => S.indicator (fun _ => (1:ℝ)) x.2.1 *
      (rateAt B x.2.1 * (before (P x.1) x.2 - after (P x.1) x.2) * shift ψ φ x.2)) :=
    ((measurable_const.indicator hS).comp (measurable_fst.comp measurable_snd)).mul
      (((rate_joint hB).mul ((joint_before hP).sub (joint_after hP))).mul
        ((shift_meas hψ hφ).comp measurable_snd))
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := fullLaw n)).measurable.div_const 4

/-- The production over the whole time is bounded. -/
theorem spent (hH : Herd B g P) (hL : Level g C (P 0)) {s t : ℝ} (h0 : 0 ≤ s) (hst : s ≤ t) :
    (∫⁻ τ in Ioc s t, productionN B (P τ)) ≤ ENNReal.ofReal C :=
  (le_add_self.trans (hH.drop s t h0 hst)).trans (herd_sober hH hL h0).level.1

/-- A current that the root of the production controls has a small integral. -/
theorem current_time (hB : Measurable (Function.uncurry B)) (hH : Herd B g P) (hL : Level g C (P 0))
    {f : ℝ → ℝ} (hf : Measurable f) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ τ, 0 ≤ τ → productionN B (P τ) < ⊤ → |f τ| ≤ a * Real.sqrt (productionN B (P τ)).toReal)
    {s t : ℝ} (h0 : 0 ≤ s) (hst : s ≤ t) :
    IntegrableOn f (Ioc s t) ∧ |∫ τ in Ioc s t, f τ| ≤ a * Real.sqrt |C| * Real.sqrt (t-s) := by
  have hm := productionN_meas hB hH.meas
  have hfin : (∫⁻ τ in Ioc s t, productionN B (P τ)) ≠ ⊤ :=
    ((spent hH hL h0 hst).trans_lt ENNReal.ofReal_lt_top).ne
  have hD : IntegrableOn (fun τ => (productionN B (P τ)).toReal) (Ioc s t) :=
    integrable_toReal_of_lintegral_ne_top hm.aemeasurable hfin
  have hle : ∀ᵐ τ ∂volume.restrict (Ioc s t), ‖f τ‖ ≤ a * Real.sqrt (productionN B (P τ)).toReal := by
    filter_upwards [ae_lt_top hm hfin,ae_restrict_mem measurableSet_Ioc] with τ h₁ h₂
    exact h τ (h0.trans h₂.1.le) h₁
  have hg := (root_int hD).const_mul a
  refine ⟨hg.mono' hf.aestronglyMeasurable hle,?_⟩
  have h₁ := norm_integral_le_of_norm_le hg hle
  rw [Real.norm_eq_abs,integral_const_mul] at h₁
  refine h₁.trans ?_
  have h₂ := root_integral hst hD fun _ => ENNReal.toReal_nonneg
  have h₃ : (∫ τ in Ioc s t, (productionN B (P τ)).toReal) ≤ |C| := by
    rw [integral_toReal hm.aemeasurable (ae_lt_top hm hfin)]
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top (spent hH hL h0 hst)).trans ?_
    rw [ENNReal.toReal_ofReal']
    exact max_le (le_abs_self C) (abs_nonneg C)
  calc a * ∫ τ in Ioc s t, Real.sqrt (productionN B (P τ)).toReal
      ≤ a * (Real.sqrt (t-s) * Real.sqrt |C|) := mul_le_mul_of_nonneg_left
        (h₂.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h₃) (Real.sqrt_nonneg _))) ha
    _ = _ := by ring

/-- The functionals of the empirical measure are equicontinuous in the time, uniformly in the
number of the particles and in the cut-off. -/
theorem cyl_modulus (hl : -4 ≤ γ) (hu : γ < 0) (hb : Angular b) (u : Vel) (θ C : ℝ)
    (hψ : ContDiff ℝ 1 ψ) (hφ : ∀ i, IsTest (φ i)) : ∃ L, 0 ≤ L ∧
    ∀ (n : ℕ) (r : ℝ≥0∞) (P : ℝ → Law (n+2)), r < ⊤ → Herd (cutoff γ b r) (maxwellian 1 u θ) P →
      WeakMaster (cutoff γ b r) P → Level (maxwellian 1 u θ) C (P 0) → ∀ s t, 0 ≤ s → s ≤ t →
      |(∫ V, P t V * cyl ψ φ (cloud V)) - ∫ V, P s V * cyl ψ φ (cloud V)| ≤ L * Real.sqrt (t-s) := by
  obtain ⟨A,hA,h⟩ := current_bound hl hu hb hψ hφ
  obtain ⟨w,hw,hW⟩ := weight_whole hl hu hb hφ C
  refine ⟨A * Real.sqrt w * Real.sqrt |C|,by positivity,fun n r P hr hH hM hL s t h0 hst => ?_⟩
  rw [cyl_balance hH.sym hM hψ hφ h0 hst]
  refine (current_time (cut_meas γ hb.1 hr.ne) hH hL (current_meas (cut_meas γ hb.1 hr.ne) hH.meas hψ hφ
    MeasurableSet.univ) (by positivity) (fun τ hτ hD => ?_) h0 hst).2
  exact (h n r (P τ) hr.ne (hH.sym τ hτ) hD univ MeasurableSet.univ (fun z => by simp) w hw
    (hW n _ _ (herd_sober hH hL hτ) univ)).2

end Kinetic.Kac
end
