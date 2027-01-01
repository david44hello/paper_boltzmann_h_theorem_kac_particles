module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacFreeMotor

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac.Free
open Weak
open Hard (cool cool_meas cool_abs cool_limit cool_nn cool_le)
open Flow (lev lev_pos lev_limit)

variable {γ A C θ : ℝ} {b : ℝ → ℝ} {g : Density} {u : Vel} {m : ℕ} {φ : Fin m → Density} {ψ : (Fin m → ℝ) → ℝ}
  {n : ℕ} {B : Kernel}

/-- For a fair rate the exchange can be undone. -/
theorem fair_current (hB : Fair B) (hψ : ContDiff ℝ 1 ψ) (hφ : ∀ i, IsTest (φ i)) {Q : Law (n+2)}
    (hQ : SymmetricProb Q) :
    current B ψ φ univ Q = (∫ q, rateAt B q.1 * shift ψ φ q * before Q q ∂fullLaw n)/2 := by
  obtain ⟨S,hS,hSb⟩ := shift_all hψ hφ
  obtain ⟨C,_,hC⟩ := fair_sides (n := n) hB
  obtain ⟨⟨i₁,_⟩,i₂,_⟩ := hC Q hQ.2.2.1
  have hsm := shift_meas (n := n) hψ hφ
  have j₁ : Integrable (fun q => rateAt B q.1 * shift ψ φ q * before Q q) (fullLaw n) :=
    (i₁.bdd_mul (c := S) hsm.aestronglyMeasurable (ae_of_all _ (hSb n))).congr (ae_of_all _ fun q => by dsimp only; ring)
  have j₂ : Integrable (fun q => rateAt B q.1 * shift ψ φ q * after Q q) (fullLaw n) :=
    (i₂.bdd_mul (c := S) hsm.aestronglyMeasurable (ae_of_all _ (hSb n))).congr (ae_of_all _ fun q => by dsimp only; ring)
  have e₁ : (∫ q, (univ : Set Collision).indicator (fun _ => 1) q.1 *
      (rateAt B q.1 * (before Q q - after Q q) * shift ψ φ q) ∂fullLaw n) =
      (∫ q, rateAt B q.1 * shift ψ φ q * before Q q ∂fullLaw n) -
        ∫ q, rateAt B q.1 * shift ψ φ q * after Q q ∂fullLaw n := by
    rw [← integral_sub j₁ j₂]
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    simp only [indicator_univ,one_mul]
    ring
  have e₂ : (∫ q, rateAt B q.1 * shift ψ φ q * after Q q ∂fullLaw n) =
      -∫ q, rateAt B q.1 * shift ψ φ q * before Q q ∂fullLaw n := by
    have := integral_map (μ := fullLaw n) exchange_preserving.measurable.aemeasurable
      (f := fun q => rateAt B q.1 * shift ψ φ q * after Q q)
      (by rw [exchange_preserving.map_eq]; exact j₂.aestronglyMeasurable)
    rw [exchange_preserving.map_eq] at this
    rw [this,← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [after_reverse Q,after_reverse (fun V => cyl ψ φ (cloud V))] with q h₁ h₂
    rw [hB.reverse,h₁,shift,h₂,before_reverse,shift]
    ring
  rw [current,e₁,e₂]
  ring

theorem push_meas (hb : Measurable b) (hψ : ContDiff ℝ 1 ψ) (hφ : ∀ i, IsTest (φ i)) {P : ℝ → Law (n+2)}
    (hP : Measurable (Function.uncurry P)) : Measurable (fun τ => push γ b ψ φ (P τ)) := by
  haveI := full_sigma (n := n)
  have hm : Measurable (fun x : ℝ × (Collision × State n) => rateAt (power γ b) x.2.1 * shift ψ φ x.2 *
      before (P x.1) x.2) :=
    (((rate_meas hb).comp (measurable_fst.comp measurable_snd)).mul ((shift_meas hψ hφ).comp measurable_snd)).mul
      (joint_before hP)
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := fullLaw n)).measurable.div_const 2

/-- The weak equation for the full kernel, before the exchange. -/
theorem free_balance (hh : Kinetic.Hard γ b) {P : ℝ → Law (n+2)} (h : MasterAt (power γ b) P)
    (hS : ∀ t, 0 ≤ t → Sober g C (P t)) (hψ : ContDiff ℝ 1 ψ) (hφ : ∀ i, IsTest (φ i)) {s t : ℝ} (h0 : 0 ≤ s)
    (hst : s ≤ t) : (∫ V, P t V * cyl ψ φ (cloud V)) - (∫ V, P s V * cyl ψ φ (cloud V)) =
      ∫ τ in Ioc s t, push γ b ψ φ (P τ) := by
  obtain ⟨A,hA⟩ := ample_of_hard hh
  obtain ⟨hl,hu,⟨hb,_⟩,_,hb0⟩ := hh
  obtain ⟨U,a,hUm,ha,hUe⟩ := cool_systems hl hu hb hb0 h
  have hsym (r : ℝ) (hr : 0 ≤ r) := (hS r hr).sym
  have hUs (k : ℕ) (r : ℝ) (hr : 0 ≤ r) := ((hUm k).2 r hr).1
  obtain ⟨c,hc⟩ := cyl_bdd hψ hφ
  have hside (r : ℝ) (hr : 0 ≤ r) : Tendsto (fun k => ∫ V, U k r V * cyl ψ φ (cloud V)) atTop
      (𝓝 (∫ V, P r V * cyl ψ φ (cloud V))) := by
    have hcl := (cool_close ha (hsym r hr) hUe).mul_const c
    rw [zero_mul] at hcl
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) hcl
    rw [← integral_sub (observe_int (hUs k r hr) hψ hφ) (observe_int (hsym r hr) hψ hφ),← integral_mul_const]
    refine norm_integral_le_of_norm_le ((((hUs k r hr).2.2.1.sub (hsym r hr).2.2.1).abs).mul_const c)
      (ae_of_all _ fun V => ?_)
    rw [← sub_mul,norm_mul]
    exact mul_le_mul_of_nonneg_left (hc _) (abs_nonneg _)
  obtain ⟨w,hw,hW⟩ := push_int hA hψ hφ C
  let J (k : ℕ) (τ : ℝ) := current (rim γ b (lev k)) ψ φ univ (U k τ)
  have hbal (k : ℕ) : (∫ V, U k t V * cyl ψ φ (cloud V)) - (∫ V, U k s V * cyl ψ φ (cloud V)) =
      ∫ τ in Ioc s t, J k τ :=
    cyl_balance (hUs k) (weak_of_master (fair_rim hb hb0 (lev_pos k).le) (hUm k)) hψ hφ h0 hst
  -- the current of the restricted systems in terms of the full system
  let D (k : ℕ) (τ : ℝ) (q : Collision × State n) : ℝ := rateAt (power γ b) q.1 * shift ψ φ q *
    (a k * (cool ((k:ℝ)/2) (join q.1.1 q.2) * before (P τ) q))
  have hJ : ∀ᶠ k in atTop, 0 ≤ a k ∧ a k ≤ 2 ∧ ∀ τ, 0 ≤ τ → J k τ = (∫ q, D k τ q ∂fullLaw n)/2 := by
    filter_upwards [hUe] with k hk
    refine ⟨hk.1,hk.2.1,fun τ hτ => ?_⟩
    change current (rim γ b (lev k)) ψ φ univ (U k τ) = _
    rw [fair_current (fair_rim hb hb0 (lev_pos k).le) hψ hφ (hUs k τ hτ)]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    have hU : before (U k τ) q = a k * (cool ((k:ℝ)/2) (join q.1.1 q.2) * before (P τ) q) := hk.2.2.1 τ _
    dsimp only [D]
    rw [hU]
    by_cases hq : cool ((k:ℝ)/2) (join q.1.1 q.2) = 0
    · rw [hq]
      ring
    · have hd : join q.1.1 q.2 0 - join q.1.1 q.2 1 = q.1.1.2 := by
        change q.1.1.1 + (1/2:ℝ) • q.1.1.2 - (q.1.1.1 - (1/2:ℝ) • q.1.1.2) = _
        module
      have := cool_rate (b := b) hl hu hk.2.2.2 hq (show (0 : Fin (n+2)) ≠ 1 by simp) q.1.2
      rw [hd] at this
      have hr : rateAt (rim γ b (lev k)) q.1 = rateAt (power γ b) q.1 := this
      rw [hr]
  have hDle (k : ℕ) (hk : 0 ≤ a k ∧ a k ≤ 2) (τ : ℝ) (hτ : 0 ≤ τ) (q : Collision × State n) :
      ‖D k τ q‖ ≤ 2 * |rateAt (power γ b) q.1 * shift ψ φ q * before (P τ) q| := by
    have hP0 : 0 ≤ before (P τ) q := (hsym τ hτ).2.1 _
    have h₁ : |a k * (cool ((k:ℝ)/2) (join q.1.1 q.2) * before (P τ) q)| ≤ 2 * before (P τ) q := by
      rw [abs_mul,abs_of_nonneg hk.1,abs_mul,abs_of_nonneg hP0]
      refine mul_le_mul hk.2 ?_ (by positivity) (by norm_num)
      exact mul_le_of_le_one_left hP0 (cool_abs _ _)
    dsimp only [D]
    rw [Real.norm_eq_abs,abs_mul,abs_mul (rateAt (power γ b) q.1 * shift ψ φ q),abs_of_nonneg hP0]
    calc _ ≤ |rateAt (power γ b) q.1 * shift ψ φ q| * (2 * before (P τ) q) :=
          mul_le_mul_of_nonneg_left h₁ (abs_nonneg _)
      _ = _ := by ring
  have hDm (k : ℕ) (τ : ℝ) (hτ : 0 ≤ τ) : AEStronglyMeasurable (D k τ) (fullLaw n) :=
    ((((rate_meas hb).comp measurable_fst).mul (shift_meas hψ hφ)).mul (measurable_const.mul
      (((cool_meas _).comp coord_meas).mul ((hsym τ hτ).1.comp coord_meas)))).aestronglyMeasurable
  have hlim : Tendsto (fun k => ∫ τ in Ioc s t, J k τ) atTop (𝓝 (∫ τ in Ioc s t, push γ b ψ φ (P τ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => w)
      (Eventually.of_forall fun k => (current_meas (fair_rim hb hb0 (lev_pos k).le).meas (hUm k).1 hψ hφ
        MeasurableSet.univ).aestronglyMeasurable) ?_ (integrable_const _) ?_
    · filter_upwards [hJ] with k hk
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
      have hτ0 : 0 ≤ τ := h0.trans hτ.1.le
      obtain ⟨i₁,i₂,_⟩ := hW n g (P τ) (hS τ hτ0)
      rw [hk.2.2 τ hτ0,Real.norm_eq_abs,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),div_le_iff₀ (by norm_num)]
      have := norm_integral_le_of_norm_le (i₁.abs.const_mul 2) (ae_of_all _ (hDle k ⟨hk.1,hk.2.1⟩ τ hτ0))
      rw [Real.norm_eq_abs,integral_const_mul] at this
      linarith
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
      have hτ0 : 0 ≤ τ := h0.trans hτ.1.le
      obtain ⟨i₁,_⟩ := hW n g (P τ) (hS τ hτ0)
      have h₁ : Tendsto (fun k => (∫ q, D k τ q ∂fullLaw n)/2) atTop (𝓝 (push γ b ψ φ (P τ))) := by
        refine Tendsto.div_const ?_ 2
        refine tendsto_integral_filter_of_dominated_convergence
          (fun q => 2 * |rateAt (power γ b) q.1 * shift ψ φ q * before (P τ) q|)
          (Eventually.of_forall fun k => hDm k τ hτ0) (hJ.mono fun k hk => ae_of_all _ (hDle k ⟨hk.1,hk.2.1⟩ τ hτ0))
          (i₁.abs.const_mul 2) (ae_of_all _ fun q => ?_)
        have hR : Tendsto (fun k : ℕ => (k:ℝ)/2) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)
        have h₂ : Tendsto (fun k : ℕ => cool ((k:ℝ)/2) (join q.1.1 q.2)) atTop (𝓝 1) :=
          tendsto_const_nhds.congr' ((cool_limit (join q.1.1 q.2) hR).mono fun k hk => hk.symm)
        have h₃ := (ha.mul (h₂.mul_const (before (P τ) q))).const_mul (rateAt (power γ b) q.1 * shift ψ φ q)
        simpa using h₃
      exact h₁.congr' (hJ.mono fun k hk => (hk.2.2 τ hτ0).symm)
  exact tendsto_nhds_unique (((hside t (h0.trans hst)).sub (hside s h0)).congr hbal) hlim

end Kinetic.Kac.Free
end
