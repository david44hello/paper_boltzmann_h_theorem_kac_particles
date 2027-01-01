module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.NoCutMomentMain

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Printed
open Kac Kac.Flow Kac.Hard NoCut

/-! ### Lemma 14.1 as it is printed -/

/-- A solution of the master equation whose integral can be less than one. -/
def PartialMaster {N : ℕ} (B : Kernel) (F : ℝ → Law N) : Prop :=
  Measurable (Function.uncurry F) ∧ (∃ m : ℝ, 0 ≤ m ∧ m ≤ 1 ∧ ∀ t ≥ 0, (∫ V, F t V) = m) ∧
  ∀ t ≥ 0, (Measurable (F t) ∧ (∀ V, 0 ≤ F t V) ∧ Integrable (F t) ∧
      ∀ σ : Equiv.Perm (Fin N), ∀ᵐ V, F t (V ∘ σ) = F t V) ∧
    (∀ᵐ V : State N, ∀ᵐ s ∂volume.restrict (Ioc 0 t), ∀ i j : Fin N, i < j →
      Integrable (fun σ => B (V i - V j) σ * (F s (jumpState i j V σ) - F s V)) sphereLaw) ∧
    ∀ᵐ V : State N, IntegrableOn (fun s => generator B (F s) V) (Ioc 0 t) ∧
      F t V - F 0 V = ∫ s in Ioc 0 t, generator B (F s) V

/-- Lemma 14.1. The particles have the kernel |k|^γ min{b, n}, and the first state vanishes where the energy per
particle is larger than `E₁`. The constants depend only on `q`, the kernel and `E₁`. -/
def lemParticleMoments : Prop :=
  ∀ (γ : ℝ) (b : ℝ → ℝ), 0 < γ → γ ≤ 1 → Angular b → 0 < angularMoment b 2 → WeakSingularity b →
  ∀ q : ℝ, 2 < q → ∀ E₁ : ℝ, ∃ C : ℝ, ∃ n₀ : ℝ, 0 < n₀ ∧
    ∀ (N : ℕ) (hN : 2 ≤ N) (n : ℝ), n₀ ≤ n → ∀ F : ℝ → Law N, PartialMaster (hardCut γ b (ENNReal.ofReal n)) F →
      (∀ᵐ V : State N, (N : ℝ) * E₁ < ∑ i, ‖V i‖^2 → F 0 V = 0) →
      ∀ t > 0, (∫⁻ V : State N, ENNReal.ofReal (‖V ⟨0,by omega⟩‖ ^ q * F t V)) ≤
        ENNReal.ofReal (C * (1 + t ^ (-(q-2)/γ)))

/-- A solution with a positive integral becomes one with the integral one. -/
theorem partial_scaled {n : ℕ} {B : Kernel} {F : ℝ → Law (n+2)} (h : PartialMaster B F) {m : ℝ} (hm : 0 < m)
    (hF : ∀ t ≥ 0, (∫ V, F t V) = m) : MasterAt B fun t V => m⁻¹ * F t V := by
  have hg (s : ℝ) (V : State (n+2)) : generator B (fun V => m⁻¹ * F s V) V = m⁻¹ * generator B (F s) V := by
    unfold generator
    rw [← mul_div_assoc,Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i < j
    · simp only [if_pos hij]
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun σ => by ring)
    · simp only [if_neg hij,mul_zero]
  refine ⟨measurable_const.mul h.1,fun t ht => ?_⟩
  obtain ⟨⟨h₁,h₂,h₃,h₄⟩,h₅,h₆⟩ := h.2.2 t ht
  refine ⟨⟨measurable_const.mul h₁,fun V => mul_nonneg (inv_nonneg.mpr hm.le) (h₂ V),h₃.const_mul _,?_,fun π => ?_⟩,?_,?_⟩
  · rw [integral_const_mul,hF t ht,inv_mul_cancel₀ hm.ne']
  · filter_upwards [h₄ π] with V hV
    rw [hV]
  · filter_upwards [h₅] with V hV
    filter_upwards [hV] with s hs i j hij
    exact ((hs i j hij).const_mul m⁻¹).congr (ae_of_all _ fun σ => by ring)
  · filter_upwards [h₆] with V hV
    simp only [hg]
    refine ⟨hV.1.const_mul _,?_⟩
    rw [integral_const_mul,← hV.2]
    ring

/-- The printed Lemma 14.1. -/
theorem moments_printed : lemParticleMoments := by
  intro γ b hγ hγ₁ hb hb2 hw q hq E₁
  have h : Steep γ b := ⟨hγ.le,hγ₁,hb,hb2,hw⟩
  obtain ⟨C,r₀,hG⟩ := gains_hard h hγ E₁
  refine ⟨max (C q) 0,max r₀ 1,lt_of_lt_of_le one_pos (le_max_right _ _),fun N hN r hr F hF h0 t ht => ?_⟩
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hN
  have hr0 : 0 < r := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hr)
  obtain ⟨m,hm0,hm1,hmt⟩ := hF.2.1
  have hS (s : ℝ) (hs : 0 ≤ s) := (hF.2.2 s hs).1
  have hp : 0 ≤ t ^ (-(q-2)/γ) := Real.rpow_nonneg ht.le _
  rcases hm0.eq_or_lt with hz | hz
  · have h₁ : F t =ᵐ[volume] 0 := (integral_eq_zero_iff_of_nonneg (hS t ht.le).2.1 (hS t ht.le).2.2.1).mp
      ((hmt t ht.le).trans hz.symm)
    have h₂ : (∫⁻ V : State (n+2), ENNReal.ofReal (‖V ⟨0,by omega⟩‖ ^ q * F t V)) = 0 := by
      refine (lintegral_congr_ae ?_).trans lintegral_zero
      filter_upwards [h₁] with V hV
      rw [hV]
      simp
    rw [h₂]
    exact bot_le
  have hP := partial_scaled hF hz hmt
  have hPk : MasterAt (power γ (cap b r)) fun t V => m⁻¹ * F t V := by
    rwa [hardCut_cap ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hr0.le] at hP
  have hH : Herd (power γ (cap b r)) (maxwellian 1 0 1) fun t V => m⁻¹ * F t V :=
    herd_capped hγ.le hγ₁ (cap_meas hb.1 r) (fun θ _ => cap_top hr0.le θ) hPk one_pos
  -- the states with a larger energy have no mass at any time
  let Z : Set (State (n+2)) := (calmSet n E₁)ᶜ
  have hZm : MeasurableSet (calmSet n E₁) := measurableSet_le (by fun_prop) measurable_const
  have hl (s : ℝ) (hs : 0 ≤ s) : lawOf (fun V => m⁻¹ * F s V) Z = lawOf (fun V => m⁻¹ * F 0 V) Z := by
    have h₁ := hH.same (fun x => {x : Vel × ℝ | ((n+2 : ℕ) : ℝ) * E₁ < x.2}.indicator (fun _ => 1) x)
      (measurable_const.indicator (measurableSet_lt measurable_const measurable_snd)) s hs
    have e (Q : Law (n+2)) : (∫⁻ V, {x : Vel × ℝ | ((n+2 : ℕ) : ℝ) * E₁ < x.2}.indicator (fun _ => (1:ℝ≥0∞))
        (∑ i, V i,∑ i, ‖V i‖^2) ∂lawOf Q) = lawOf Q Z := by
      rw [← lintegral_indicator_one hZm.compl]
      refine lintegral_congr fun V => ?_
      by_cases hV : ((n+2 : ℕ) : ℝ) * E₁ < ∑ i, ‖V i‖^2
      · rw [indicator_of_mem (show (∑ i, V i,∑ i, ‖V i‖^2) ∈ {x : Vel × ℝ | ((n+2 : ℕ) : ℝ) * E₁ < x.2} from hV),
          indicator_of_mem (show V ∈ Z from not_le.mpr hV)]
        rfl
      · rw [indicator_of_notMem (show (∑ i, V i,∑ i, ‖V i‖^2) ∉ {x : Vel × ℝ | ((n+2 : ℕ) : ℝ) * E₁ < x.2} from hV),
          indicator_of_notMem (show V ∉ Z from fun h => hV (not_le.mp h))]
    rwa [e,e] at h₁
  have hz0 : lawOf (fun V => m⁻¹ * F 0 V) Z = 0 := by
    unfold lawOf
    rw [withDensity_apply _ hZm.compl]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [ae_restrict_of_ae h0,ae_restrict_mem hZm.compl] with V h₁ h₂
    rw [h₁ (not_le.mp h₂),mul_zero,ENNReal.ofReal_zero]
  have hgain := hG n (ENNReal.ofReal r) (fun t V => m⁻¹ * F t V) (ENNReal.ofReal_pos.mpr hr0)
    (ENNReal.ofReal_le_ofReal ((le_max_left _ _).trans hr)) (by unfold Moves; rw [if_neg ENNReal.ofReal_ne_top]; exact hP) q hq t ht
  have hfm : Measurable (fun V : State (n+2) => ENNReal.ofReal (‖V 0‖ ^ q)) := by fun_prop
  have hfull : (∫⁻ V in calmSet n E₁, ENNReal.ofReal (‖V 0‖ ^ q) ∂lawOf (fun V => m⁻¹ * F t V)) =
      ∫⁻ V, ENNReal.ofReal (‖V 0‖ ^ q) ∂lawOf (fun V => m⁻¹ * F t V) := by
    have h₁ := lintegral_add_compl (μ := lawOf (fun V => m⁻¹ * F t V)) (fun V : State (n+2) => ENNReal.ofReal (‖V 0‖ ^ q)) hZm
    have h₂ : (∫⁻ V in (calmSet n E₁)ᶜ, ENNReal.ofReal (‖V 0‖ ^ q) ∂lawOf (fun V => m⁻¹ * F t V)) = 0 :=
      setLIntegral_measure_zero _ _ ((hl t ht.le).trans hz0)
    rw [← h₁,h₂,add_zero]
  have hread : (∫⁻ V : State (n+2), ENNReal.ofReal (‖V ⟨0,by omega⟩‖ ^ q * F t V)) =
      ENNReal.ofReal m * ∫⁻ V, ENNReal.ofReal (‖V 0‖ ^ q) ∂lawOf (fun V => m⁻¹ * F t V) := by
    have hpm : Measurable (fun V : State (n+2) => ENNReal.ofReal (m⁻¹ * F t V)) := ((hS t ht.le).1.const_mul _).ennreal_ofReal
    unfold lawOf
    rw [lintegral_withDensity_eq_lintegral_mul _ hpm hfm,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun V => ?_
    have h₁ := (hS t ht.le).2.1 V
    rw [Pi.mul_apply,← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr hm0) h₁),← ENNReal.ofReal_mul hm0]
    congr 1
    change ‖V 0‖ ^ q * F t V = _
    field_simp
  rw [hread,← hfull]
  have h₁ : ENNReal.ofReal m ≤ 1 := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hm1
  calc _ ≤ 1 * gainBound γ C q t := mul_le_mul' h₁ hgain
    _ ≤ _ := by
      rw [one_mul]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))

end Kinetic.Printed
end
