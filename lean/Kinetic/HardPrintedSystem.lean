module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.HardPrintedFlow

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Printed.Build
open Kac Kac.Flow

variable {n : ℕ} {B : Kernel} {A : ℝ}

/-- The generator at a state where the gain and the density are finite. -/
theorem generator_value (hB : Rate B A) {g : State (n+2) → ℝ≥0∞} (hg : Measurable g) {V : State (n+2)} (h₁ : g V < ⊤)
    (h₂ : gainE B g V < ⊤) :
    (∀ i j : Fin (n+2), i < j → Integrable (fun σ => B (V i - V j) σ * ((g (jumpState i j V σ)).toReal - (g V).toReal)) sphereLaw) ∧
    generator B (fun W => (g W).toReal) V = (gainE B g V).toReal - (gainE B (fun _ => 1) V).toReal * (g V).toReal := by
  have hn : (0:ℝ) < (n:ℝ)+1 := by positivity
  have hc : ENNReal.ofReal (1/((n:ℝ)+1)) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have fin {k : State (n+2) → ℝ≥0∞} (hk : Measurable k) (h : gainE B k V < ⊤) (i j : Fin (n+2)) :
      (if i < j then pairGain B k i j V else 0) < ⊤ := by
    rw [gainE_pairs hB hk] at h
    have h' : (∑ i, ∑ j, if i < j then pairGain B k i j V else 0) < ⊤ := by
      by_contra hh
      rw [not_lt_top_iff.mp hh,ENNReal.top_mul hc] at h
      exact lt_irrefl _ h
    exact (ENNReal.sum_lt_top.mp ((ENNReal.sum_lt_top.mp h') i (Finset.mem_univ i))) j (Finset.mem_univ j)
  have real {k : State (n+2) → ℝ≥0∞} (hk : Measurable k) (h : gainE B k V < ⊤) :
      (gainE B k V).toReal = (∑ i, ∑ j, if i < j then (pairGain B k i j V).toReal else 0) / ((n:ℝ)+1) := by
    have hf := fin hk h
    rw [gainE_pairs hB hk,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),mul_one_div,
      ENNReal.toReal_sum fun i _ => (ENNReal.sum_lt_top.mpr fun j _ => hf i j).ne]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ENNReal.toReal_sum fun j _ => (hf i j).ne]
    exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
  have hone : gainE B (fun _ => 1) V < ⊤ := (rate_le hB V).trans_lt ENNReal.ofReal_lt_top
  have one (i j : Fin (n+2)) (hij : i < j) :
      Integrable (fun σ => B (V i - V j) σ * (g (jumpState i j V σ)).toReal) sphereLaw ∧
      (∫ σ, B (V i - V j) σ * (g (jumpState i j V σ)).toReal ∂sphereLaw) = (pairGain B g i j V).toReal := by
    have hm : Measurable fun σ : Direction => ENNReal.ofReal (B (V i - V j) σ) * g (jumpState i j V σ) :=
      (pair_integrand hB hg i j).comp measurable_prodMk_left
    have hfin : (∫⁻ σ, ENNReal.ofReal (B (V i - V j) σ) * g (jumpState i j V σ) ∂sphereLaw) < ⊤ := by
      have := fin hg h₂ i j
      rwa [if_pos hij] at this
    have e (σ : Direction) : (ENNReal.ofReal (B (V i - V j) σ) * g (jumpState i j V σ)).toReal = B (V i - V j) σ * (g (jumpState i j V σ)).toReal := by
      rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (hB.nn _ _)]
    have h₃ := integrable_toReal_of_lintegral_ne_top hm.aemeasurable hfin.ne
    refine ⟨h₃.congr (ae_of_all _ e),?_⟩
    rw [← integral_congr_ae (ae_of_all _ e),integral_toReal hm.aemeasurable (ae_lt_top hm hfin.ne)]
    rfl
  have two (i j : Fin (n+2)) (hij : i < j) :
      Integrable (fun σ => B (V i - V j) σ * (g V).toReal) sphereLaw ∧
      (∫ σ, B (V i - V j) σ * (g V).toReal ∂sphereLaw) = (pairGain B (fun _ => 1) i j V).toReal * (g V).toReal := by
    have hm : Measurable fun σ : Direction => ENNReal.ofReal (B (V i - V j) σ) :=
      (hB.meas.comp measurable_prodMk_left).ennreal_ofReal
    have hfin : (∫⁻ σ, ENNReal.ofReal (B (V i - V j) σ) ∂sphereLaw) < ⊤ := (hB.total _).trans_lt ENNReal.ofReal_lt_top
    have h₃ := integrable_toReal_of_lintegral_ne_top hm.aemeasurable hfin.ne
    have e (σ : Direction) : (ENNReal.ofReal (B (V i - V j) σ)).toReal = B (V i - V j) σ := ENNReal.toReal_ofReal (hB.nn _ _)
    have h₄ : Integrable (fun σ => B (V i - V j) σ) sphereLaw := h₃.congr (ae_of_all _ e)
    refine ⟨h₄.mul_const _,?_⟩
    rw [integral_mul_const,← integral_congr_ae (ae_of_all _ e),integral_toReal hm.aemeasurable (ae_lt_top hm hfin.ne)]
    simp only [pairGain,mul_one]
  have hsub (i j : Fin (n+2)) (hij : i < j) :
      Integrable (fun σ => B (V i - V j) σ * ((g (jumpState i j V σ)).toReal - (g V).toReal)) sphereLaw ∧
      (∫ σ, B (V i - V j) σ * ((g (jumpState i j V σ)).toReal - (g V).toReal) ∂sphereLaw) =
        (pairGain B g i j V).toReal - (pairGain B (fun _ => 1) i j V).toReal * (g V).toReal := by
    have e (σ : Direction) : B (V i - V j) σ * ((g (jumpState i j V σ)).toReal - (g V).toReal) =
        B (V i - V j) σ * (g (jumpState i j V σ)).toReal - B (V i - V j) σ * (g V).toReal := mul_sub _ _ _
    refine ⟨((one i j hij).1.sub (two i j hij).1).congr (ae_of_all _ fun σ => (e σ).symm),?_⟩
    simp_rw [e]
    rw [integral_sub (one i j hij).1 (two i j hij).1,(one i j hij).2,(two i j hij).2]
  refine ⟨fun i j hij => (hsub i j hij).1,?_⟩
  rw [real hg h₂,real measurable_const hone]
  unfold generator
  have hN : (((n+2 : ℕ) : ℝ) - 1) = (n:ℝ)+1 := by push_cast; ring
  rw [hN,div_mul_eq_mul_div,← sub_div]
  congr 1
  rw [Finset.sum_mul,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i < j
  · simp only [if_pos hij]; exact (hsub i j hij).2
  · simp only [if_neg hij]; simp

attribute [local irreducible] gainE law speed idle heat

/-- A function whose integrals over the states are at most one has a finite time integral at almost every state. -/
theorem time_finite {F : ℝ × State (n+2) → ℝ≥0∞} (hF : Measurable F) {t : ℝ} (h : ∀ s ∈ Ioc 0 t, (∫⁻ V, F (s,V)) ≤ 1) :
    ∀ᵐ V : State (n+2), (∫⁻ s in Ioc 0 t, F (s,V)) < ⊤ := by
  have h₁ : (∫⁻ V : State (n+2), ∫⁻ s in Ioc 0 t, F (s,V)) = ∫⁻ s in Ioc 0 t, ∫⁻ V, F (s,V) :=
    lintegral_lintegral_swap (f := fun V s => F (s,V)) (hF.comp measurable_swap).aemeasurable
  refine ae_lt_top hF.lintegral_prod_left' (ne_of_lt ?_)
  rw [h₁]
  refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioc h) ?_
  rw [setLIntegral_const,one_mul]
  exact measure_Ioc_lt_top

theorem gain_finite (hB : Rate B A) {Φ : ℝ → State (n+2) → ℝ≥0∞} (hΦ : Measurable fun x : ℝ × State (n+2) => Φ x.1 x.2)
    (hG : Measurable fun x : ℝ × State (n+2) => gainE B (Φ x.1) x.2) {t : ℝ} (h : ∀ s ∈ Ioc 0 t, (∫⁻ V, Φ s V) ≤ 1) :
    ∀ᵐ V : State (n+2), (∫⁻ s in Ioc 0 t, gainE B (Φ s) V) < ⊤ := by
  let k (x : ℝ) : ℝ≥0∞ := (ENNReal.ofReal (speed n A x))⁻¹
  have hk : Measurable k := speed_meas.ennreal_ofReal.inv
  have hkV : Measurable fun x : ℝ × State (n+2) => k (heat x.2) := hk.comp (heat_meas.comp measurable_snd)
  have hk0 (V : State (n+2)) : k (heat V) ≠ 0 := ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top
  have h₀ (V : State (n+2)) : ENNReal.ofReal (speed n A (heat V)) ≠ 0 := (ENNReal.ofReal_pos.mpr (speed_pos hB.pos _)).ne'
  have hkt (V : State (n+2)) : k (heat V) ≠ ⊤ := ENNReal.inv_ne_top.mpr (h₀ V)
  have h₁ := time_finite (F := fun x => k (heat x.2) * gainE B (Φ x.1) x.2) (hkV.mul hG) (t := t) fun s hs => by
    have e := exchange_all hB hk (hΦ.comp measurable_prodMk_left : Measurable fun V => Φ s V)
    refine (le_of_eq e).trans (le_trans (lintegral_mono fun V => ?_) (h s hs))
    have h₂ : gainE B (fun _ => 1) V * Φ s V ≤ ENNReal.ofReal (speed n A (heat V)) * Φ s V := mul_le_mul_left (rate_le hB V) _
    calc k (heat V) * (gainE B (fun _ => 1) V * Φ s V) ≤ k (heat V) * (ENNReal.ofReal (speed n A (heat V)) * Φ s V) := mul_le_mul_right h₂ _
      _ = Φ s V := by rw [← mul_assoc,ENNReal.inv_mul_cancel (h₀ V) ENNReal.ofReal_ne_top,one_mul]
  filter_upwards [h₁] with V hV
  have e : (∫⁻ s in Ioc 0 t, k (heat V) * gainE B (Φ s) V) = k (heat V) * ∫⁻ s in Ioc 0 t, gainE B (Φ s) V :=
    lintegral_const_mul' _ _ (hkt V)
  have hV' : k (heat V) * (∫⁻ s in Ioc 0 t, gainE B (Φ s) V) < ⊤ := e ▸ hV
  by_contra hh
  rw [not_lt_top_iff.mp hh,ENNReal.mul_top (hk0 V)] at hV'
  exact lt_irrefl _ hV'

/-- A family of functions with values in the extended half line that satisfies the equation without subtractions
is a solution of the master equation. -/
theorem master_of_law (hB : Rate B A) {Q : Law (n+2)} {Φ : ℝ → State (n+2) → ℝ≥0∞}
    (hΦ : Measurable fun x : ℝ × State (n+2) => Φ x.1 x.2) (hG : Measurable fun x : ℝ × State (n+2) => gainE B (Φ x.1) x.2)
    (hΦ1 : ∀ t, 0 ≤ t → (∫⁻ V, Φ t V) = 1) (hΦs : ∀ t (π : Equiv.Perm (Fin (n+2))) V, Φ t (V ∘ π) = Φ t V)
    (hΦ0 : ∀ V, Φ 0 V = ENNReal.ofReal (Q V))
    (heq : ∀ t, 0 ≤ t → ∀ V, Φ t V + ENNReal.ofReal (speed n A (heat V)) * (∫⁻ s in Ioc 0 t, Φ s V) =
      ENNReal.ofReal (Q V) + ((∫⁻ s in Ioc 0 t, gainE B (Φ s) V) + idle B A V * ∫⁻ s in Ioc 0 t, Φ s V)) :
    MasterAt B (fun t V => (Φ t V).toReal) := by
  have hΦt (t : ℝ) : Measurable (Φ t) := hΦ.comp measurable_prodMk_left
  have hfin {t : ℝ} (ht : 0 ≤ t) : ∀ᵐ V, Φ t V < ⊤ := ae_lt_top (hΦt t) (by rw [hΦ1 t ht]; exact ENNReal.one_ne_top)
  refine ⟨hΦ.ennreal_toReal,fun t ht => ?_⟩
  have hsym : SymmetricProb (fun V => (Φ t V).toReal) := by
    refine ⟨(hΦt t).ennreal_toReal,fun V => ENNReal.toReal_nonneg,
      integrable_toReal_of_lintegral_ne_top (hΦt t).aemeasurable (by rw [hΦ1 t ht]; exact ENNReal.one_ne_top),?_,
      fun π => ae_of_all _ fun V => congrArg ENNReal.toReal (hΦs t π V)⟩
    rw [integral_toReal (hΦt t).aemeasurable (hfin ht),hΦ1 t ht,ENNReal.toReal_one]
  have hX := time_finite (F := fun x => Φ x.1 x.2) hΦ (t := t) fun s hs => (hΦ1 s hs.1.le).le
  have hY := gain_finite hB hΦ hG (t := t) fun s hs => (hΦ1 s hs.1.le).le
  have hsl (V : State (n+2)) : Measurable fun s : ℝ => (s,V) := measurable_prodMk_right
  have s₁ (V : State (n+2)) : Measurable fun s => Φ s V := hΦ.comp (hsl V)
  have s₂ (V : State (n+2)) : Measurable fun s => gainE B (Φ s) V := hG.comp (hsl V)
  have good : ∀ᵐ V : State (n+2), ∀ᵐ s ∂volume.restrict (Ioc 0 t), Φ s V < ⊤ ∧ gainE B (Φ s) V < ⊤ := by
    filter_upwards [hX,hY] with V h₁ h₂
    exact (ae_lt_top (s₁ V) h₁.ne).and (ae_lt_top (s₂ V) h₂.ne)
  refine ⟨hsym,?_,?_⟩
  · filter_upwards [good] with V hV
    filter_upwards [hV] with s hs
    exact (generator_value hB (hΦt s) hs.1 hs.2).1
  · filter_upwards [good,hX,hY,hfin ht] with V hV h₁ h₂ h₃
    let r := (gainE B (fun _ => 1) V).toReal
    have hr : gainE B (fun _ => 1) V < ⊤ := (rate_le hB V).trans_lt ENNReal.ofReal_lt_top
    have m₁ := s₁ V
    have m₂ := s₂ V
    have hval : ∀ᵐ s ∂volume.restrict (Ioc 0 t), generator B (fun W => (Φ s W).toReal) V = (gainE B (Φ s) V).toReal - r * (Φ s V).toReal := by
      filter_upwards [hV] with s hs
      exact (generator_value hB (hΦt s) hs.1 hs.2).2
    have i₁ : Integrable (fun s => (gainE B (Φ s) V).toReal) (volume.restrict (Ioc 0 t)) := integrable_toReal_of_lintegral_ne_top m₂.aemeasurable h₂.ne
    have i₂ : Integrable (fun s => r * (Φ s V).toReal) (volume.restrict (Ioc 0 t)) :=
      (integrable_toReal_of_lintegral_ne_top m₁.aemeasurable h₁.ne).const_mul r
    refine ⟨(i₁.sub i₂).congr (hval.mono fun s hs => hs.symm),?_⟩
    rw [integral_congr_ae hval,integral_sub i₁ i₂,integral_const_mul,integral_toReal m₂.aemeasurable (hV.mono fun s h => h.2),
      integral_toReal m₁.aemeasurable (hV.mono fun s h => h.1)]
    have e := heq t ht V
    have hid : idle B A V < ⊤ := lt_of_le_of_lt (le_add_self.trans (rate_idle hB V).le) ENNReal.ofReal_lt_top
    have e₁ := congrArg ENNReal.toReal e
    have hΛ := congrArg ENNReal.toReal (rate_idle hB V)
    rw [ENNReal.toReal_add hr.ne hid.ne] at hΛ
    rw [ENNReal.toReal_add h₃.ne (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h₁.ne),ENNReal.toReal_mul,← hΛ,
      ENNReal.toReal_add ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr ⟨h₂.ne,ENNReal.mul_ne_top hid.ne h₁.ne⟩),
      ENNReal.toReal_add h₂.ne (ENNReal.mul_ne_top hid.ne h₁.ne),ENNReal.toReal_mul] at e₁
    change (Φ t V).toReal - (Φ 0 V).toReal = (∫⁻ s in Ioc 0 t, gainE B (Φ s) V).toReal - (gainE B (fun _ => 1) V).toReal * (∫⁻ s in Ioc 0 t, Φ s V).toReal
    rw [hΦ0 V]
    linarith

/-- Kac's master equation has a solution for each symmetric initial density. -/
theorem system_exists (hB : Rate B A) {Q : Law (n+2)} (hQ : Measurable Q) (h0 : ∀ V, 0 ≤ Q V) (hi : Integrable Q)
    (h1 : (∫ V, Q V) = 1) (hs : ∀ (π : Equiv.Perm (Fin (n+2))) V, Q (V ∘ π) = Q V) :
    ∃ P : ℝ → Law (n+2), MasterAt B P ∧ P 0 = Q := by
  have hq : Measurable fun V => ENNReal.ofReal (Q V) := hQ.ennreal_ofReal
  have hqs (π : Equiv.Perm (Fin (n+2))) (V) : ENNReal.ofReal (Q (V ∘ π)) = ENNReal.ofReal (Q V) := by rw [hs]
  have hq1 : (∫⁻ V, ENNReal.ofReal (Q V)) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ h0),h1,ENNReal.ofReal_one]
  refine ⟨_,master_of_law hB (Q := Q) (law_meas hB hq) (gain_joint hB hq) (fun t ht => (law_total hB hq ht).trans hq1)
    (law_perm hB hqs) (law_zero B A _) (fun t ht V => law_equation hB hq ht V),?_⟩
  funext V
  rw [law_zero]
  exact ENNReal.toReal_ofReal (h0 V)

end Kinetic.Printed.Build
end
