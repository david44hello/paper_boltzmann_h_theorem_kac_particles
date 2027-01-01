module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacFlowBase
public import Kinetic.KacFlowScalar
public import Kinetic.Exchange
public import Kinetic.MaxwellMoments

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac.Flow
open Tail
variable {n : ℕ} {B : Kernel}

/-! What a collision does not change -/

/-- The sum of the velocities and the sum of their squares. -/
def inv (V : State (n+2)) : Vel × ℝ := (∑ i, V i, ∑ i, ‖V i‖^2)

theorem inv_meas : Measurable (inv : State (n+2) → Vel × ℝ) := by
  unfold inv
  fun_prop

theorem inv_after (q : Collision × State n) :
    inv (join (q.1.1.1, ‖q.1.1.2‖ • q.1.2.val) q.2) = inv (join q.1.1 q.2) := by
  have h := particle_jump_inv (0 : Fin (n+2)) 1 (by simp) (join q.1.1 q.2) q.1.2
  rw [jump_join] at h
  exact Prod.ext h.1 h.2

theorem inv_perm (π : Equiv.Perm (Fin (n+2))) (V : State (n+2)) : inv (V ∘ π) = inv V :=
  Prod.ext (Equiv.sum_comp π V) (Equiv.sum_comp π fun i => ‖V i‖^2)

/-- The product of Maxwellians in terms of these sums. -/
def gibbs (N : ℕ) (u : Vel) (θ : ℝ) (x : Vel × ℝ) : ℝ :=
  (1 * (2 * Real.pi * θ) ^ (-3/2 : ℝ)) ^ N * Real.exp (-(x.2 - 2 * inner ℝ x.1 u + N * ‖u‖^2) / (2*θ))

theorem tensor_inv (u : Vel) (θ : ℝ) (V : State (n+2)) :
    tensor (maxwellian 1 u θ) (n+2) V = gibbs (n+2) u θ (inv V) := by
  unfold tensor maxwellian gibbs inv
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,← Real.exp_sum]
  congr 2
  rw [← Finset.sum_div]
  congr 1
  have hh (i : Fin (n+2)) : -‖V i - u‖^2 = -(‖V i‖^2 - 2 * inner ℝ (V i) u + ‖u‖^2) := by rw [norm_sub_sq_real]
  simp_rw [hh]
  rw [Finset.sum_neg_distrib,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,sum_inner]
  simp

theorem tensor_pos {N : ℕ} {u : Vel} {θ : ℝ} (hθ : 0 < θ) (V : State N) : 0 < tensor (maxwellian 1 u θ) N V :=
  Finset.prod_pos fun _ _ => maxwell_pos u one_pos hθ _

theorem maxwellian_meas (m : ℝ) (u : Vel) (θ : ℝ) : Measurable (maxwellian m u θ) := by
  unfold maxwellian
  fun_prop

theorem tensor_meas {g : Density} (hg : Measurable g) (N : ℕ) : Measurable (tensor g N) := by
  unfold tensor
  exact Finset.measurable_prod _ fun i _ => hg.comp (measurable_pi_apply i)

theorem maxwellian_int (u : Vel) {θ : ℝ} (hθ : 0 < θ) : Integrable (maxwellian 1 u θ) := by
  have h := ((gauss_int (b := 1/(2*θ)) (by positivity)).comp_sub_right u).const_mul
    (1 * (2 * Real.pi * θ) ^ (-3/2 : ℝ))
  refine h.congr (ae_of_all _ fun v => ?_)
  unfold maxwellian
  congr 2
  ring

theorem tensor_int {g : Density} (hg : Integrable g) (N : ℕ) : Integrable (tensor g N) :=
  Integrable.fintype_prod (f := fun _ : Fin N => g) fun _ => hg

/-! The equation in time -/

/-- The generator along the solution. -/
def drive (B : Kernel) (P : ℝ → Law (n+2)) (x : ℝ × State (n+2)) : ℝ := generator B (P x.1) x.2

theorem drive_meas (hB : Mild B) {P : ℝ → Law (n+2)} (hP : Measurable (Function.uncurry P)) : Measurable (drive B P) := by
  have : drive B P = fun x => (∑ i, ∑ j, if i < j then strike B (P x.1) i j x.2 else 0) / (((n+2 : ℕ) : ℝ) - 1) := by
    funext x
    exact generator_eq _ _
  rw [this]
  refine (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_).div_const _
  by_cases hij : i < j
  · simp only [if_pos hij]
    exact strike_meas hB hP i j
  · simp only [if_neg hij]
    exact measurable_const

theorem drive_int (hB : Mild B) {P : ℝ → Law (n+2)} (h : MasterAt B P) {s t : ℝ} (hs : 0 ≤ s) :
    Integrable (drive B P) ((volume.restrict (Ioc s t)).prod volume) := by
  obtain ⟨K,hK,hb⟩ := generator_bound (n := n) hB
  have hm := drive_meas hB h.1
  have hg (τ : ℝ) (hτ : τ ∈ Ioc s t) := by
    obtain ⟨hS,_⟩ := h.2 τ (hs.trans hτ.1.le)
    exact hb (P τ) hS.1 hS.2.2.1 hS.2.2.2.2
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    exact (hg τ hτ).1
  · refine Integrable.mono' (g := fun _ => K) (integrable_const K)
      hm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    have h₀ : 0 ≤ ∫ V, ‖drive B P (τ,V)‖ := integral_nonneg fun _ => norm_nonneg _
    rw [Real.norm_of_nonneg h₀]
    have hS := (h.2 τ (hs.trans hτ.1.le)).1
    have e : (∫ V, |P τ V|) = 1 := by
      simp_rw [abs_of_nonneg (hS.2.1 _)]
      exact hS.2.2.2.1
    have := (hg τ hτ).2
    rw [e,mul_one] at this
    exact this

/-- For almost every state the solution is given at almost all times by one primitive in time. -/
theorem common_primitive (hB : Mild B) {P : ℝ → Law (n+2)} (h : MasterAt B P) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ∀ᵐ V : State (n+2), P t V - P s V = (∫ τ in Ioc s t, drive B P (τ,V)) ∧
      IntegrableOn (fun τ => drive B P (τ,V)) (Ioc s t) ∧
      ∀ᵐ r ∂volume.restrict (Ioc s t), P r V - P s V = ∫ τ in Ioc s r, drive B P (τ,V) := by
  have hm := drive_meas hB h.1
  -- one time
  have one (r : ℝ) (hr : s ≤ r) : ∀ᵐ V : State (n+2), P r V - P s V = ∫ τ in Ioc s r, drive B P (τ,V) := by
    filter_upwards [(h.2 r (hs.trans hr)).2.2,(h.2 s hs).2.2] with V h₁ h₂
    have hsp : Ioc 0 r = Ioc 0 s ∪ Ioc s r := (Ioc_union_Ioc_eq_Ioc hs hr).symm
    have e := h₁.2
    rw [hsp,setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (h₁.1.mono_set (by rw [hsp]; exact subset_union_left)) (h₁.1.mono_set (by rw [hsp]; exact subset_union_right)),
      ← h₂.2] at e
    change P r V - P s V = ∫ τ in Ioc s r, generator B (P τ) V
    linarith
  have hset : MeasurableSet {x : ℝ × State (n+2) | s ≤ x.1 → P x.1 x.2 - P s x.2 = ∫ τ in Ioc s x.1, drive B P (τ,x.2)} := by
    have h₁ : Measurable (fun x : ℝ × State (n+2) => ∫ τ in Ioc s x.1, drive B P (τ,x.2)) := by
      have he (x : ℝ × State (n+2)) : (∫ τ in Ioc s x.1, drive B P (τ,x.2)) =
          ∫ τ, {y : (ℝ × State (n+2)) × ℝ | s < y.2 ∧ y.2 ≤ y.1.1}.indicator (fun y => drive B P (y.2,y.1.2)) (x,τ) := by
        rw [← integral_indicator measurableSet_Ioc]
        rfl
      simp_rw [he]
      refine (Measurable.stronglyMeasurable ?_).integral_prod_right'.measurable
      refine (hm.comp (by fun_prop : Measurable fun y : (ℝ × State (n+2)) × ℝ => (y.2,y.1.2))).indicator ?_
      exact (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd (measurable_fst.comp measurable_fst))
    have h₂ : Measurable (fun x : ℝ × State (n+2) => P x.1 x.2 - P s x.2) :=
      h.1.sub ((h.2 s hs).1.1.comp measurable_snd)
    have : {x : ℝ × State (n+2) | s ≤ x.1 → P x.1 x.2 - P s x.2 = ∫ τ in Ioc s x.1, drive B P (τ,x.2)} =
        {x | ¬ s ≤ x.1} ∪ {x | P x.1 x.2 - P s x.2 = ∫ τ in Ioc s x.1, drive B P (τ,x.2)} := by
      ext x
      simp only [mem_setOf_eq,mem_union]
      tauto
    rw [this]
    exact (measurableSet_le measurable_const measurable_fst).compl.union (measurableSet_eq_fun h₂ h₁)
  have hall : ∀ᵐ V : State (n+2), ∀ᵐ r ∂volume.restrict (Ioc s t), s ≤ r → P r V - P s V = ∫ τ in Ioc s r, drive B P (τ,V) := by
    rw [← Measure.ae_ae_comm hset]
    exact ae_of_all _ fun r => by
      by_cases hr : s ≤ r
      · filter_upwards [one r hr] with V hV _
        exact hV
      · exact ae_of_all _ fun V h => absurd h hr
  filter_upwards [one t hst,hall,(drive_int hB h (t := t) hs).prod_left_ae] with V h₁ h₂ h₃
  refine ⟨h₁,h₃,?_⟩
  filter_upwards [h₂,ae_restrict_mem measurableSet_Ioc] with r h₄ hr
  exact h₄ hr.1.le

/-- The drive against a bounded function that is symmetric at each time. -/
theorem drive_dual (hB : Mild B) {P : ℝ → Law (n+2)} (h : MasterAt B P) {s t : ℝ} (hs : 0 ≤ s)
    {L : ℝ → Law (n+2)} (hL : Measurable (Function.uncurry L)) {C : ℝ} (hC : ∀ τ V, |L τ V| ≤ C)
    (hsL : ∀ τ ∈ Ioc s t, ∀ π : Equiv.Perm (Fin (n+2)), ∀ᵐ V, L τ (V ∘ π) = L τ V) :
    Integrable (fun V => ∫ τ in Ioc s t, L τ V * drive B P (τ,V)) ∧
    IntegrableOn (fun τ => ∫ q, rateAt B q.1 * (before (P τ) q - after (P τ) q) * (after (L τ) q - before (L τ) q) ∂fullLaw n)
      (Ioc s t) ∧
    (∫ V, ∫ τ in Ioc s t, L τ V * drive B P (τ,V)) = (((n+2 : ℕ) : ℝ)/4) * ∫ τ in Ioc s t, ∫ q,
      rateAt B q.1 * (before (P τ) q - after (P τ) q) * (after (L τ) q - before (L τ) q) ∂fullLaw n := by
  have hN : (0:ℝ) < ((n+2 : ℕ) : ℝ)/4 := by positivity
  have hi : Integrable (fun x : ℝ × State (n+2) => L x.1 x.2 * drive B P x) ((volume.restrict (Ioc s t)).prod volume) :=
    (drive_int hB h hs).bdd_mul (c := C) hL.aestronglyMeasurable (ae_of_all _ fun x => hC _ _)
  have he : ∀ᵐ τ ∂volume.restrict (Ioc s t), (∫ V, L τ V * drive B P (τ,V)) = (((n+2 : ℕ) : ℝ)/4) * ∫ q,
      rateAt B q.1 * (before (P τ) q - after (P τ) q) * (after (L τ) q - before (L τ) q) ∂fullLaw n := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    have hS := (h.2 τ (hs.trans hτ.1.le)).1
    exact (generator_dual hB hS.1 hS.2.2.1 hS.2.2.2.2 (hL.comp measurable_prodMk_left) (hC τ) (hsL τ hτ)).2
  refine ⟨hi.integral_prod_right,?_,?_⟩
  · have h₁ := hi.integral_prod_left.congr he
    refine (h₁.const_mul (((n+2 : ℕ) : ℝ)/4)⁻¹).congr (ae_of_all _ fun τ => ?_)
    exact inv_mul_cancel_left₀ hN.ne' _
  · rw [← integral_const_mul,← integral_congr_ae he]
    exact (integral_integral_swap (f := fun τ V => L τ V * drive B P (τ,V)) hi).symm

theorem weak_of_master (hB : Mild B) {P : ℝ → Law (n+2)} (h : MasterAt B P) : WeakMaster B P := by
  rintro Φ hΦ ⟨C,hC⟩ hs s t hs0 hst
  rw [← (drive_dual hB h (t := t) hs0 (L := fun _ => Φ) (hΦ.comp measurable_snd) (fun _ => hC)
    (fun _ _ π => ae_of_all _ (hs π))).2.2]
  refine integral_congr_ae ?_
  filter_upwards [common_primitive hB h hs0 hst] with V hV
  rw [hV.1,integral_const_mul]

theorem lawOf_prob' {N : ℕ} {P : Law N} (h : SymmetricProb P) : IsProbabilityMeasure (lawOf P) := by
  constructor
  rw [lawOf,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal h.2.2.1 (ae_of_all _ h.2.1),h.2.2.2.1,ENNReal.ofReal_one]

theorem lawOf_apply {N : ℕ} {P : Law N} (h : SymmetricProb P) {S : Set (State N)} (hS : MeasurableSet S) :
    lawOf P S = ENNReal.ofReal (∫ V, S.indicator (fun _ => (1:ℝ)) V * P V) := by
  rw [lawOf,withDensity_apply _ hS,← lintegral_indicator hS]
  have e (V) : S.indicator (fun V => ENNReal.ofReal (P V)) V = ENNReal.ofReal (S.indicator (fun _ => (1:ℝ)) V * P V) := by
    by_cases hV : V ∈ S <;> simp [hV]
  simp_rw [e]
  refine (ofReal_integral_eq_lintegral_ofReal ?_ (ae_of_all _ fun V => ?_)).symm
  · exact h.2.2.1.bdd_mul (c := 1) (measurable_const.indicator hS).aestronglyMeasurable (ae_of_all _ fun V => by
      by_cases hV : V ∈ S <;> simp [hV])
  · by_cases hV : V ∈ S <;> simp [hV,h.2.1 V]

/-- The law of the conserved sums is constant. -/
theorem same_of_master (hB : Mild B) {P : ℝ → Law (n+2)} (h : MasterAt B P) {f : Vel × ℝ → ℝ≥0∞} (hf : Measurable f)
    {t : ℝ} (ht : 0 ≤ t) : (∫⁻ V, f (inv V) ∂lawOf (P t)) = ∫⁻ V, f (inv V) ∂lawOf (P 0) := by
  have hS (r : ℝ) (hr : 0 ≤ r) := (h.2 r hr).1
  have hmap : (lawOf (P t)).map inv = (lawOf (P 0)).map inv := by
    ext A hA
    rw [Measure.map_apply inv_meas hA,Measure.map_apply inv_meas hA,lawOf_apply (hS t ht) (inv_meas hA),
      lawOf_apply (hS 0 le_rfl) (inv_meas hA)]
    congr 1
    let Φ : State (n+2) → ℝ := (inv ⁻¹' A).indicator fun _ => 1
    have hΦ : Measurable Φ := measurable_const.indicator (inv_meas hA)
    have hb (V) : |Φ V| ≤ 1 := by
      simp only [Φ,indicator]
      split_ifs <;> simp
    have hΦi (V W : State (n+2)) (hVW : inv V = inv W) : Φ V = Φ W := by
      have : V ∈ inv ⁻¹' A ↔ W ∈ inv ⁻¹' A := by simp only [mem_preimage,hVW]
      by_cases hV : V ∈ inv ⁻¹' A
      · simp only [Φ,indicator_of_mem hV,indicator_of_mem (this.mp hV)]
      · simp only [Φ,indicator_of_notMem hV,indicator_of_notMem (fun h' => hV (this.mpr h'))]
    have hw := weak_of_master hB h Φ hΦ ⟨1,hb⟩ (fun π V => hΦi _ _ (inv_perm π V)) 0 t le_rfl ht
    have hz (q : Collision × State n) : after Φ q - before Φ q = 0 := sub_eq_zero.mpr (hΦi _ _ (inv_after q))
    simp only [hz,mul_zero,integral_zero] at hw
    have hi (r : ℝ) (hr : 0 ≤ r) : Integrable (fun V => Φ V * P r V) :=
      (hS r hr).2.2.1.bdd_mul (c := 1) hΦ.aestronglyMeasurable (ae_of_all _ hb)
    simp_rw [mul_sub] at hw
    rw [integral_sub (hi t ht) (hi 0 le_rfl)] at hw
    linarith
  rw [← lintegral_map hf inv_meas,hmap,lintegral_map hf inv_meas]

/-! The entropy -/

section entropy
variable {P : ℝ → Law (n+2)} {u : Vel} {θ : ℝ}

/-- The cut entropy relative to the product of Maxwellians. -/
def cutEnt (m : ℕ) (u : Vel) (θ : ℝ) (Q : Law (n+2)) (V : State (n+2)) : ℝ :=
  tensor (maxwellian 1 u θ) (n+2) V * cent m (Q V / tensor (maxwellian 1 u θ) (n+2) V)

theorem cutEnt_nn (hθ : 0 < θ) (m : ℕ) (Q : Law (n+2)) (V) : 0 ≤ cutEnt m u θ Q V :=
  mul_nonneg (tensor_pos hθ V).le (cent_nn _ _)

theorem cutEnt_int (hθ : 0 < θ) (m : ℕ) {Q : Law (n+2)} (hm : Measurable Q) (hi : Integrable Q) :
    Integrable (cutEnt m u θ Q) := by
  have hw := tensor_meas (maxwellian_meas 1 u θ) (n+2)
  refine ((hi.sub (tensor_int (maxwellian_int u hθ) (n+2))).abs.const_mul (m:ℝ)).mono'
    (hw.mul ((cent_cont m).measurable.comp (hm.div hw))).aestronglyMeasurable (ae_of_all _ fun V => ?_)
  rw [Real.norm_of_nonneg (cutEnt_nn hθ _ _ _)]
  have h := tensor_pos (u := u) hθ V
  refine (mul_le_mul_of_nonneg_left (cent_bound m _) h.le).trans (le_of_eq ?_)
  change _ = (m:ℝ) * |Q V - tensor (maxwellian 1 u θ) (n+2) V|
  rw [← mul_assoc,mul_comm _ (m:ℝ),mul_assoc]
  congr 1
  rw [← abs_of_pos h,← abs_mul,abs_of_pos h,mul_sub,mul_div_cancel₀ _ h.ne',mul_one]

/-- The identity for one cut. -/
theorem cut_identity (hB : Mild B) (h : MasterAt B P) (hθ : 0 < θ) (m : ℕ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    (∫⁻ V, ENNReal.ofReal (cutEnt m u θ (P t) V)) + ENNReal.ofReal (((n+2 : ℕ) : ℝ)/4) * (∫⁻ τ in Ioc s t, ∫⁻ q,
      ENNReal.ofReal (cutDiss m (rateAt B q.1) (after (P τ) q) (before (P τ) q)
        (before (tensor (maxwellian 1 u θ) (n+2)) q)) ∂fullLaw n) =
      ∫⁻ V, ENNReal.ofReal (cutEnt m u θ (P s) V) := by
  have hN : (0:ℝ) ≤ ((n+2 : ℕ) : ℝ)/4 := by positivity
  let w := tensor (maxwellian 1 u θ) (n+2)
  have hw : Measurable w := tensor_meas (maxwellian_meas 1 u θ) (n+2)
  have hwp (V) : 0 < w V := tensor_pos hθ V
  have hwi (V W : State (n+2)) (hVW : inv V = inv W) : w V = w W := by
    simp only [w,tensor_inv,hVW]
  have hS (r : ℝ) (hr : 0 ≤ r) := (h.2 r hr).1
  let L : ℝ → Law (n+2) := fun τ V => clog m (P τ V / w V)
  have hL : Measurable (Function.uncurry L) := (clog_cont m).measurable.comp (h.1.div (hw.comp measurable_snd))
  have hLb (τ V) : |L τ V| ≤ m := clog_bound _ _
  have hLs (τ) (hτ : τ ∈ Ioc s t) (π : Equiv.Perm (Fin (n+2))) : ∀ᵐ V, L τ (V ∘ π) = L τ V := by
    filter_upwards [(hS τ (hs.trans hτ.1.le)).2.2.2.2 π] with V hV
    simp only [L,hV,hwi _ _ (inv_perm π V)]
  obtain ⟨-,h₁,h₂⟩ := drive_dual hB h (t := t) hs hL hLb hLs
  -- the derivative in time at a fixed state
  have hV : (∫ V, (cutEnt m u θ (P t) V - cutEnt m u θ (P s) V)) = ∫ V, ∫ τ in Ioc s t, L τ V * drive B P (τ,V) := by
    refine integral_congr_ae ?_
    filter_upwards [common_primitive hB h hs hst] with V ⟨a,b,c⟩
    let y (r : ℝ) := P s V + ∫ τ in Ioc s r, drive B P (τ,V)
    have hy := time_chain (u := y) (Z := fun τ => drive B P (τ,V)) (Φ := fun x => w V * cent m (x / w V))
      (ℓ := fun x => clog m (x / w V)) hst (fun x => by
        have := ((cent_deriv m (x / w V)).comp x ((hasDerivAt_id x).div_const (w V))).const_mul (w V)
        have e : w V * (clog m (x / w V) * (1 / w V)) = clog m (x / w V) := by
          have := (hwp V).ne'
          field_simp
        rw [e] at this
        exact this) (fun x => clog_bound m _) b (fun r hr => by simp [y])
    have hyt : y t = P t V := by simp only [y,← a]; ring
    have hys : y s = P s V := by simp [y]
    rw [hyt,hys] at hy
    refine hy.trans (integral_congr_ae ?_)
    filter_upwards [c] with r hr
    have : y r = P r V := by simp only [y,← hr]; ring
    rw [this]
  have hi (r : ℝ) (hr : 0 ≤ r) := cutEnt_int (u := u) hθ m (hS r hr).1 (hS r hr).2.2.1
  have hs' : 0 ≤ t := hs.trans hst
  -- the production
  let F (τ : ℝ) (q : Collision × State n) := cutDiss m (rateAt B q.1) (after (P τ) q) (before (P τ) q) (before w q)
  have hF0 (τ q) : 0 ≤ F τ q := cutDiss_nn m (hB.nonneg _ _) (hwp _)
  have he (τ q) : rateAt B q.1 * (before (P τ) q - after (P τ) q) * (after (L τ) q - before (L τ) q) = -F τ q := by
    have : after (L τ) q = clog m (after (P τ) q / before w q) := by
      change clog m (after (P τ) q / after w q) = _
      rw [show after w q = before w q from hwi _ _ (inv_after q)]
    rw [this]
    change rateAt B q.1 * (before (P τ) q - after (P τ) q) * (clog m (after (P τ) q / before w q) - clog m (before (P τ) q / before w q)) = _
    simp only [F,cutDiss]
    ring
  simp only [he,integral_neg] at h₁ h₂
  have hE := h₁.neg
  simp only [Pi.neg_def,neg_neg] at hE
  have hFi (τ) (hτ : τ ∈ Ioc s t) : Integrable (F τ) (fullLaw n) := by
    have hSτ := hS τ (hs.trans hτ.1.le)
    have := (shock_dual hB hSτ.2.2.1 (hL.comp measurable_prodMk_left : Measurable (L τ)) (hLb τ)).2.1.neg
    refine this.congr (ae_of_all _ fun q => ?_)
    change -(rateAt B q.1 * (before (P τ) q - after (P τ) q) * (after (L τ) q - before (L τ) q)) = _
    rw [he,neg_neg]
  have hE' : ENNReal.ofReal (∫ τ in Ioc s t, ∫ q, F τ q ∂fullLaw n) = ∫⁻ τ in Ioc s t, ∫⁻ q, ENNReal.ofReal (F τ q) ∂fullLaw n := by
    rw [ofReal_integral_eq_lintegral_ofReal hE (ae_of_all _ fun τ => integral_nonneg (hF0 τ))]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    exact ofReal_integral_eq_lintegral_ofReal (hFi τ hτ) (ae_of_all _ (hF0 τ))
  change _ + _ * (∫⁻ τ in Ioc s t, ∫⁻ q, ENNReal.ofReal (F τ q) ∂fullLaw n) = _
  rw [← hE',← ofReal_integral_eq_lintegral_ofReal (hi t hs') (ae_of_all _ (cutEnt_nn hθ m _)),
    ← ofReal_integral_eq_lintegral_ofReal (hi s hs) (ae_of_all _ (cutEnt_nn hθ m _)),← ENNReal.ofReal_mul hN,
    ← ENNReal.ofReal_add (integral_nonneg (cutEnt_nn hθ m _))
      (mul_nonneg hN (integral_nonneg fun τ => integral_nonneg (hF0 τ)))]
  congr 1
  rw [integral_sub (hi t hs') (hi s hs)] at hV
  rw [h₂] at hV
  linarith

theorem point_limit (hθ : 0 < θ) {Q : Law (n+2)} (h0 : ∀ V, 0 ≤ Q V) (V : State (n+2)) :
    Tendsto (fun m => ENNReal.ofReal (cutEnt m u θ Q V)) atTop
      (𝓝 (relativePoint (Q V) (tensor (maxwellian 1 u θ) (n+2) V))) := by
  have hw := tensor_pos (u := u) hθ V
  rw [relativePoint,if_neg hw.ne']
  exact (ENNReal.continuous_ofReal.tendsto _).comp ((cent_limit (div_nonneg (h0 V) hw.le)).const_mul _)

/-- Lemma 8.1, with equality. -/
theorem entropy_of_master (hB : Mild B) (h : MasterAt B P) (hθ : 0 < θ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    relativeN (P t) (maxwellian 1 u θ) + (∫⁻ τ in Ioc s t, productionN B (P τ)) = relativeN (P s) (maxwellian 1 u θ) := by
  have hσ := full_sigma (n := n)
  have hw : Measurable (tensor (maxwellian 1 u θ) (n+2)) := tensor_meas (maxwellian_meas 1 u θ) (n+2)
  have hS (r : ℝ) (hr : 0 ≤ r) := (h.2 r hr).1
  have hent (r : ℝ) (hr : 0 ≤ r) : Tendsto (fun m => ∫⁻ V, ENNReal.ofReal (cutEnt m u θ (P r) V)) atTop
      (𝓝 (∫⁻ V, relativePoint (P r V) (tensor (maxwellian 1 u θ) (n+2) V))) := by
    refine lintegral_tendsto_of_tendsto_of_monotone (fun m => ?_) (ae_of_all _ fun V m k hmk => ?_)
      (ae_of_all _ fun V => point_limit hθ (hS r hr).2.1 V)
    · exact (hw.mul ((cent_cont m).measurable.comp ((hS r hr).1.div hw))).ennreal_ofReal.aemeasurable
    · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (cent_mono hmk _) (tensor_pos hθ V).le)
  have hra := rate_full_meas (n := n) hB
  have hFm (m : ℕ) : Measurable (fun x : ℝ × (Collision × State n) => ENNReal.ofReal (cutDiss m (rateAt B x.2.1)
      (after (P x.1) x.2) (before (P x.1) x.2) (before (tensor (maxwellian 1 u θ) (n+2)) x.2))) := by
    have ha : Measurable (fun x : ℝ × (Collision × State n) => after (P x.1) x.2) :=
      h.1.comp (measurable_fst.prodMk (after_preserving.measurable.comp measurable_snd))
    have hb : Measurable (fun x : ℝ × (Collision × State n) => before (P x.1) x.2) :=
      h.1.comp (measurable_fst.prodMk (before_preserving.measurable.comp measurable_snd))
    have hc : Measurable (fun x : ℝ × (Collision × State n) => before (tensor (maxwellian 1 u θ) (n+2)) x.2) :=
      (before_meas hw).comp measurable_snd
    exact ((hra.comp measurable_snd).mul ((ha.sub hb).mul (((clog_cont m).measurable.comp (ha.div hc)).sub
      ((clog_cont m).measurable.comp (hb.div hc))))).ennreal_ofReal
  have hprod : Tendsto (fun m => ∫⁻ τ in Ioc s t, ∫⁻ q, ENNReal.ofReal (cutDiss m (rateAt B q.1) (after (P τ) q)
      (before (P τ) q) (before (tensor (maxwellian 1 u θ) (n+2)) q)) ∂fullLaw n) atTop
      (𝓝 (∫⁻ τ in Ioc s t, ∫⁻ q, diss (rateAt B q.1) (after (P τ) q) (before (P τ) q) ∂fullLaw n)) := by
    refine lintegral_tendsto_of_tendsto_of_monotone (fun m => (hFm m).lintegral_prod_right'.aemeasurable)
      (ae_of_all _ fun τ m k hmk => ?_) ?_
    · exact lintegral_mono fun q => ENNReal.ofReal_le_ofReal (cutDiss_mono hmk (hB.nonneg _ _) (tensor_pos hθ _))
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
      have h0 := (hS τ (hs.trans hτ.1.le)).2.1
      refine lintegral_tendsto_of_tendsto_of_monotone (fun m => ((hFm m).comp measurable_prodMk_left).aemeasurable)
        (ae_of_all _ fun q m k hmk => ENNReal.ofReal_le_ofReal (cutDiss_mono hmk (hB.nonneg _ _) (tensor_pos hθ _)))
        (ae_of_all _ fun q => cutDiss_limit (hB.nonneg _ _) (h0 _) (h0 _) (tensor_pos hθ _))
  have key := tendsto_nhds_unique (((hent t (hs.trans hst)).add (ENNReal.Tendsto.const_mul hprod
    (Or.inr (ENNReal.ofReal_ne_top (r := ((n+2 : ℕ) : ℝ)/4))))).congr fun m => cut_identity hB h hθ m hs hst) (hent s hs)
  have hN0 : ((n+2 : ℕ) : ℝ≥0∞) ≠ 0 := by simp
  have hN1 : ((n+2 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hpr : (∫⁻ τ in Ioc s t, productionN B (P τ)) =
      (ENNReal.ofReal (((n+2 : ℕ) : ℝ)/4) * ∫⁻ τ in Ioc s t, ∫⁻ q, diss (rateAt B q.1) (after (P τ) q) (before (P τ) q) ∂fullLaw n) /
        ((n+2 : ℕ) : ℝ≥0∞) := by
    have e₁ : (∫⁻ τ in Ioc s t, productionN B (P τ)) =
        ∫⁻ τ in Ioc s t, (∫⁻ q, diss (rateAt B q.1) (after (P τ) q) (before (P τ) q) ∂fullLaw n) * (4:ℝ≥0∞)⁻¹ := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
      rw [production_join hB.meas (hS τ (hs.trans hτ.1.le)).1,div_eq_mul_inv]
    rw [e₁,lintegral_mul_const' _ _ (by norm_num),ENNReal.ofReal_div_of_pos (by norm_num),ENNReal.ofReal_natCast]
    rw [show ENNReal.ofReal 4 = 4 by norm_num,div_eq_mul_inv,div_eq_mul_inv]
    rw [mul_comm (((n+2 : ℕ) : ℝ≥0∞) * _),mul_assoc,mul_assoc,mul_comm ((n+2 : ℕ) : ℝ≥0∞),mul_assoc,
      ENNReal.inv_mul_cancel hN0 hN1,mul_one]
  unfold relativeN
  rw [hpr,← ENNReal.add_div,key]

end entropy

/-- Lemma 8.1 for a bounded rate, together with the weak form of the equation. -/
theorem _root_.Kinetic.Kac.herd_of_master (hB : Mild B) {P : ℝ → Law (n+2)} (h : MasterAt B P) {u : Vel} {θ : ℝ} (hθ : 0 < θ) :
    Herd B (maxwellian 1 u θ) P ∧ WeakMaster B P :=
  ⟨⟨h.1,fun t ht => (h.2 t ht).1,fun _ hf _ ht => same_of_master hB h hf ht,
    fun _ _ hs hst => (entropy_of_master hB h hθ hs hst).le⟩,weak_of_master hB h⟩

end Kinetic.Kac.Flow
end
