module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacHardFlow
public import Kinetic.KacWeak
public import Kinetic.GrazeSphere

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac.Free
open Flow Hard
open Tail hiding lev

variable {n : ℕ} {B : Kernel}

/-- A rate with a bounded mean over the directions. The rate itself may be unbounded. -/
structure Fair (B : Kernel) : Prop where
  meas : Measurable (Function.uncurry B)
  nonneg : ∀ k σ, 0 ≤ B k σ
  total : ∃ C, 0 ≤ C ∧ ∀ k, (∫⁻ σ, ENNReal.ofReal (B k σ) ∂sphereLaw) ≤ ENNReal.ofReal C
  reverse : ∀ z, rateAt B (reverseCollision z) = rateAt B z

/-- The rate against a function of the state before or after the collision. -/
theorem fair_sides (hB : Fair B) : ∃ C, 0 ≤ C ∧ ∀ F : Law (n+2), Integrable F →
    (Integrable (fun q => rateAt B q.1 * before F q) (fullLaw n) ∧
      (∫ q, |rateAt B q.1 * before F q| ∂fullLaw n) ≤ C * ∫ V, |F V|) ∧
    (Integrable (fun q => rateAt B q.1 * after F q) (fullLaw n) ∧
      (∫ q, |rateAt B q.1 * after F q| ∂fullLaw n) ≤ C * ∫ V, |F V|) := by
  obtain ⟨C,hC0,hC⟩ := hB.total
  refine ⟨C,hC0,fun F hF => ?_⟩
  have hrm : Measurable (fun q : Collision × State n => rateAt B q.1) :=
    hB.meas.comp (by fun_prop : Measurable fun q : Collision × State n => (q.1.1.2,q.1.2))
  have hr0 (q : Collision × State n) : 0 ≤ rateAt B q.1 := hB.nonneg _ _
  have key : (∫⁻ q, ENNReal.ofReal |rateAt B q.1 * before F q| ∂fullLaw n) ≤ ENNReal.ofReal (C * ∫ V, |F V|) := by
    obtain ⟨F',hF'm,hF'e⟩ := hF.1.aemeasurable
    have h₁ : (∫⁻ q, ENNReal.ofReal |rateAt B q.1 * before F q| ∂fullLaw n) =
        ∫⁻ q, ENNReal.ofReal (rateAt B q.1) * ENNReal.ofReal |F' (join q.1.1 q.2)| ∂fullLaw n := by
      refine lintegral_congr_ae ?_
      filter_upwards [before_ae hF'e] with q hq
      rw [hq,abs_mul,abs_of_nonneg (hr0 q),ENNReal.ofReal_mul (hr0 q)]
      rfl
    have h₂ := angle_first (n := n) (f := fun z => ENNReal.ofReal (rateAt B z))
      (hB.meas.comp (by fun_prop : Measurable fun z : Collision => (z.1.2,z.2))).ennreal_ofReal
      (h := fun x => ENNReal.ofReal |F' (join x.1 x.2)|) (hF'm.comp join_meas).abs.ennreal_ofReal
    rw [h₁]
    refine h₂.trans_le ?_
    have h₃ : (∫⁻ x : Pair × State n, ENNReal.ofReal |F' (join x.1 x.2)| ∂(volume : Measure Pair).prod volume) =
        ENNReal.ofReal (∫ V, |F V|) := by
      refine (join_preserving.lintegral_comp (f := fun V => ENNReal.ofReal |F' V|) hF'm.abs.ennreal_ofReal).trans ?_
      rw [ofReal_integral_eq_lintegral_ofReal hF.abs (ae_of_all _ fun _ => abs_nonneg _)]
      refine lintegral_congr_ae ?_
      filter_upwards [hF'e] with V hV
      rw [hV]
    rw [ENNReal.ofReal_mul hC0,← h₃,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono fun x => mul_le_mul_of_nonneg_right (hC x.1.2) (by positivity)
  have hB1 : Integrable (fun q => rateAt B q.1 * before F q) (fullLaw n) ∧
      (∫ q, |rateAt B q.1 * before F q| ∂fullLaw n) ≤ C * ∫ V, |F V| := by
    have hm : AEStronglyMeasurable (fun q => rateAt B q.1 * before F q) (fullLaw n) :=
      hrm.aestronglyMeasurable.mul (before_int hF).aestronglyMeasurable
    have hi : Integrable (fun q => rateAt B q.1 * before F q) (fullLaw n) := by
      refine ⟨hm,?_⟩
      rw [hasFiniteIntegral_iff_norm]
      exact key.trans_lt ENNReal.ofReal_lt_top
    refine ⟨hi,?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => abs_nonneg _) hi.abs.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hC0 (integral_nonneg fun _ => abs_nonneg _)) key
  refine ⟨hB1,?_⟩
  have hT := exchange_preserving (n := n)
  have he : (fun q : Collision × State n => rateAt B q.1 * after F q) =
      fun q => (fun q => rateAt B q.1 * before F q) (reverseCollision q.1,q.2) := by
    funext q
    simp only [hB.reverse,before_reverse]
  refine ⟨by rw [he]; exact hT.integrable_comp_of_integrable hB1.1,?_⟩
  have := integral_map hT.measurable.aemeasurable (f := fun q : Collision × State n => |rateAt B q.1 * before F q|)
    (by rw [hT.map_eq]; exact hB1.1.abs.aestronglyMeasurable)
  rw [hT.map_eq] at this
  refine le_of_eq_of_le ?_ hB1.2
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun q => ?_)) this.symm
  exact congrArg abs (congrFun he q)

theorem rate_full_meas (hB : Fair B) : Measurable (fun q : Collision × State n => rateAt B q.1) :=
  hB.meas.comp (by fun_prop : Measurable fun q : Collision × State n => (q.1.1.2,q.1.2))

theorem shock_int (hB : Fair B) {Q : Law (n+2)} (h : Integrable Q) : Integrable (shock B Q) (fullLaw n) := by
  obtain ⟨C,hC0,hC⟩ := fair_sides (n := n) hB
  refine ((hC Q h).2.1.sub (hC Q h).1.1).congr (ae_of_all _ fun q => ?_)
  simp only [Pi.sub_apply,shock]
  ring

/-- Antisymmetry of the exchange. -/
theorem shock_dual (hB : Fair B) {Q ℓ : Law (n+2)} (h : Integrable Q) (hℓ : Measurable ℓ) {C : ℝ} (hC : ∀ V, |ℓ V| ≤ C) :
    Integrable (fun q => before ℓ q * shock B Q q) (fullLaw n) ∧
    Integrable (fun q => rateAt B q.1 * (before Q q - after Q q) * (after ℓ q - before ℓ q)) (fullLaw n) ∧
    2 * (∫ q, before ℓ q * shock B Q q ∂fullLaw n) =
      ∫ q, rateAt B q.1 * (before Q q - after Q q) * (after ℓ q - before ℓ q) ∂fullLaw n := by
  have hs := shock_int hB h
  have h₁ : Integrable (fun q => before ℓ q * shock B Q q) (fullLaw n) :=
    hs.bdd_mul (c := C) (before_meas hℓ).aestronglyMeasurable (ae_of_all _ fun q => hC _)
  have h₂ : Integrable (fun q => after ℓ q * shock B Q q) (fullLaw n) :=
    hs.bdd_mul (c := C) (after_meas hℓ).aestronglyMeasurable (ae_of_all _ fun q => hC _)
  have he : (∫ q, before ℓ q * shock B Q q ∂fullLaw n) = -∫ q, after ℓ q * shock B Q q ∂fullLaw n := by
    have hm := exchange_preserving (n := n)
    have := integral_map hm.measurable.aemeasurable (f := fun q => before ℓ q * shock B Q q)
      (by rw [hm.map_eq]; exact h₁.aestronglyMeasurable)
    rw [hm.map_eq] at this
    rw [this,← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [after_reverse Q] with q hq
    simp only [shock,before_reverse,hq,hB.reverse]
    ring
  have e : (fun q : Collision × State n => rateAt B q.1 * (before Q q - after Q q) * (after ℓ q - before ℓ q)) =
      fun q => before ℓ q * shock B Q q - after ℓ q * shock B Q q := by
    funext q
    simp only [shock]
    ring
  refine ⟨h₁,by rw [e]; exact h₁.sub h₂,?_⟩
  rw [e,integral_sub h₁ h₂,he]
  ring

theorem strike_meas (hB : Fair B) {X : Type*} [MeasurableSpace X] {Q : X → Law (n+2)}
    (hQ : Measurable (Function.uncurry Q)) (i j : Fin (n+2)) :
    Measurable (fun x : X × State (n+2) => strike B (Q x.1) i j x.2) := by
  let : IsProbabilityMeasure sphereLaw := ⟨sphere_univ⟩
  have hj₀ : Measurable (fun y : (X × State (n+2)) × Direction => ((y.1.2,y.2) : State (n+2) × Direction)) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have hj₁ := (jump_meas i j).comp hj₀
  have hj₂ : Measurable (fun y : (X × State (n+2)) × Direction => y.1.1) := measurable_fst.comp measurable_fst
  have hj := hj₂.prodMk hj₁
  have h₁ : Measurable (fun y : (X × State (n+2)) × Direction => Function.uncurry Q (y.1.1,jumpState i j y.1.2 y.2)) :=
    Measurable.comp hQ hj
  have h₂ : Measurable (fun y : (X × State (n+2)) × Direction => Function.uncurry Q y.1) := hQ.comp measurable_fst
  have h₃ : Measurable (fun y : (X × State (n+2)) × Direction => B (y.1.2 i - y.1.2 j) y.2) :=
    hB.meas.comp (by fun_prop : Measurable fun y : (X × State (n+2)) × Direction => (y.1.2 i - y.1.2 j,y.2))
  have hm : Measurable (fun y : (X × State (n+2)) × Direction =>
      B (y.1.2 i - y.1.2 j) y.2 * (Q y.1.1 (jumpState i j y.1.2 y.2) - Q y.1.1 y.1.2)) := h₃.mul (h₁.sub h₂)
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := sphereLaw)).measurable

/-- The first pair in the coordinates of the state. -/
theorem strike_first (hB : Fair B) {Q ℓ : Law (n+2)} (hm : Measurable Q) (h : Integrable Q) (hℓ : Measurable ℓ) {C : ℝ}
    (hC : ∀ V, |ℓ V| ≤ C) : Integrable (strike B Q 0 1) ∧
    (∫ V, |strike B Q 0 1 V|) ≤ (∫ q, |shock B Q q| ∂fullLaw n) ∧
    (∫ V, ℓ V * strike B Q 0 1 V) = ∫ q, before ℓ q * shock B Q q ∂fullLaw n := by
  let : IsProbabilityMeasure sphereLaw := ⟨sphere_univ⟩
  have hs := state_preserving (n := n)
  have hd (p : Pair) (W : State n) : join p W 0 - join p W 1 = p.2 := by
    change p.1 + (1/2:ℝ) • p.2 - (p.1 - (1/2:ℝ) • p.2) = p.2
    module
  have hgm : Measurable (fun x : State (n+2) × Direction => B (x.1 0 - x.1 1) x.2 * (Q (jumpState 0 1 x.1 x.2) - Q x.1)) :=
    (hB.meas.comp (by fun_prop : Measurable fun y : State (n+2) × Direction => (y.1 0 - y.1 1,y.2))).mul
      ((hm.comp (jump_meas 0 1)).sub (hm.comp measurable_fst))
  have he : (fun x : State (n+2) × Direction => B (x.1 0 - x.1 1) x.2 * (Q (jumpState 0 1 x.1 x.2) - Q x.1)) ∘
      (fun q : Collision × State n => (join q.1.1 q.2, q.1.2)) = shock B Q := by
    funext q
    simp only [Function.comp_def,hd,jump_join]
    rfl
  have hi : Integrable (fun x : State (n+2) × Direction => B (x.1 0 - x.1 1) x.2 * (Q (jumpState 0 1 x.1 x.2) - Q x.1))
      (volume.prod sphereLaw) := by
    rw [← hs.integrable_comp hgm.aestronglyMeasurable,he]
    exact shock_int hB h
  refine ⟨hi.integral_prod_left,?_,?_⟩
  · have h₁ := integral_map hs.measurable.aemeasurable (f := fun x : State (n+2) × Direction =>
      |B (x.1 0 - x.1 1) x.2 * (Q (jumpState 0 1 x.1 x.2) - Q x.1)|)
      (by rw [hs.map_eq]; exact hi.abs.aestronglyMeasurable)
    rw [hs.map_eq,integral_prod _ hi.abs] at h₁
    refine (integral_mono hi.integral_prod_left.abs hi.abs.integral_prod_left fun V => abs_integral_le_integral_abs).trans
      (h₁.trans (integral_congr_ae (ae_of_all _ fun q => ?_))).le
    exact congrArg abs (congrFun he q)
  have hi' : Integrable (fun x : State (n+2) × Direction => ℓ x.1 * (B (x.1 0 - x.1 1) x.2 * (Q (jumpState 0 1 x.1 x.2) - Q x.1)))
      (volume.prod sphereLaw) :=
    hi.bdd_mul (c := C) (hℓ.comp measurable_fst).aestronglyMeasurable (ae_of_all _ fun x => hC _)
  have h₁ := integral_map hs.measurable.aemeasurable (f := fun x : State (n+2) × Direction =>
    ℓ x.1 * (B (x.1 0 - x.1 1) x.2 * (Q (jumpState 0 1 x.1 x.2) - Q x.1)))
    (by rw [hs.map_eq]; exact hi'.aestronglyMeasurable)
  rw [hs.map_eq,integral_prod _ hi'] at h₁
  simp only [integral_const_mul] at h₁
  refine h₁.trans (integral_congr_ae (ae_of_all _ fun q => ?_))
  simp only [hd,jump_join]
  rfl

/-- Each pair contributes the same. -/
theorem strike_pair (hB : Fair B) {Q ℓ : Law (n+2)} (hm : Measurable Q) (h : Integrable Q)
    (hs : ∀ π : Equiv.Perm (Fin (n+2)), ∀ᵐ V, Q (V ∘ π) = Q V) (hℓ : Measurable ℓ) {C : ℝ} (hC : ∀ V, |ℓ V| ≤ C)
    (hsℓ : ∀ π : Equiv.Perm (Fin (n+2)), ∀ᵐ V, ℓ (V ∘ π) = ℓ V) {i j : Fin (n+2)} (hij : i ≠ j) :
    Integrable (strike B Q i j) ∧ (∫ V, |strike B Q i j V|) ≤ (∫ q, |shock B Q q| ∂fullLaw n) ∧
    (∫ V, ℓ V * strike B Q i j V) = ∫ q, before ℓ q * shock B Q q ∂fullLaw n := by
  let : IsProbabilityMeasure sphereLaw := ⟨sphere_univ⟩
  obtain ⟨π,rfl,rfl⟩ := pair_perm hij
  have hp := perm_preserving π
  have hflat (V : State (n+2)) (σ : Direction) : jumpState (π 0) (π 1) V σ = jumpState 0 1 (V ∘ π) σ ∘ π.symm := by
    rw [← jump_perm]
    funext l
    simp
  let Q' : Law (n+2) := fun V => Q (V ∘ π.symm)
  have hQ' : Measurable Q' := hm.comp (perm_preserving π.symm).measurable
  have hae : Q' =ᵐ[volume] Q := hs π.symm
  have hiQ' : Integrable Q' := h.congr hae.symm
  -- the pair in the new labels
  have hst (V) : strike B Q (π 0) (π 1) V = strike B Q' 0 1 (V ∘ π) := by
    unfold strike
    refine integral_congr_ae (ae_of_all _ fun σ => ?_)
    have : (V ∘ π) ∘ π.symm = V := by funext l; simp
    simp only [Q',hflat,this]
    rfl
  have h₁ := strike_first hB hQ' hiQ' hℓ hC
  have hmS : Measurable (strike B Q' 0 1) :=
    (strike_meas hB (X := Unit) (Q := fun _ => Q') (hQ'.comp measurable_snd) 0 1).comp
      (by fun_prop : Measurable fun V : State (n+2) => ((),V))
  have hmap {f : State (n+2) → ℝ} (hf : Measurable f) : (∫ V, f (V ∘ π)) = ∫ V, f V := by
    have e' := integral_map (μ := volume) hp.measurable.aemeasurable (f := f) hf.aestronglyMeasurable
    rw [hp.map_eq] at e'
    exact e'.symm
  have hsh : shock B Q' =ᵐ[fullLaw n] shock B Q := by
    filter_upwards [before_ae hae,after_ae hae] with q a b
    simp only [shock,a,b]
  refine ⟨?_,?_,?_⟩
  · have := hp.integrable_comp_of_integrable h₁.1
    exact this.congr (ae_of_all _ fun V => (hst V).symm)
  · simp_rw [hst]
    rw [hmap (f := fun V => |strike B Q' 0 1 V|) hmS.abs]
    refine h₁.2.1.trans (integral_congr_ae ?_).le
    filter_upwards [hsh] with q hq
    rw [hq]
  · have e : (∫ V, ℓ V * strike B Q (π 0) (π 1) V) = ∫ V, ℓ (V ∘ π) * strike B Q' 0 1 (V ∘ π) := by
      refine integral_congr_ae ?_
      filter_upwards [hsℓ π] with V hV
      rw [hst,hV]
    rw [e,hmap (f := fun V => ℓ V * strike B Q' 0 1 V) (hℓ.mul hmS),h₁.2.2]
    refine integral_congr_ae ?_
    filter_upwards [hsh] with q hq
    rw [hq]

/-- The generator against a symmetric bounded function. -/
theorem generator_dual (hB : Fair B) {Q ℓ : Law (n+2)} (hm : Measurable Q) (h : Integrable Q)
    (hs : ∀ π : Equiv.Perm (Fin (n+2)), ∀ᵐ V, Q (V ∘ π) = Q V) (hℓ : Measurable ℓ) {C : ℝ} (hC : ∀ V, |ℓ V| ≤ C)
    (hsℓ : ∀ π : Equiv.Perm (Fin (n+2)), ∀ᵐ V, ℓ (V ∘ π) = ℓ V) :
    Integrable (generator B Q) ∧ (∫ V, ℓ V * generator B Q V) = (((n+2 : ℕ) : ℝ)/4) *
      ∫ q, rateAt B q.1 * (before Q q - after Q q) * (after ℓ q - before ℓ q) ∂fullLaw n := by
  have hp (i j : Fin (n+2)) (hij : i < j) := strike_pair hB hm h hs hℓ hC hsℓ hij.ne
  have hI (i j : Fin (n+2)) : Integrable (fun V => if i < j then strike B Q i j V else 0) := by
    by_cases hij : i < j
    · simp only [if_pos hij]
      exact (hp i j hij).1
    · simp only [if_neg hij]
      exact integrable_zero _ _ _
  have hI' (i j : Fin (n+2)) : Integrable (fun V => ℓ V * if i < j then strike B Q i j V else 0) :=
    (hI i j).bdd_mul (c := C) hℓ.aestronglyMeasurable (ae_of_all _ hC)
  constructor
  · exact (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hI i j).div_const _
  · have hN : (((n+2 : ℕ) : ℝ) - 1) ≠ 0 := by
      push_cast
      have : (0:ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have e (V) : ℓ V * generator B Q V = (∑ i, ∑ j, ℓ V * if i < j then strike B Q i j V else 0) / (((n+2 : ℕ) : ℝ) - 1) := by
      rw [generator_eq]
      simp only [← Finset.mul_sum]
      ring
    simp_rw [e]
    rw [integral_div,integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hI' i j]
    simp_rw [integral_finsetSum _ fun j _ => hI' _ j]
    have e' (i j : Fin (n+2)) : (∫ V, ℓ V * if i < j then strike B Q i j V else 0) =
        if i < j then ∫ q, before ℓ q * shock B Q q ∂fullLaw n else 0 := by
      by_cases hij : i < j
      · simp only [if_pos hij]
        exact (hp i j hij).2.2
      · simp [if_neg hij]
    simp_rw [e']
    rw [pair_count,← (shock_dual hB h hℓ hC).2.2]
    field_simp
    ring

/-- The size of the generator in the mean. -/
theorem generator_bound (hB : Fair B) : ∃ K, 0 ≤ K ∧ ∀ Q : Law (n+2), Measurable Q → Integrable Q →
    (∀ π : Equiv.Perm (Fin (n+2)), ∀ᵐ V, Q (V ∘ π) = Q V) →
    Integrable (generator B Q) ∧ (∫ V, |generator B Q V|) ≤ K * ∫ V, |Q V| := by
  obtain ⟨C,hC0,hC⟩ := fair_sides (n := n) hB
  let N : ℝ := ((n+2 : ℕ) : ℝ)
  have hN : 1 ≤ N - 1 := by
    simp only [N]
    push_cast
    have : (0:ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  refine ⟨N * (N * (2 * C)),by positivity,fun Q hm h hs => ?_⟩
  have hg := (generator_dual hB hm h hs (ℓ := fun _ => 1) measurable_const (C := 1) (by simp) (by simp)).1
  refine ⟨hg,?_⟩
  have hsh : (∫ q, |shock B Q q| ∂fullLaw n) ≤ 2 * C * ∫ V, |Q V| := by
    obtain ⟨⟨i₁,l₁⟩,i₂,l₂⟩ := hC Q h
    refine (integral_mono (shock_int hB h).abs (i₂.abs.add i₁.abs) fun q => ?_).trans ?_
    · change |rateAt B q.1 * (after Q q - before Q q)| ≤ |rateAt B q.1 * after Q q| + |rateAt B q.1 * before Q q|
      rw [mul_sub]
      exact abs_sub _ _
    · have := integral_add i₂.abs i₁.abs
      refine (le_of_eq this).trans ?_
      linarith
  let S (i j : Fin (n+2)) (V : State (n+2)) : ℝ := if i < j then strike B Q i j V else 0
  have hS (i j) : Integrable (S i j) ∧ (∫ V, |S i j V|) ≤ 2 * C * ∫ V, |Q V| := by
    by_cases hij : i < j
    · simp only [S,if_pos hij]
      have := strike_pair hB hm h hs (ℓ := fun _ => 1) measurable_const (C := 1) (by simp) (by simp) hij.ne
      exact ⟨this.1,this.2.1.trans hsh⟩
    · simp only [S,if_neg hij,abs_zero,integral_zero]
      exact ⟨integrable_zero _ _ _,mul_nonneg (by positivity) (integral_nonneg fun _ => abs_nonneg _)⟩
  have hle (V) : |generator B Q V| ≤ ∑ i, ∑ j, |S i j V| := by
    rw [generator_eq,abs_div,abs_of_pos (by linarith : 0 < N - 1)]
    refine (div_le_self (abs_nonneg _) hN).trans ?_
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
  have hi₂ (i) : Integrable (fun V => ∑ j, |S i j V|) := integrable_finsetSum _ fun j _ => (hS i j).1.abs
  refine (integral_mono hg.abs (integrable_finsetSum _ fun i _ => hi₂ i) hle).trans ?_
  rw [integral_finsetSum _ fun i _ => hi₂ i]
  simp_rw [integral_finsetSum _ fun j _ => (hS _ j).1.abs]
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (hS i j).2).trans (le_of_eq ?_)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,N]
  ring

theorem drive_meas (hB : Fair B) {P : ℝ → Law (n+2)} (hP : Measurable (Function.uncurry P)) : Measurable (drive B P) := by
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

theorem drive_int (hB : Fair B) {P : ℝ → Law (n+2)} (h : MasterAt B P) {s t : ℝ} (hs : 0 ≤ s) :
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
theorem common_primitive (hB : Fair B) {P : ℝ → Law (n+2)} (h : MasterAt B P) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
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
theorem drive_dual (hB : Fair B) {P : ℝ → Law (n+2)} (h : MasterAt B P) {s t : ℝ} (hs : 0 ≤ s)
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

theorem weak_of_master (hB : Fair B) {P : ℝ → Law (n+2)} (h : MasterAt B P) : WeakMaster B P := by
  rintro Φ hΦ ⟨C,hC⟩ hs s t hs0 hst
  rw [← (drive_dual hB h (t := t) hs0 (L := fun _ => Φ) (hΦ.comp measurable_snd) (fun _ => hC)
    (fun _ _ π => ae_of_all _ (hs π))).2.2]
  refine integral_congr_ae ?_
  filter_upwards [common_primitive hB h hs0 hst] with V hV
  rw [hV.1,integral_const_mul]

/-- The law of the conserved sums is constant. -/
theorem same_of_master (hB : Fair B) {P : ℝ → Law (n+2)} (h : MasterAt B P) {f : Vel × ℝ → ℝ≥0∞} (hf : Measurable f)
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

variable {P : ℝ → Law (n+2)} {u : Vel} {θ : ℝ}

/-- The identity for one cut. -/
theorem cut_identity (hB : Fair B) (h : MasterAt B P) (hθ : 0 < θ) (m : ℕ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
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

/-- Lemma 8.1, with equality. -/
theorem entropy_of_master (hB : Fair B) (h : MasterAt B P) (hθ : 0 < θ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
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

/-- Lemma 8.1 for a bounded rate, together with the weak form of the equation. -/
theorem herd_of_fair (hB : Fair B) {P : ℝ → Law (n+2)} (h : MasterAt B P) {u : Vel} {θ : ℝ} (hθ : 0 < θ) :
    Herd B (maxwellian 1 u θ) P ∧ WeakMaster B P :=
  ⟨⟨h.1,fun t ht => (h.2 t ht).1,fun _ hf _ ht => same_of_master hB h hf ht,
    fun _ _ hs hst => (entropy_of_master hB h hθ hs hst).le⟩,weak_of_master hB h⟩

variable {γ : ℝ} {b : ℝ → ℝ}

/-- The kernel with a cut of the relative speed only. -/
def rim (γ : ℝ) (b : ℝ → ℝ) (r : ℝ) : Kernel := fun k σ => min (‖k‖ ^ γ) r * max 0 (b (angle k σ))

/-- The total rate of an angular function with a finite integral. -/
theorem angle_total (hb : Measurable b) (h : angularMoment b 0 < ⊤) : ∃ C, 0 ≤ C ∧ ∀ k : Vel, k ≠ 0 →
    (∫⁻ σ, ENNReal.ofReal (max 0 (b (angle k σ))) ∂sphereLaw) ≤ ENNReal.ofReal C := by
  refine ⟨(angularMoment b 0).toReal,ENNReal.toReal_nonneg,fun k hk => ?_⟩
  rw [ENNReal.ofReal_toReal h.ne,Graze.sphere_angle (g := fun θ => max 0 (b θ)) (measurable_const.max hb)
    (fun θ => le_max_left _ _) hk]
  refine setLIntegral_mono' measurableSet_Ioo fun θ hθ => ?_
  have hs : 0 ≤ Real.sin θ := (Real.sin_pos_of_mem_Ioo hθ).le
  rcases le_total 0 (b θ) with h0|h0
  · rw [max_eq_right h0]
    simp
  · rw [max_eq_left h0]
    simp

theorem fair_rim (hb : Measurable b) (h : angularMoment b 0 < ⊤) {r : ℝ} (hr : 0 ≤ r) : Fair (rim γ b r) := by
  obtain ⟨C,hC0,hC⟩ := angle_total hb h
  have hk (k : Vel) : 0 ≤ min (‖k‖ ^ γ) r := le_min (Real.rpow_nonneg (norm_nonneg _) _) hr
  have h₀ : 0 ≤ max 0 (b (Real.pi/2)) := le_max_left _ _
  refine ⟨?_,fun k σ => mul_nonneg (hk k) (le_max_left _ _),
    ⟨r * (C + max 0 (b (Real.pi/2))),by positivity,fun k => ?_⟩,fun z => ?_⟩
  · have hi : Measurable (fun p : Vel × Direction => impact (((0:Vel),p.1),p.2)) := impact_meas.comp (by fun_prop)
    have hn : Measurable (fun p : Vel × Direction => ‖p.1‖^γ) := by fun_prop
    exact (hn.min measurable_const).mul (measurable_const.max (hb.comp hi))
  · have h₁ : (∫⁻ σ, ENNReal.ofReal (rim γ b r k σ) ∂sphereLaw) =
        ENNReal.ofReal (min (‖k‖ ^ γ) r) * ∫⁻ σ, ENNReal.ofReal (max 0 (b (angle k σ))) ∂sphereLaw := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_congr fun σ => ENNReal.ofReal_mul (hk k)
    have h₂ : (∫⁻ σ, ENNReal.ofReal (max 0 (b (angle k σ))) ∂sphereLaw) ≤ ENNReal.ofReal (C + max 0 (b (Real.pi/2))) := by
      by_cases h0 : k = 0
      · have : IsProbabilityMeasure sphereLaw := ⟨sphere_univ⟩
        have ha (σ : Direction) : angle k σ = Real.pi/2 := by simp [angle,h0]
        simp only [ha,lintegral_const,measure_univ,mul_one]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      · exact (hC k h0).trans (ENNReal.ofReal_le_ofReal (by linarith))
    rw [h₁,ENNReal.ofReal_mul hr]
    exact mul_le_mul (ENNReal.ofReal_le_ofReal (min_le_right _ _)) h₂ (by positivity) (by positivity)
  · have hn : ‖(reverseCollision z).1.2‖ = ‖z.1.2‖ := norm_direction_scaled _ _
    change min (‖(reverseCollision z).1.2‖^γ) r * max 0 (b (impact (reverseCollision z))) = _
    rw [hn,reverse_angle]
    rfl

theorem rate_limit (z : Collision) {p : ℕ → ℕ} (hp : Tendsto p atTop atTop) :
    ∀ᶠ k in atTop, rateAt (rim γ b (lev (p k))) z = rateAt (power γ b) z := by
  filter_upwards [(lev_limit.comp hp).eventually (eventually_ge_atTop (‖z.1.2‖ ^ γ))] with k h₁
  simp only [rateAt,rim,power]
  simp only [Function.comp_apply] at h₁
  rw [min_eq_left h₁]

variable {P : ℝ → Law (n+2)} {U : ℕ → ℝ → Law (n+2)} {u : Vel} {θ : ℝ}

/-- The production of the cut entropy, below the limit. -/
theorem cutDiss_lower (hb : Measurable b) (hb0 : angularMoment b 0 < ⊤) (hθ : 0 < θ) (m : ℕ) {Q : ℕ → Law (n+2)} {R : Law (n+2)}
    (hQ : ∀ k, SymmetricProb (Q k)) (hR : SymmetricProb R) (hl : Tendsto (fun k => ∫ V, |Q k V - R V|) atTop (𝓝 0)) :
    (∫⁻ q, ENNReal.ofReal (cutDiss m (rateAt (power γ b) q.1) (after R q) (before R q)
      (before (tensor (maxwellian 1 u θ) (n+2)) q)) ∂fullLaw n) ≤
    liminf (fun k => ∫⁻ q, ENNReal.ofReal (cutDiss m (rateAt (rim γ b (lev k)) q.1) (after (Q k) q)
      (before (Q k) q) (before (tensor (maxwellian 1 u θ) (n+2)) q)) ∂fullLaw n) atTop := by
  have hw : Measurable (tensor (maxwellian 1 u θ) (n+2)) := tensor_meas (maxwellian_meas 1 u θ) (n+2)
  refine lsc_pair (a := fun k => after (Q k)) (b := fun k => before (Q k))
    (G := fun k q x y => ENNReal.ofReal (cutDiss m (rateAt (rim γ b (lev k)) q.1) x y
      (before (tensor (maxwellian 1 u θ) (n+2)) q)))
    (G₀ := fun q x y => ENNReal.ofReal (cutDiss m (rateAt (power γ b) q.1) x y
      (before (tensor (maxwellian 1 u θ) (n+2)) q)))
    (fun k => after_int (hQ k).2.2.1) (after_int hR.2.2.1) (fun k => before_int (hQ k).2.2.1) (before_int hR.2.2.1)
    ?_ ?_ (fun k => ?_) (ae_of_all _ fun q p hp h₁ h₂ => ?_)
  · exact hl.congr fun k => (side_gap (hQ k).2.2.1 hR.2.2.1).1.symm
  · exact hl.congr fun k => (side_gap (hQ k).2.2.1 hR.2.2.1).2.symm
  · have hc := (clog_cont m).measurable
    have ha := after_meas (hQ k).1
    have hbe := before_meas (hQ k).1
    have hwb := before_meas hw
    exact ((rate_full_meas (fair_rim hb hb0 (lev_pos k).le)).mul ((ha.sub hbe).mul
      ((hc.comp (ha.div hwb)).sub (hc.comp (hbe.div hwb))))).ennreal_ofReal.aemeasurable
  · have h₃ := (ENNReal.continuous_ofReal.tendsto _).comp (((cutDiss_cont m (rateAt (power γ b) q.1)
      (before (tensor (maxwellian 1 u θ) (n+2)) q)).tendsto (after R q,before R q)).comp (h₁.prodMk_nhds h₂))
    refine h₃.congr' ?_
    filter_upwards [rate_limit (γ := γ) (b := b) q.1 hp] with k hk
    simp only [Function.comp_apply,hk]

/-- The inequality for one cut passes to the limit without cut-off. -/
theorem cut_passage (hb : Measurable b) (hb0 : angularMoment b 0 < ⊤) (hθ : 0 < θ) (hU : ∀ k, MasterAt (rim γ b (lev k)) (U k))
    (hPm : Measurable (Function.uncurry P)) (hP : ∀ t, 0 ≤ t → SymmetricProb (P t))
    (hl : ∀ t, 0 ≤ t → Tendsto (fun k => ∫ V, |U k t V - P t V|) atTop (𝓝 0)) (m : ℕ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    (∫⁻ V, ENNReal.ofReal (cutEnt m u θ (P t) V)) + ENNReal.ofReal (((n+2 : ℕ) : ℝ)/4) * (∫⁻ τ in Ioc s t, ∫⁻ q,
      ENNReal.ofReal (cutDiss m (rateAt (power γ b) q.1) (after (P τ) q) (before (P τ) q)
        (before (tensor (maxwellian 1 u θ) (n+2)) q)) ∂fullLaw n) ≤
      ∫⁻ V, ENNReal.ofReal (cutEnt m u θ (P s) V) := by
  have hσ := full_sigma (n := n)
  have hM (k) := fair_rim (γ := γ) hb hb0 (lev_pos k).le
  have hUs (k t) (ht : 0 ≤ t) := ((hU k).2 t ht).1
  have ht := hs.trans hst
  let E (Q : Law (n+2)) := ∫⁻ V, ENNReal.ofReal (cutEnt m u θ Q V)
  let I (k : ℕ) (τ : ℝ) := ∫⁻ q, ENNReal.ofReal (cutDiss m (rateAt (rim γ b (lev k)) q.1) (after (U k τ) q)
    (before (U k τ) q) (before (tensor (maxwellian 1 u θ) (n+2)) q)) ∂fullLaw n
  let c := ENNReal.ofReal (((n+2 : ℕ) : ℝ)/4)
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hct : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hEt : ∀ Q : Law (n+2), SymmetricProb Q → E Q ≠ ⊤ := fun Q hQ =>
    ((cutEnt_int (u := u) hθ m hQ.1 hQ.2.2.1).lintegral_lt_top).ne
  have h₁ := cutEnt_limit (u := u) hθ m (fun k => hUs k t ht) (hP t ht) (hl t ht)
  have h₂ := cutEnt_limit (u := u) hθ m (fun k => hUs k s hs) (hP s hs) (hl s hs)
  have hid (k) : E (U k t) + c * (∫⁻ τ in Ioc s t, I k τ) = E (U k s) := cut_identity (hM k) (hU k) hθ m hs hst
  have hle : E (P t) ≤ E (P s) := le_of_tendsto_of_tendsto h₁ h₂ (Eventually.of_forall fun k => by
    change E (U k t) ≤ E (U k s)
    rw [← hid k]
    exact le_self_add)
  have hA : Tendsto (fun k => c * ∫⁻ τ in Ioc s t, I k τ) atTop (𝓝 (E (P s) - E (P t))) := by
    refine (ENNReal.Tendsto.sub h₂ h₁ (Or.inl (hEt _ (hP s hs)))).congr fun k => ?_
    change E (U k s) - E (U k t) = _
    rw [← hid k]
    exact ENNReal.add_sub_cancel_left (hEt _ (hUs k t ht))
  have hw : Measurable (tensor (maxwellian 1 u θ) (n+2)) := tensor_meas (maxwellian_meas 1 u θ) (n+2)
  have hIm (k) : Measurable (I k) := by
    have ha : Measurable (fun x : ℝ × (Collision × State n) => after (U k x.1) x.2) :=
      (hU k).1.comp (measurable_fst.prodMk (after_preserving.measurable.comp measurable_snd))
    have hbe : Measurable (fun x : ℝ × (Collision × State n) => before (U k x.1) x.2) :=
      (hU k).1.comp (measurable_fst.prodMk (before_preserving.measurable.comp measurable_snd))
    have hwb : Measurable (fun x : ℝ × (Collision × State n) => before (tensor (maxwellian 1 u θ) (n+2)) x.2) :=
      (before_meas hw).comp measurable_snd
    have hcm := (clog_cont m).measurable
    have : Measurable (fun x : ℝ × (Collision × State n) => ENNReal.ofReal (cutDiss m
        (rateAt (rim γ b (lev k)) x.2.1) (after (U k x.1) x.2) (before (U k x.1) x.2)
        (before (tensor (maxwellian 1 u θ) (n+2)) x.2))) :=
      (((rate_full_meas (hM k)).comp measurable_snd).mul ((ha.sub hbe).mul ((hcm.comp (ha.div hwb)).sub
        (hcm.comp (hbe.div hwb))))).ennreal_ofReal
    exact this.lintegral_prod_right'
  have hlow : (∫⁻ τ in Ioc s t, ∫⁻ q, ENNReal.ofReal (cutDiss m (rateAt (power γ b) q.1) (after (P τ) q) (before (P τ) q)
        (before (tensor (maxwellian 1 u θ) (n+2)) q)) ∂fullLaw n) ≤ liminf (fun k => ∫⁻ τ in Ioc s t, I k τ) atTop := by
    refine le_trans (lintegral_mono_ae ?_) (lintegral_liminf_le hIm)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    have hτ0 := hs.trans hτ.1.le
    exact cutDiss_lower hb hb0 hθ m (fun k => hUs k τ hτ0) (hP τ hτ0) (hl τ hτ0)
  have hfin : c * (∫⁻ τ in Ioc s t, ∫⁻ q, ENNReal.ofReal (cutDiss m (rateAt (power γ b) q.1) (after (P τ) q) (before (P τ) q)
        (before (tensor (maxwellian 1 u θ) (n+2)) q)) ∂fullLaw n) ≤ E (P s) - E (P t) := by
    refine le_of_forall_gt_imp_ge_of_dense fun C hC => ?_
    have h₃ : ∀ᶠ k in atTop, (∫⁻ τ in Ioc s t, I k τ) ≤ C / c := by
      filter_upwards [hA.eventually (gt_mem_nhds hC)] with k hk
      rw [ENNReal.le_div_iff_mul_le (Or.inl hc0) (Or.inl hct),mul_comm]
      exact hk.le
    have h₄ := hlow.trans (liminf_le_of_frequently_le' h₃.frequently)
    rwa [ENNReal.le_div_iff_mul_le (Or.inl hc0) (Or.inl hct),mul_comm] at h₄
  change E (P t) + _ ≤ E (P s)
  exact (add_le_add_right hfin _).trans (add_tsub_cancel_of_le hle).le

/-- The level of the cut-off with which a state of bounded energy is not cut. -/
theorem cool_rate (h0 : 0 ≤ γ) (h1 : γ ≤ 1) {R r : ℝ}
    (hr : 1 + 2*R ≤ r) {V : State (n+2)} (hV : cool R V ≠ 0) {i j : Fin (n+2)} (hij : i ≠ j)
    (σ : Direction) : rim γ b r (V i - V j) σ = power γ b (V i - V j) σ := by
  have hE : (∑ i, ‖V i‖^2) ≤ R := by
    by_contra h
    exact hV (if_neg h)
  have h₁ : ‖V i‖^2 + ‖V j‖^2 ≤ ∑ i, ‖V i‖^2 := by
    rw [← Finset.sum_pair (f := fun i => ‖V i‖^2) hij]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  have h₂ : ‖V i - V j‖^2 ≤ 2 * (‖V i‖^2 + ‖V j‖^2) := by
    have h₃ := norm_sub_le (V i) (V j)
    have h₄ := norm_nonneg (V i - V j)
    nlinarith [sq_nonneg (‖V i‖ - ‖V j‖)]
  have h₃ : ‖V i - V j‖^γ ≤ r := (power_square h0 h1 (norm_nonneg _)).trans (by linarith)
  rw [rim,min_eq_left h₃]
  rfl

/-- The part of a state with bounded energy moves with the bounded rate. -/
theorem cool_generator (h0 : 0 ≤ γ) (h1 : γ ≤ 1) {R r : ℝ}
    (hr : 1 + 2*R ≤ r) (Q : Law (n+2)) (a : ℝ) (V : State (n+2)) :
    generator (rim γ b r) (fun V => a * (cool R V * Q V)) V =
      a * cool R V * generator (power γ b) Q V := by
  have hpt {i j : Fin (n+2)} (hij : i ≠ j) (σ : Direction) :
      rim γ b r (V i - V j) σ * (a * (cool R (jumpState i j V σ) * Q (jumpState i j V σ)) -
        a * (cool R V * Q V)) = a * cool R V * (power γ b (V i - V j) σ * (Q (jumpState i j V σ) - Q V)) := by
    rw [cool_jump R hij]
    by_cases hV : cool R V = 0
    · simp [hV]
    · rw [cool_rate h0 h1 hr hV hij]
      ring
  unfold generator
  rw [← mul_div_assoc,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i < j
  · simp only [if_pos hij]
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun σ => hpt hij.ne σ)
  · simp only [if_neg hij,mul_zero]

/-- A product of Maxwellians does not move. -/
theorem steady_master (r : ℝ) (u : Vel) {θ : ℝ} (hθ : 0 < θ) :
    MasterAt (rim γ b r) (fun _ : ℝ => tensor (maxwellian 1 u θ) (n+2)) := by
  let G : Law (n+2) := tensor (maxwellian 1 u θ) (n+2)
  have hGm : Measurable G := tensor_meas (maxwellian_meas 1 u θ) (n+2)
  have hGi {V W : State (n+2)} (h : inv V = inv W) : G V = G W := by simp only [G,tensor_inv,h]
  have hj {i j : Fin (n+2)} (h : i ≠ j) (V : State (n+2)) (σ : Direction) : G (jumpState i j V σ) = G V := by
    have := particle_jump_inv i j h V σ
    exact hGi (Prod.ext this.1 this.2)
  obtain ⟨hg,hm,_⟩ := maxwell_state u hθ
  have h₁ := Marg.tensor_one hg.1 hg.2.1 hg.2.2.1 hm (n+2)
  have hgen (V : State (n+2)) : generator (rim γ b r) G V = 0 := by
    unfold generator
    rw [Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_,zero_div]
    split_ifs with hij
    · simp only [hj hij.ne,sub_self,mul_zero,integral_zero]
    · rfl
  refine ⟨hGm.comp measurable_snd,fun t _ => ⟨⟨hGm,fun V => (tensor_pos hθ V).le,h₁.1,h₁.2.1,
    fun π => ae_of_all _ fun V => hGi (inv_perm π V)⟩,ae_of_all _ fun V => ae_of_all _ fun s i j hij => ?_,
    ae_of_all _ fun V => ⟨?_,?_⟩⟩⟩
  · have : (fun σ => rim γ b r (V i - V j) σ * (G (jumpState i j V σ) - G V)) = fun _ => 0 := by
      funext σ
      rw [hj hij.ne,sub_self,mul_zero]
    change Integrable (fun σ => rim γ b r (V i - V j) σ * (G (jumpState i j V σ) - G V)) sphereLaw
    rw [this]
    exact integrable_zero _ _ _
  · have : (fun _ : ℝ => generator (rim γ b r) G V) = fun _ => 0 := funext fun _ => hgen V
    change IntegrableOn (fun _ : ℝ => generator (rim γ b r) G V) _
    rw [this]
    exact integrableOn_zero
  · change G V - G V = ∫ _ in Ioc 0 t, generator (rim γ b r) G V
    simp only [hgen,integral_zero,sub_self]

section herd

/-- The mass of the states with bounded energy is constant. -/
theorem cool_mass (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (hb : Measurable b) (hb0 : angularMoment b 0 < ⊤)
    (h : MasterAt (power γ b) P) (R : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ V, cool R V * P t V) = ∫ V, cool R V * P 0 V := by
  obtain ⟨r,hr₁,hr₂⟩ : ∃ r : ℝ, 1 + 2*R ≤ r ∧ 0 ≤ r := ⟨max (1+2*R) 0,le_max_left _ _,le_max_right _ _⟩
  obtain ⟨B,hBe⟩ : ∃ B : Kernel, B = rim γ b r := ⟨_,rfl⟩
  have hB : Fair B := hBe ▸ fair_rim hb hb0 hr₂
  let F (s : ℝ) : Law (n+2) := fun V => cool R V * P s V
  have hFm : Measurable (Function.uncurry F) := ((cool_meas R).comp measurable_snd).mul h.1
  have hS (s : ℝ) (hs : 0 ≤ s) := (h.2 s hs).1
  have hF1 (s : ℝ) (hs : 0 ≤ s) : Measurable (F s) := (cool_meas R).mul (hS s hs).1
  have hFi (s : ℝ) (hs : 0 ≤ s) : Integrable (F s) :=
    (hS s hs).2.2.1.bdd_mul (c := 1) (cool_meas R).aestronglyMeasurable (ae_of_all _ (cool_abs R))
  have hFs (s : ℝ) (hs : 0 ≤ s) (π : Equiv.Perm (Fin (n+2))) : ∀ᵐ V, F s (V ∘ π) = F s V := by
    filter_upwards [(hS s hs).2.2.2.2 π] with V hV
    simp only [F,hV,cool_inv R (inv_perm π V)]
  have hgen (s : ℝ) (V : State (n+2)) : generator B (F s) V = cool R V * generator (power γ b) (P s) V := by
    have h₁ := cool_generator (b := b) h0 h1 hr₁ (P s) 1 V
    have h₂ : (fun V => (1:ℝ) * (cool R V * P s V)) = F s := funext fun V => one_mul _
    rw [h₂,one_mul] at h₁
    rw [hBe]
    exact h₁
  obtain ⟨K,hK,hbd⟩ := generator_bound (n := n) hB
  have hdm := drive_meas hB hFm
  have hdi : Integrable (drive B F) ((volume.restrict (Ioc 0 t)).prod volume) := by
    rw [integrable_prod_iff hdm.aestronglyMeasurable]
    have hg (s : ℝ) (hs : s ∈ Ioc 0 t) := hbd (F s) (hF1 s hs.1.le) (hFi s hs.1.le) (hFs s hs.1.le)
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact (hg s hs).1
    · refine (integrable_const K).mono' hdm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      refine ((hg s hs).2).trans ?_
      have h₁ : (∫ V, |F s V|) ≤ 1 := by
        rw [← (hS s hs.1.le).2.2.2.1]
        refine integral_mono (hFi s hs.1.le).abs (hS s hs.1.le).2.2.1 fun V => ?_
        rw [abs_mul,abs_of_nonneg ((hS s hs.1.le).2.1 V)]
        exact mul_le_of_le_one_left ((hS s hs.1.le).2.1 V) (cool_abs R V)
      exact mul_le_of_le_one_right hK h₁
  have hz : (∫ V, (F t V - F 0 V)) = 0 := by
    have h₁ : (∫ V, (F t V - F 0 V)) = ∫ V, ∫ s in Ioc 0 t, drive B F (s,V) := by
      refine integral_congr_ae ?_
      filter_upwards [(h.2 t ht).2.2] with V hV
      simp only [F,drive,hgen,integral_const_mul]
      rw [← mul_sub,hV.2]
    rw [h₁,integral_integral_swap (f := fun V s => drive B F (s,V)) hdi.swap]
    refine (setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_).trans (integral_zero _ _)
    have h₂ := (generator_dual hB (hF1 s hs.1.le) (hFi s hs.1.le) (hFs s hs.1.le) (ℓ := fun _ => 1)
      measurable_const (C := 1) (fun _ => by simp) (fun _ => ae_of_all _ fun _ => rfl)).2
    have h₃ (q : Collision × State n) : after (fun _ : State (n+2) => (1:ℝ)) q - before (fun _ => 1) q = 0 := sub_self _
    simp only [h₃,mul_zero,integral_zero,one_mul] at h₂
    exact h₂
  rw [integral_sub (hFi t ht) (hFi 0 le_rfl)] at hz
  linarith

/-- The approximation by systems with a cut-off: states with bounded energy, with their mass one. -/
theorem cool_systems (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (hb : Measurable b) (hb0 : angularMoment b 0 < ⊤)
    (h : MasterAt (power γ b) P) : ∃ (U : ℕ → ℝ → Law (n+2)) (a : ℕ → ℝ),
      (∀ k, MasterAt (rim γ b (lev k)) (U k)) ∧ Tendsto a atTop (𝓝 1) ∧
      ∀ᶠ k in atTop, 0 ≤ a k ∧ a k ≤ 2 ∧ (∀ t V, U k t V = a k * (cool (k/2) V * P t V)) ∧
        1 + 2*((k:ℝ)/2) ≤ lev k := by
  let R (k : ℕ) : ℝ := k/2
  have hRl : Tendsto R atTop atTop := tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)
  let m (k : ℕ) := ∫ V, cool (R k) V * P 0 V
  have hS (s : ℝ) (hs : 0 ≤ s) := (h.2 s hs).1
  have hml : Tendsto m atTop (𝓝 1) := by
    rw [← (hS 0 le_rfl).2.2.2.1]
    refine tendsto_integral_of_dominated_convergence (P 0) (fun k => ((cool_meas _).mul (hS 0 le_rfl).1).aestronglyMeasurable)
      (hS 0 le_rfl).2.2.1 (fun k => ae_of_all _ fun V => ?_) (ae_of_all _ fun V => ?_)
    · rw [norm_mul,Real.norm_of_nonneg ((hS 0 le_rfl).2.1 V)]
      exact mul_le_of_le_one_left ((hS 0 le_rfl).2.1 V) (cool_abs _ V)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [cool_limit V hRl] with k hk
      rw [hk,one_mul]
  have hev : ∀ᶠ k in atTop, 1/2 ≤ m k := hml.eventually (Ici_mem_nhds (by norm_num : (1/2:ℝ) < 1))
  obtain ⟨K,hK⟩ := eventually_atTop.mp hev
  classical
  refine ⟨fun k => if K ≤ k then fun t V => (m k)⁻¹ * (cool (R k) V * P t V) else
    fun _ => tensor (maxwellian 1 0 1) (n+2),fun k => (m k)⁻¹,fun k => ?_,?_,?_⟩
  · by_cases hk : K ≤ k
    · simp only [if_pos hk]
      have hm := hK k hk
      have hm0 : 0 < m k := by linarith
      have hlev : 1 + 2*(R k) ≤ lev k := by simp only [R,lev]; linarith
      let F (t : ℝ) : Law (n+2) := fun V => (m k)⁻¹ * (cool (R k) V * P t V)
      have hgen (s : ℝ) (V : State (n+2)) : generator (rim γ b (lev k)) (F s) V =
          (m k)⁻¹ * cool (R k) V * generator (power γ b) (P s) V := cool_generator h0 h1 hlev (P s) _ V
      refine ⟨measurable_const.mul (((cool_meas _).comp measurable_snd).mul h.1),fun t ht => ⟨⟨?_,fun V => ?_,?_,?_,fun π => ?_⟩,?_,?_⟩⟩
      · exact measurable_const.mul ((cool_meas _).mul (hS t ht).1)
      · exact mul_nonneg (inv_nonneg.mpr hm0.le) (mul_nonneg (cool_nn _ V) ((hS t ht).2.1 V))
      · exact ((hS t ht).2.2.1.bdd_mul (c := 1) (cool_meas _).aestronglyMeasurable (ae_of_all _ (cool_abs _))).const_mul _
      · rw [integral_const_mul,cool_mass h0 h1 hb hb0 h (R k) ht]
        exact inv_mul_cancel₀ hm0.ne'
      · filter_upwards [(hS t ht).2.2.2.2 π] with V hV
        rw [hV,cool_inv _ (inv_perm π V)]
      · filter_upwards [(h.2 t ht).2.1] with V hV
        filter_upwards [hV] with s hs i j hij
        refine ((hs i j hij).const_mul ((m k)⁻¹ * cool (R k) V)).congr (ae_of_all _ fun σ => ?_)
        simp only
        rw [cool_jump _ hij.ne]
        by_cases hV0 : cool (R k) V = 0
        · simp [hV0]
        · rw [cool_rate h0 h1 hlev hV0 hij.ne]
          ring
      · filter_upwards [(h.2 t ht).2.2] with V hV
        change IntegrableOn (fun s => generator (rim γ b (lev k)) (F s) V) _ ∧ F t V - F 0 V =
          ∫ s in Ioc 0 t, generator (rim γ b (lev k)) (F s) V
        simp only [hgen]
        refine ⟨hV.1.const_mul _,?_⟩
        rw [integral_const_mul,← hV.2]
        simp only [F]
        ring
    · simp only [if_neg hk]
      exact steady_master _ 0 one_pos
  · have := hml.inv₀ one_ne_zero
    rwa [inv_one] at this
  · filter_upwards [eventually_ge_atTop K] with k hk
    have hm := hK k hk
    refine ⟨inv_nonneg.mpr (by linarith),?_,fun t V => by simp only [if_pos hk]; rfl,by simp only [lev]; linarith⟩
    exact (inv_anti₀ (by norm_num) hm).trans (by norm_num)

theorem cool_close {U : ℕ → ℝ → Law (n+2)} {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 1)) {t : ℝ} (hS : SymmetricProb (P t))
    (hU : ∀ᶠ k in atTop, 0 ≤ a k ∧ a k ≤ 2 ∧ (∀ t V, U k t V = a k * (cool ((k:ℝ)/2) V * P t V)) ∧
      1 + 2*((k:ℝ)/2) ≤ lev k) :
    Tendsto (fun k => ∫ V, |U k t V - P t V|) atTop (𝓝 0) := by
  have hRl : Tendsto (fun k : ℕ => (k:ℝ)/2) atTop atTop := tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)
  have h : Tendsto (fun k => ∫ V, |a k * (cool ((k:ℝ)/2) V * P t V) - P t V|) atTop (𝓝 (∫ _ : State (n+2), (0:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun V => 3 * P t V) (Eventually.of_forall fun k =>
      ((measurable_const.mul ((cool_meas _).mul hS.1)).sub hS.1).abs.aestronglyMeasurable) ?_ (hS.2.2.1.const_mul 3)
      (ae_of_all _ fun V => ?_)
    · filter_upwards [hU] with k hk
      refine ae_of_all _ fun V => ?_
      have hP := hS.2.1 V
      have h₁ := mul_nonneg (cool_nn ((k:ℝ)/2) V) hP
      have h₂ : cool ((k:ℝ)/2) V * P t V ≤ P t V := mul_le_of_le_one_left hP (cool_le _ V)
      have h₃ := mul_nonneg hk.1 h₁
      have h₄ := mul_le_mul hk.2.1 h₂ h₁ (by norm_num)
      rw [Real.norm_eq_abs,abs_abs]
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    · have h₁ : Tendsto (fun k => |a k * (cool ((k:ℝ)/2) V * P t V) - P t V|) atTop (𝓝 |1 * (1 * P t V) - P t V|) := by
        refine ((ha.mul ((tendsto_const_nhds.congr' ?_).mul_const _)).sub_const _).abs
        filter_upwards [cool_limit V hRl] with k hk using hk.symm
      simpa using h₁
  rw [integral_zero] at h
  refine h.congr' ?_
  filter_upwards [hU] with k hk
  simp only [hk.2.2.1]

/-- Lemma 8.1 for hard potentials, without a cut-off. -/
theorem herd_free (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (hb : Measurable b) (hb0 : angularMoment b 0 < ⊤) (h : MasterAt (power γ b) P) {u : Vel} {θ : ℝ}
    (hθ : 0 < θ) : Herd (power γ b) (maxwellian 1 u θ) P := by
  obtain ⟨U,a,hUm,ha,hUe⟩ := cool_systems h0 h1 hb hb0 h
  have hS (s : ℝ) (hs : 0 ≤ s) := (h.2 s hs).1
  have hcl (t : ℝ) (ht : 0 ≤ t) := cool_close ha (hS t ht) hUe
  have hpm : Measurable (Function.uncurry (power γ b)) := by
    have := cutoff_meas (γ := γ) hb ⊤
    simpa [cutoff] using this
  refine ⟨h.1,hS,fun f hf t ht => ?_,fun s t hs hst => ?_⟩
  · have hmap : (lawOf (P t)).map inv = (lawOf (P 0)).map inv := by
      ext E hE
      rw [Measure.map_apply inv_meas hE,Measure.map_apply inv_meas hE,lawOf_apply (hS t ht) (inv_meas hE),
        lawOf_apply (hS 0 le_rfl) (inv_meas hE)]
      let Φ : State (n+2) → ℝ := (inv ⁻¹' E).indicator fun _ => 1
      have hΦ : Measurable Φ := measurable_const.indicator (inv_meas hE)
      have hΦb (V) : |Φ V| ≤ 1 := by simp only [Φ,indicator]; split_ifs <;> simp
      have hlim (r : ℝ) (hr : 0 ≤ r) : Tendsto (fun k => ∫ V, Φ V * U k r V) atTop (𝓝 (∫ V, Φ V * P r V)) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) (hcl r hr)
        have hUi := ((hUm k).2 r hr).1.2.2.1
        have j₁ : Integrable (fun V => Φ V * U k r V) := hUi.bdd_mul (c := 1) hΦ.aestronglyMeasurable (ae_of_all _ hΦb)
        have j₂ : Integrable (fun V => Φ V * P r V) :=
          (hS r hr).2.2.1.bdd_mul (c := 1) hΦ.aestronglyMeasurable (ae_of_all _ hΦb)
        rw [← integral_sub j₁ j₂]
        refine norm_integral_le_of_norm_le (hUi.sub (hS r hr).2.2.1).abs (ae_of_all _ fun V => ?_)
        rw [← mul_sub,norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hΦb V)
      have he (k) : (∫ V, Φ V * U k t V) = ∫ V, Φ V * U k 0 V := by
        have h₁ := same_of_master (fair_rim hb hb0 (lev_pos k).le) (hUm k)
          (f := E.indicator fun _ => 1) (measurable_const.indicator hE) ht
        have h₂ (r : ℝ) (hr : 0 ≤ r) : (∫⁻ V, (E.indicator (fun _ => (1:ℝ≥0∞))) (inv V) ∂lawOf (U k r)) =
            ENNReal.ofReal (∫ V, Φ V * U k r V) := by
          rw [← lawOf_apply ((hUm k).2 r hr).1 (inv_meas hE)]
          have : (fun V : State (n+2) => (E.indicator (fun _ => (1:ℝ≥0∞))) (inv V)) = (inv ⁻¹' E).indicator fun _ => 1 := rfl
          rw [this,lintegral_indicator (inv_meas hE)]
          simp
        rw [h₂ t ht,h₂ 0 le_rfl] at h₁
        have h₃ (r : ℝ) (hr : 0 ≤ r) : 0 ≤ ∫ V, Φ V * U k r V := integral_nonneg fun V =>
          mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) V) (((hUm k).2 r hr).1.2.1 V)
        exact (ENNReal.ofReal_eq_ofReal_iff (h₃ t ht) (h₃ 0 le_rfl)).mp h₁
      congr 1
      exact tendsto_nhds_unique (hlim t ht) ((hlim 0 le_rfl).congr fun k => (he k).symm)
    change (∫⁻ V, f (inv V) ∂lawOf (P t)) = ∫⁻ V, f (inv V) ∂lawOf (P 0)
    rw [← lintegral_map hf inv_meas,hmap,lintegral_map hf inv_meas]
  · have hp0 (k σ) : 0 ≤ power γ b k σ := mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (le_max_left _ _)
    exact drop_of_cuts hpm hp0 hθ h.1 (fun r hr => hS r (hs.trans hr)) hst fun m =>
      cut_passage hb hb0 hθ hUm h.1 hS hcl m hs hst

end herd

end Kinetic.Kac.Free
end
