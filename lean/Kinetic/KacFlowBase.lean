module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacPair

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac.Flow
variable {n : ℕ} {B : Kernel}

/-! The states together with a direction. -/

theorem state_preserving : MeasurePreserving
    (fun q : Collision × State n => (join q.1.1 q.2, q.1.2)) (fullLaw n)
    ((volume : Measure (State (n+2))).prod sphereLaw) := by
  let := collision_sigma_finite
  let : IsProbabilityMeasure sphereLaw := ⟨sphere_univ⟩
  haveI : SFinite sphereLaw := inferInstance
  haveI : SFinite (volume : Measure (State n)) := inferInstance
  haveI : SFinite (sphereLaw.prod (volume : Measure (State n))) := Measure.prod.instSFinite
  have h₁ : MeasurePreserving (MeasurableEquiv.prodAssoc : (Pair × Direction) × State n ≃ᵐ _)
      (((volume : Measure Pair).prod sphereLaw).prod volume) ((volume : Measure Pair).prod (sphereLaw.prod volume)) :=
    measurePreserving_prodAssoc _ _ _
  have h₂ : MeasurePreserving (fun x : Pair × (Direction × State n) => (x.1,x.2.swap))
      ((volume : Measure Pair).prod (sphereLaw.prod volume)) ((volume : Measure Pair).prod (volume.prod sphereLaw)) :=
    (MeasurePreserving.id _).prod Measure.measurePreserving_swap
  have h₃ : MeasurePreserving (MeasurableEquiv.prodAssoc : (Pair × State n) × Direction ≃ᵐ _).symm
      ((volume : Measure Pair).prod (volume.prod sphereLaw)) (((volume : Measure Pair).prod volume).prod sphereLaw) :=
    (measurePreserving_prodAssoc _ _ _).symm
  have h₄ : MeasurePreserving (fun x : (Pair × State n) × Direction => (join x.1.1 x.1.2, x.2))
      (((volume : Measure Pair).prod volume).prod sphereLaw) (volume.prod sphereLaw) :=
    join_preserving.prod (MeasurePreserving.id _)
  exact h₄.comp (h₃.comp (h₂.comp h₁))

theorem before_preserving : MeasurePreserving (fun q : Collision × State n => join q.1.1 q.2) (fullLaw n) volume := by
  let : IsProbabilityMeasure sphereLaw := ⟨sphere_univ⟩
  exact measurePreserving_fst.comp state_preserving

theorem after_preserving : MeasurePreserving
    (fun q : Collision × State n => join (q.1.1.1, ‖q.1.1.2‖ • q.1.2.val) q.2) (fullLaw n) volume :=
  before_preserving.comp exchange_preserving

theorem before_meas {F : State (n+2) → ℝ} (h : Measurable F) : Measurable (before F) :=
  h.comp before_preserving.measurable
theorem after_meas {F : State (n+2) → ℝ} (h : Measurable F) : Measurable (after F) :=
  h.comp after_preserving.measurable

theorem before_ae {F G : State (n+2) → ℝ} (h : F =ᵐ[volume] G) : before F =ᵐ[fullLaw n] before G :=
  before_preserving.quasiMeasurePreserving.ae_eq_comp h
theorem after_ae {F G : State (n+2) → ℝ} (h : F =ᵐ[volume] G) : after F =ᵐ[fullLaw n] after G :=
  after_preserving.quasiMeasurePreserving.ae_eq_comp h

theorem before_int {F : State (n+2) → ℝ} (h : Integrable F) : Integrable (before F) (fullLaw n) :=
  before_preserving.integrable_comp_of_integrable h
theorem after_int {F : State (n+2) → ℝ} (h : Integrable F) : Integrable (after F) (fullLaw n) :=
  after_preserving.integrable_comp_of_integrable h

theorem before_integral {F : State (n+2) → ℝ} (h : Integrable F) : (∫ q, before F q ∂fullLaw n) = ∫ V, F V := by
  have := integral_map before_preserving.measurable.aemeasurable (f := F)
    (by rw [before_preserving.map_eq]; exact h.aestronglyMeasurable)
  rw [before_preserving.map_eq] at this
  exact this.symm
theorem after_integral {F : State (n+2) → ℝ} (h : Integrable F) : (∫ q, after F q ∂fullLaw n) = ∫ V, F V := by
  have := integral_map after_preserving.measurable.aemeasurable (f := F)
    (by rw [after_preserving.map_eq]; exact h.aestronglyMeasurable)
  rw [after_preserving.map_eq] at this
  exact this.symm

theorem rate_full_meas (hB : Mild B) : Measurable (fun q : Collision × State n => rateAt B q.1) :=
  hB.meas.comp (by fun_prop : Measurable fun q : Collision × State n => (q.1.1.2,q.1.2))

/-- The change of a function in a collision, times the rate. -/
def shock (B : Kernel) (Q : Law (n+2)) (q : Collision × State n) : ℝ := rateAt B q.1 * (after Q q - before Q q)

theorem shock_int (hB : Mild B) {Q : Law (n+2)} (h : Integrable Q) : Integrable (shock B Q) (fullLaw n) := by
  obtain ⟨C,hC⟩ := hB.bdd
  exact ((after_int h).sub (before_int h)).bdd_mul (c := C) (rate_full_meas hB).aestronglyMeasurable
    (ae_of_all _ fun q => (Real.norm_of_nonneg (hB.nonneg q.1.1.2 q.1.2)).le.trans (hC _ _))

/-- Antisymmetry of the exchange. -/
theorem shock_dual (hB : Mild B) {Q ℓ : Law (n+2)} (h : Integrable Q) (hℓ : Measurable ℓ) {C : ℝ} (hC : ∀ V, |ℓ V| ≤ C) :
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

/-! One pair of particles -/

/-- The part of the generator that belongs to the pair `i,j`. -/
def strike (B : Kernel) (Q : Law (n+2)) (i j : Fin (n+2)) (V : State (n+2)) : ℝ :=
  ∫ σ, B (V i - V j) σ * (Q (jumpState i j V σ) - Q V) ∂sphereLaw

theorem jump_meas (i j : Fin (n+2)) : Measurable (fun x : State (n+2) × Direction => jumpState i j x.1 x.2) := by
  unfold jumpState
  refine measurable_pi_iff.2 fun l => ?_
  by_cases h1 : l = j
  · subst h1
    simp only [Function.update_self]
    fun_prop
  · by_cases h0 : l = i
    · subst h0
      simp only [Function.update_of_ne h1,Function.update_self]
      fun_prop
    · simp only [Function.update_of_ne h1,Function.update_of_ne h0]
      fun_prop

theorem strike_meas (hB : Mild B) {X : Type*} [MeasurableSpace X] {Q : X → Law (n+2)}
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
theorem strike_first (hB : Mild B) {Q ℓ : Law (n+2)} (hm : Measurable Q) (h : Integrable Q) (hℓ : Measurable ℓ) {C : ℝ}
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

/-- A relabeling of the particles moves the pair. -/
theorem jump_perm (π : Equiv.Perm (Fin (n+2))) (V : State (n+2)) (σ : Direction) :
    jumpState (π 0) (π 1) V σ ∘ π = jumpState 0 1 (V ∘ π) σ := by
  funext l
  unfold jumpState
  simp only [Function.comp_apply]
  by_cases h1 : l = 1
  · subst h1
    rw [Function.update_self,Function.update_self]
  · by_cases h0 : l = 0
    · subst h0
      rw [Function.update_of_ne (fun h => h1 (π.injective h)),Function.update_self,
        Function.update_of_ne h1,Function.update_self]
    · rw [Function.update_of_ne (fun h => h1 (π.injective h)),Function.update_of_ne (fun h => h0 (π.injective h)),
        Function.update_of_ne h1,Function.update_of_ne h0]
      rfl

theorem perm_preserving (π : Equiv.Perm (Fin (n+2))) :
    MeasurePreserving (fun V : State (n+2) => V ∘ π) volume volume := by
  have h := (volume_measurePreserving_piCongrLeft (fun _ : Fin (n+2) => Vel) π).symm
  refine (?_ : (fun V : State (n+2) => V ∘ π) = _) ▸ h
  funext V
  rfl

theorem pair_perm {i j : Fin (n+2)} (h : i ≠ j) : ∃ π : Equiv.Perm (Fin (n+2)), π 0 = i ∧ π 1 = j := by
  refine ⟨(Equiv.swap (Equiv.swap 0 i 1) j) * Equiv.swap 0 i,?_,?_⟩
  · rw [Equiv.Perm.mul_apply,Equiv.swap_apply_left]
    refine Equiv.swap_apply_of_ne_of_ne ?_ h
    intro hi
    have : Equiv.swap (0 : Fin (n+2)) i 0 = Equiv.swap (0 : Fin (n+2)) i 1 := by rw [Equiv.swap_apply_left]; exact hi
    exact absurd ((Equiv.swap (0 : Fin (n+2)) i).injective this) (by simp)
  · rw [Equiv.Perm.mul_apply,Equiv.swap_apply_left]

/-- Each pair contributes the same. -/
theorem strike_pair (hB : Mild B) {Q ℓ : Law (n+2)} (hm : Measurable Q) (h : Integrable Q)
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

theorem pair_count (N : ℕ) (c : ℝ) : (∑ i : Fin N, ∑ j : Fin N, if i < j then c else 0) = c * (N * (N-1) / 2) := by
  have h₁ : (∑ i : Fin N, ∑ j : Fin N, if i < j then c else 0) = ∑ i : Fin N, ∑ j : Fin N, if j < i then c else 0 :=
    Finset.sum_comm
  have h₂ : (∑ i : Fin N, ∑ j : Fin N, ((if i < j then c else 0) + (if j < i then c else 0) + if i = j then c else 0)) =
      ∑ _i : Fin N, ∑ _j : Fin N, c := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with h | h | h
    · simp [h,h.ne,h.le.not_gt]
    · simp [h]
    · simp [h,h.ne',h.le.not_gt]
  simp only [Finset.sum_add_distrib] at h₂
  rw [← h₁] at h₂
  have h₃ : (∑ i : Fin N, ∑ j : Fin N, if i = j then c else 0) = N * c := by simp
  rw [h₃] at h₂
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h₂
  linarith

theorem generator_eq (Q : Law (n+2)) (V : State (n+2)) : generator B Q V =
    (∑ i, ∑ j, if i < j then strike B Q i j V else 0) / (((n+2 : ℕ) : ℝ) - 1) := rfl

/-- The generator against a symmetric bounded function. -/
theorem generator_dual (hB : Mild B) {Q ℓ : Law (n+2)} (hm : Measurable Q) (h : Integrable Q)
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
theorem generator_bound (hB : Mild B) : ∃ K, 0 ≤ K ∧ ∀ Q : Law (n+2), Measurable Q → Integrable Q →
    (∀ π : Equiv.Perm (Fin (n+2)), ∀ᵐ V, Q (V ∘ π) = Q V) →
    Integrable (generator B Q) ∧ (∫ V, |generator B Q V|) ≤ K * ∫ V, |Q V| := by
  obtain ⟨C,hC⟩ := hB.bdd
  have hC0 : 0 ≤ C := (hB.nonneg 0 ⟨EuclideanSpace.single 0 1,by simp⟩).trans (hC 0 _)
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
    have h₁ := (after_int h.abs).add (before_int h.abs)
    have h₂ : (∫ q, |shock B Q q| ∂fullLaw n) ≤ ∫ q, C * (after (fun V => |Q V|) q + before (fun V => |Q V|) q) ∂fullLaw n := by
      refine integral_mono (shock_int hB h).abs (h₁.const_mul C) fun q => ?_
      change |rateAt B q.1 * (after Q q - before Q q)| ≤ C * (|after Q q| + |before Q q|)
      have h₀ : 0 ≤ rateAt B q.1 := hB.nonneg q.1.1.2 q.1.2
      rw [abs_mul,abs_of_nonneg h₀]
      exact mul_le_mul (hC _ _) (abs_sub _ _) (abs_nonneg _) hC0
    refine h₂.trans (le_of_eq ?_)
    rw [integral_const_mul,integral_add (after_int h.abs) (before_int h.abs),after_integral h.abs,before_integral h.abs]
    ring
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

end Kinetic.Kac.Flow
end
