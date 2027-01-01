module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacFixedGen

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ComplexOrder
namespace Kinetic.Kac.Fixed
open Flow

/-! What the semigroup preserves: the mass, the sign and the names of the particles. -/

variable {n : ℕ} {B : Kernel}

abbrev Space (n : ℕ) := Lp ℂ 1 (volume : Measure (State (n+2)))

theorem total_apply (hB : Mild B) (F : Space n) :
    total hB F = ((front n : ℝ) : ℂ) • ∑ i, ∑ j, (if h : i < j then hitOp hB h.ne else 0 : Space n →L[ℂ] Space n) F := by
  unfold total
  change ((front n : ℝ) : ℂ) • ((∑ i, ∑ j, if h : i < j then hitOp hB h.ne else 0 : Space n →L[ℂ] Space n) F) = _
  rw [run_sum]; simp_rw [run_sum]

/-- The sum over the pairs. -/
def sweep (B : Kernel) (F : State (n+2) → ℂ) (V : State (n+2)) : ℂ := ((front n : ℝ) : ℂ) * ∑ i, ∑ j, if i < j then hit B i j F V else 0

theorem total_coe (hB : Mild B) (F : Space n) : total hB F =ᵐ[volume] sweep B F := by
  rw [total_apply]
  let T (i j : Fin (n+2)) : Space n := (if h : i < j then hitOp hB h.ne else 0 : Space n →L[ℂ] Space n) F
  have hT : ∀ᵐ V, ∀ i j, T i j V = if i < j then hit B i j F V else 0 := by
    rw [ae_all_iff]; intro i
    rw [ae_all_iff]; intro j
    by_cases h : i < j
    · filter_upwards [hitOp_coe hB h.ne F] with V a
      simp only [T,dif_pos h,if_pos h]; exact a
    · filter_upwards [Lp.coeFn_zero ℂ 1 (volume : Measure (State (n+2)))] with V a
      simp only [T,dif_neg h,if_neg h]; exact a
  have h₁ : ∀ᵐ V, ∀ i, (∑ j, T i j : Space n) V = ∑ j, T i j V := by
    rw [ae_all_iff]; intro i
    filter_upwards [Lp.coeFn_finsetSum Finset.univ fun j => T i j] with V a
    rw [a,Finset.sum_apply]
  filter_upwards [hT,h₁,Lp.coeFn_smul ((front n : ℝ) : ℂ) (∑ i, ∑ j, T i j),Lp.coeFn_finsetSum Finset.univ fun i => ∑ j, T i j] with V a b c d
  change (((front n : ℝ) : ℂ) • ∑ i, ∑ j, T i j : Space n) V = _
  rw [c,Pi.smul_apply,d,Finset.sum_apply,smul_eq_mul]
  unfold sweep
  simp_rw [b,a]

theorem sweep_congr {F F' : State (n+2) → ℂ} (h : F =ᵐ[volume] F') : sweep B F =ᵐ[volume] sweep B F' := by
  have : ∀ᵐ V, ∀ i j : Fin (n+2), i < j → hit B i j F V = hit B i j F' V := by
    rw [ae_all_iff]; intro i
    rw [ae_all_iff]; intro j
    by_cases hij : i < j
    · filter_upwards [hit_congr (B := B) hij.ne h] with V a _ using a
    · exact ae_of_all _ fun V h => absurd h hij
  filter_upwards [this] with V a
  unfold sweep
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · exact a i j h
  · rfl

/-- The operator is the generator of the particle system. -/
theorem sweep_real (Q : Law (n+2)) (V : State (n+2)) : sweep B (fun V => (Q V : ℂ)) V = (generator B Q V : ℂ) := by
  have hh (i j : Fin (n+2)) : hit B i j (fun V => (Q V : ℂ)) V = (strike B Q i j V : ℂ) := by
    unfold hit strike
    refine Eq.trans ?_ integral_ofReal
    refine integral_congr_ae (ae_of_all _ fun σ => ?_)
    change ((B (V i - V j) σ : ℝ) : ℂ) * ((Q (jumpState i j V σ) : ℂ) - (Q V : ℂ)) = ((B (V i - V j) σ * (Q (jumpState i j V σ) - Q V) : ℝ) : ℂ)
    push_cast; rfl
  unfold sweep
  simp_rw [hh]
  rw [generator_eq]
  have e : (((n+2 : ℕ) : ℝ) - 1) = ((n+1 : ℕ) : ℝ) := by push_cast; ring
  rw [e]
  have e' : ((front n : ℝ≥0) : ℝ) = (((n+1 : ℕ) : ℝ))⁻¹ := by unfold front; push_cast; rfl
  rw [e',div_eq_inv_mul]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

/-! ### The mass -/

/-- The integral over a set. -/
def massOn (S : Set (State (n+2))) (hS : MeasurableSet S) : Space n →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun F => ∫ V in S, F V
      map_add' := fun F F' => by
        rw [← integral_add (L1.integrable_coeFn F).integrableOn (L1.integrable_coeFn F').integrableOn]
        exact integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_add F F'))
      map_smul' := fun c F => by
        rw [RingHom.id_apply,smul_eq_mul,← integral_const_mul]
        exact integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_smul c F)) } 1 fun F => by
    change ‖∫ V in S, F V‖ ≤ _
    rw [one_mul,L1.norm_eq_integral_norm]
    exact (norm_integral_le_integral_norm _).trans (setIntegral_le_integral (L1.integrable_coeFn F).norm (ae_of_all _ fun _ => norm_nonneg _))

theorem massOn_apply (S : Set (State (n+2))) (hS : MeasurableSet S) (F : Space n) : massOn S hS F = ∫ V in S, F V := rfl

theorem pair_runs (hB : Mild B) {i j : Fin (n+2)} (h : i ≠ j) (F : Space n) {S : Set (State (n+2))} (hS : MeasurableSet S) :
    Integrable (fun z : State (n+2) × State (n+2) => S.indicator (fun _ => (1:ℂ)) z.1 * (F z.2 - F z.1)) (pairLaw B i j) ∧
    (∫ V in S, hit B i j F V) = ∫ z, S.indicator (fun _ => (1:ℂ)) z.1 * (F z.2 - F z.1) ∂pairLaw B i j := by
  haveI := sphere_one
  have hFm := (Lp.stronglyMeasurable F).measurable
  have hℓ : Measurable (S.indicator fun _ => (1:ℂ)) := measurable_const.indicator hS
  have hG : Measurable fun z : State (n+2) × State (n+2) => S.indicator (fun _ => (1:ℂ)) z.1 * (F z.2 - F z.1) :=
    (hℓ.comp measurable_fst).mul ((hFm.comp measurable_snd).sub (hFm.comp measurable_fst))
  have hk := kick_int hB h (L1.integrable_coeFn F)
  have hb (x : State (n+2) × Direction) : ‖S.indicator (fun _ => (1:ℂ)) x.1‖ ≤ 1 := by
    by_cases hx : x.1 ∈ S <;> simp [hx]
  have hk' : Integrable (fun x : State (n+2) × Direction => S.indicator (fun _ => (1:ℂ)) x.1 * kick B i j F x) (mixed n) :=
    hk.bdd_mul (c := 1) (hℓ.comp measurable_fst).aestronglyMeasurable (ae_of_all _ hb)
  have e (x : State (n+2) × Direction) : pace B i j x • (S.indicator (fun _ => (1:ℂ)) x.1 * (F (hop i j x) - F x.1)) =
      S.indicator (fun _ => (1:ℂ)) x.1 * kick B i j F x := by
    unfold kick
    rw [Complex.real_smul]; ring
  constructor
  · unfold pairLaw
    rw [integrable_map_measure hG.aestronglyMeasurable (move_meas i j).aemeasurable,
      integrable_withDensity_iff_integrable_smul' (pace_meas hB i j).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine hk'.congr (ae_of_all _ fun x => ?_)
    have h0 : 0 ≤ pace B i j x := hB.nonneg _ _
    beta_reduce
    rw [ENNReal.toReal_ofReal h0]
    exact (e x).symm
  · rw [pair_integral hB i j hG.aestronglyMeasurable,← integral_indicator hS]
    simp_rw [e]
    refine Eq.trans ?_ (integral_prod _ hk').symm
    refine integral_congr_ae (ae_of_all _ fun V => ?_)
    change S.indicator (hit B i j F) V = ∫ σ, S.indicator (fun _ => (1:ℂ)) V * kick B i j F (V,σ) ∂sphereLaw
    rw [integral_const_mul]
    by_cases hV : V ∈ S
    · rw [indicator_of_mem hV,indicator_of_mem hV,one_mul]; rfl
    · rw [indicator_of_notMem hV,indicator_of_notMem hV,zero_mul]

theorem total_runs (hB : Mild B) : Runs (volume : Measure (State (n+2))) (jumpLaw B) (total hB) := by
  intro F S hS
  let G (z : State (n+2) × State (n+2)) : ℂ := S.indicator (fun _ => (1:ℂ)) z.1 * (F z.2 - F z.1)
  have hi (i j : Fin (n+2)) : Integrable G (if i < j then pairLaw B i j else 0) := by
    split_ifs with h
    · exact (pair_runs hB h.ne F hS).1
    · exact integrable_zero_measure
  have h₁ : (∫ z, G z ∂jumpLaw B) = ((front n : ℝ) : ℂ) * ∑ i, ∑ j, ∫ z, G z ∂(if i < j then pairLaw B i j else 0) := by
    unfold jumpLaw
    have : (front n • ∑ i, ∑ j, if i < j then pairLaw B i j else 0 : Measure (State (n+2) × State (n+2))) =
        (front n : ℝ≥0∞) • ∑ i, ∑ j, if i < j then pairLaw B i j else 0 := rfl
    rw [this,integral_smul_measure,integral_finsetSum_measure fun i _ => integrable_finsetSum_measure.mpr fun j _ => hi i j,ENNReal.coe_toReal,Complex.real_smul]
    congr 1
    exact Finset.sum_congr rfl fun i _ => integral_finsetSum_measure fun j _ => hi i j
  change massOn S hS (total hB F) = ∫ z, G z ∂jumpLaw B
  rw [h₁,total_apply,map_smul,map_sum,smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i < j
  · rw [dif_pos h,if_pos h,massOn_apply,← (pair_runs hB h.ne F hS).2]
    exact integral_congr_ae (ae_restrict_of_ae (hitOp_coe hB h.ne F))
  · rw [dif_neg h,if_neg h,integral_zero_measure]
    exact map_zero (massOn S hS)

theorem exp_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] (J : E →L[ℂ] ℂ) {Q : E →L[ℂ] E} (h : ∀ u, J (Q u) = 0) (t : ℝ) (u : E) :
    J (NormedSpace.exp (t • Q) u) = J u := by
  have := exp_link J (P := t • Q) (Q := 0) (fun u => by
    have e : (t • Q) u = (t:ℂ) • Q u := (Complex.coe_smul t (Q u)).symm
    rw [e,map_smul,h,smul_zero]; rfl) u
  rw [this,NormedSpace.exp_zero]; rfl

theorem total_mass (hB : Mild B) (F : Space n) : massOn univ .univ (total hB F) = 0 := by
  obtain ⟨Λ,hΛ⟩ := jump_swap (n := n) hB
  rw [massOn_apply,total_runs hB F univ .univ]
  simp only [indicator_univ,one_mul]
  have h := hΛ
  have hF : MemLp F 1 (volume : Measure (State (n+2))) := Lp.memLp F
  have a : Integrable (fun z : State (n+2) × State (n+2) => F z.2) (jumpLaw B) := memLp_one_iff_integrable.mp (pull_mem measurable_snd h.snd hF)
  have b : Integrable (fun z : State (n+2) × State (n+2) => F z.1) (jumpLaw B) := memLp_one_iff_integrable.mp (pull_mem measurable_fst h.fst hF)
  rw [integral_sub a b,sub_eq_zero]
  exact (swap_integral h a.aestronglyMeasurable).symm

/-- A function with the norm of its integral is not negative. -/
theorem sign_of_mass {F : Space n} (h1 : ‖F‖ ≤ 1) (h2 : massOn univ .univ F = 1) : ∀ᵐ V, F V = (‖F V‖ : ℂ) := by
  have hF := L1.integrable_coeFn F
  rw [L1.norm_eq_integral_norm] at h1
  rw [massOn_apply,setIntegral_univ] at h2
  have hr : (∫ V, (F V).re) = 1 := by
    have := integral_re (𝕜 := ℂ) hF
    change (∫ V, (F V).re) = (∫ V, F V).re at this
    rw [this,h2]; rfl
  have h0 : (∫ V, (‖F V‖ - (F V).re)) = 0 := by
    have a : 0 ≤ ∫ V, (‖F V‖ - (F V).re) := integral_nonneg fun V => sub_nonneg.mpr (Complex.re_le_norm _)
    have hre : Integrable (fun V => (F V).re) := hF.re
    rw [integral_sub hF.norm hre] at a ⊢
    linarith
  have hz := (integral_eq_zero_iff_of_nonneg (fun V => sub_nonneg.mpr (Complex.re_le_norm (F V))) (hF.norm.sub hF.re)).mp h0
  filter_upwards [hz] with V hV
  have h₁ : (F V).re = ‖F V‖ := by simp only [Pi.zero_apply] at hV; linarith
  have h₂ : 0 ≤ F V := Complex.re_eq_norm.mp h₁
  exact (Complex.eq_coe_norm_of_nonneg h₂)

/-! ### The names of the particles -/

theorem jump_perm' (π : Equiv.Perm (Fin (n+2))) (i j : Fin (n+2)) (V : State (n+2)) (σ : Direction) :
    jumpState (π i) (π j) V σ ∘ π = jumpState i j (V ∘ π) σ := by
  funext l
  unfold jumpState
  simp only [Function.comp_apply]
  by_cases h1 : l = j
  · subst h1
    rw [Function.update_self,Function.update_self]
  · by_cases h0 : l = i
    · subst h0
      rw [Function.update_of_ne (fun h => h1 (π.injective h)),Function.update_self,Function.update_of_ne h1,Function.update_self]
    · rw [Function.update_of_ne (fun h => h1 (π.injective h)),Function.update_of_ne (fun h => h0 (π.injective h)),
        Function.update_of_ne h1,Function.update_of_ne h0]
      rfl

def away (σ : Direction) : Direction := dirMap (LinearIsometryEquiv.neg ℝ) σ

/-- The rate does not change if the two particles exchange their names. -/
def Fair (B : Kernel) : Prop := ∀ k σ, B (-k) (away σ) = B k σ

theorem jump_names {i j : Fin (n+2)} (h : i ≠ j) (V : State (n+2)) (σ : Direction) : jumpState j i V (away σ) = jumpState i j V σ := by
  have hv : (away σ).val = -σ.val := rfl
  funext l
  unfold jumpState
  rw [hv,norm_sub_rev (V j) (V i),add_comm (V j) (V i)]
  by_cases h1 : l = j
  · subst h1
    rw [Function.update_of_ne h.symm,Function.update_self,Function.update_self]
    module
  · by_cases h0 : l = i
    · subst h0
      rw [Function.update_self,Function.update_of_ne h,Function.update_self]
      module
    · rw [Function.update_of_ne h0,Function.update_of_ne h1,Function.update_of_ne h1,Function.update_of_ne h0]

theorem hit_names (hf : Fair B) {i j : Fin (n+2)} (h : i ≠ j) (F : State (n+2) → ℂ) (V : State (n+2)) : hit B j i F V = hit B i j F V := by
  have hp : MeasurePreserving away sphereLaw sphereLaw := direction_preserving _
  have hinv (σ : Direction) : away (away σ) = σ := Subtype.ext (neg_neg σ.val)
  let e : Direction ≃ᵐ Direction := ⟨⟨away,away,hinv,hinv⟩,hp.measurable,hp.measurable⟩
  have hp' : MeasurePreserving e sphereLaw sphereLaw := hp
  unfold hit
  rw [← hp'.integral_comp' (g := fun σ => (pace B j i (V,σ) : ℂ) * (F (hop j i (V,σ)) - F V))]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  change ((B (V j - V i) (away σ) : ℝ) : ℂ) * (F (jumpState j i V (away σ)) - F V) = ((B (V i - V j) σ : ℝ) : ℂ) * (F (jumpState i j V σ) - F V)
  rw [jump_names h,← neg_sub (V i) (V j),hf]

theorem hit_perm (π : Equiv.Perm (Fin (n+2))) (i j : Fin (n+2)) (F : State (n+2) → ℂ) (V : State (n+2)) :
    hit B i j F (V ∘ π) = hit B (π i) (π j) (fun W => F (W ∘ π)) V := by
  unfold hit
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  change ((B (V (π i) - V (π j)) σ : ℝ) : ℂ) * (F (jumpState i j (V ∘ π) σ) - F (V ∘ π)) =
    ((B (V (π i) - V (π j)) σ : ℝ) : ℂ) * (F (jumpState (π i) (π j) V σ ∘ π) - F (V ∘ π))
  rw [jump_perm']

theorem pair_sum {N : ℕ} {h : Fin N → Fin N → ℂ} (hs : ∀ i j, i ≠ j → h j i = h i j) :
    (∑ i, ∑ j, if i < j then h i j else 0) = (1/2) * ∑ i, ∑ j, if i ≠ j then h i j else 0 := by
  have h₁ : (∑ i, ∑ j, if i < j then h i j else 0) = ∑ i, ∑ j, if j < i then h i j else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs with a
    · exact hs _ _ a.ne'
    · rfl
  have h₂ : (∑ i, ∑ j, if i ≠ j then h i j else 0) = (∑ i, ∑ j, if i < j then h i j else 0) + ∑ i, ∑ j, if j < i then h i j else 0 := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with a | a | a
    · simp [a,a.ne,a.le.not_gt]
    · simp [a]
    · simp [a,a.ne',a.le.not_gt]
  rw [h₂,← h₁]; ring

theorem sweep_perm (hf : Fair B) (π : Equiv.Perm (Fin (n+2))) (F : State (n+2) → ℂ) (V : State (n+2)) :
    sweep B F (V ∘ π) = sweep B (fun W => F (W ∘ π)) V := by
  unfold sweep
  congr 1
  simp_rw [hit_perm]
  rw [pair_sum fun i j h => hit_names hf (fun e => h (π.injective e)) _ V,pair_sum fun i j h => hit_names hf h _ V]
  congr 1
  rw [← Equiv.sum_comp π fun i => ∑ j, if i ≠ j then hit B i j (fun W => F (W ∘ π)) V else 0]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp π fun j => if π i ≠ j then hit B (π i) j (fun W => F (W ∘ π)) V else 0]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [ne_eq,π.injective.eq_iff]

/-- Another order of the particles. -/
def rename (π : Equiv.Perm (Fin (n+2))) : Space n →L[ℂ] Space n :=
  (Lp.compMeasurePreservingₗᵢ ℂ (fun V : State (n+2) => V ∘ π) (perm_preserving π)).toContinuousLinearMap

theorem rename_coe (π : Equiv.Perm (Fin (n+2))) (F : Space n) : rename π F =ᵐ[volume] fun V => F (V ∘ π) :=
  Lp.coeFn_compMeasurePreserving F (perm_preserving π)

theorem rename_total (hB : Mild B) (hf : Fair B) (π : Equiv.Perm (Fin (n+2))) (F : Space n) : rename π (total hB F) = total hB (rename π F) := by
  ext1
  filter_upwards [rename_coe π (total hB F),total_coe hB (rename π F),(perm_preserving π).quasiMeasurePreserving.ae_eq_comp (total_coe hB F),
    sweep_congr (B := B) (rename_coe π F)] with V a b c d
  simp only [Function.comp_apply] at c
  rw [a,b,c,d,sweep_perm hf]

theorem rename_exp (hB : Mild B) (hf : Fair B) (π : Equiv.Perm (Fin (n+2))) (t : ℝ) (F : Space n) :
    rename π (NormedSpace.exp (t • total hB) F) = NormedSpace.exp (t • total hB) (rename π F) := by
  refine exp_link (rename π) (fun u => ?_) F
  have e (v : Space n) : (t • total hB) v = (t:ℂ) • total hB v := (Complex.coe_smul t (total hB v)).symm
  rw [e,e,map_smul,rename_total hB hf]

/-! ### Probability densities -/

/-- The densities of symmetric probability laws in the complex space. -/
structure Good (F : Space n) : Prop where
  norm : ‖F‖ ≤ 1
  mass : massOn univ .univ F = 1
  sym : ∀ π, rename π F = F

theorem Good.exp {F : Space n} (h : Good F) (hB : Mild B) (hf : Fair B) {t : ℝ} (ht : 0 ≤ t) : Good (NormedSpace.exp (t • total hB) F) := by
  refine ⟨((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (total_contract hB ht))).trans h.norm,?_,fun π => ?_⟩
  · exact (exp_const _ (total_mass hB) t F).trans h.mass
  · rw [rename_exp hB hf,h.sym]

theorem Good.limit {ι : Type*} {l : Filter ι} [l.NeBot] {F : ι → Space n} {F₀ : Space n} (h : ∀ i, Good (F i)) (hl : Tendsto F l (𝓝 F₀)) : Good F₀ := by
  refine ⟨le_of_tendsto hl.norm (Eventually.of_forall fun i => (h i).norm),?_,fun π => ?_⟩
  · exact tendsto_nhds_unique (((massOn univ .univ).continuous.tendsto F₀).comp hl) (tendsto_const_nhds.congr fun i => (h i).mass.symm)
  · exact tendsto_nhds_unique (((rename π).continuous.tendsto F₀).comp hl) (hl.congr fun i => ((h i).sym π).symm)

/-- The density itself. -/
def dens (F : Space n) : Law (n+2) := fun V => ‖F V‖

theorem Good.coe {F : Space n} (h : Good F) : ∀ᵐ V, F V = (dens F V : ℂ) := sign_of_mass h.norm h.mass

theorem Good.prob {F : Space n} (h : Good F) : SymmetricProb (dens F) := by
  have hi := L1.integrable_coeFn F
  refine ⟨(Lp.stronglyMeasurable F).measurable.norm,fun V => norm_nonneg _,hi.norm,?_,fun π => ?_⟩
  · have h₁ := h.mass
    rw [massOn_apply,setIntegral_univ,integral_congr_ae h.coe] at h₁
    have h₂ : (∫ V, (dens F V : ℂ)) = ((∫ V, dens F V : ℝ) : ℂ) := integral_ofReal
    rw [h₂] at h₁
    exact_mod_cast h₁
  · have := rename_coe π F
    rw [h.sym π] at this
    filter_upwards [this] with V hV
    change ‖F (V ∘ π)‖ = ‖F V‖
    rw [hV]

/-- The element of `L¹` of a density. -/
def atom (P : Law (n+2)) (hi : Integrable P) : Space n := hi.ofReal.toL1 fun V => (P V : ℂ)

theorem atom_coe (P : Law (n+2)) (hi : Integrable P) : atom P hi =ᵐ[volume] fun V => (P V : ℂ) := Integrable.coeFn_toL1 _

theorem good_atom {P : Law (n+2)} (h : SymmetricProb P) : Good (atom P h.2.2.1) := by
  obtain ⟨hm,h0,hi,h1,hs⟩ := h
  refine ⟨?_,?_,fun π => ?_⟩
  · rw [L1.norm_eq_integral_norm,integral_congr_ae ((atom_coe P hi).mono fun V hV => congrArg norm hV),← h1]
    refine le_of_eq (integral_congr_ae (ae_of_all _ fun V => ?_))
    beta_reduce
    rw [Complex.norm_real,Real.norm_of_nonneg (h0 V)]
  · rw [massOn_apply,setIntegral_univ,integral_congr_ae (atom_coe P hi)]
    refine (integral_ofReal (𝕜 := ℂ)).trans ?_
    rw [h1]; rfl
  · ext1
    filter_upwards [rename_coe π (atom P hi),atom_coe P hi,(perm_preserving π).quasiMeasurePreserving.ae_eq_comp (atom_coe P hi),hs π] with V a b c d
    simp only [Function.comp_apply] at c
    rw [a,b,c,d]

end Kinetic.Kac.Fixed
end
