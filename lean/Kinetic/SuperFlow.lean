module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.SuperFlowBound
public import Kinetic.SuperFlowStream

@[expose] public section
noncomputable section
open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal Topology NNReal
namespace Kinetic.Super.Flow

/-- Bounded uniformly continuous functions are Lipschitz continuous up to a small error. -/
theorem coarse {P : Type*} [PseudoMetricSpace P] {k : ℕ} {g : Fin k → P → ℝ}
    (hg : ∀ j, UniformContinuous (g j) ∧ ∃ C, ∀ z, |g j z| ≤ C) {η : ℝ} (hη : 0 < η) :
    ∃ L D : ℝ, 0 ≤ L ∧ 0 ≤ D ∧ ∀ j, (∀ z, |g j z| ≤ D) ∧ ∀ a b, |g j a - g j b| ≤ η + L * dist a b := by
  have h₁ (j) : ∃ L D : ℝ, 0 ≤ L ∧ 0 ≤ D ∧ (∀ z, |g j z| ≤ D) ∧ ∀ a b, |g j a - g j b| ≤ η + L * dist a b := by
    obtain ⟨hu,C,hC⟩ := hg j
    obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuous_iff.mp hu η hη
    have hC' (z) : |g j z| ≤ |C| := (hC z).trans (le_abs_self C)
    refine ⟨2*|C|/δ,|C|,by positivity,abs_nonneg _,hC',fun a b => ?_⟩
    rcases lt_or_ge (dist a b) δ with hc | hc
    · have := (h hc).le
      rw [Real.dist_eq] at this
      have : 0 ≤ 2*|C|/δ * dist a b := by positivity
      linarith
    · have e₁ : 2*|C| ≤ 2*|C|/δ * dist a b := by
        rw [div_mul_eq_mul_div,le_div_iff₀ hδ]
        exact mul_le_mul_of_nonneg_left hc (by positivity)
      have := abs_sub (g j a) (g j b)
      linarith [hC' a,hC' b]
  choose L D hL hD hb hl using h₁
  refine ⟨∑ j, L j,∑ j, D j,Finset.sum_nonneg fun j _ => hL j,Finset.sum_nonneg fun j _ => hD j,fun j => ⟨fun z => ?_,fun a b => ?_⟩⟩
  · exact (hb j z).trans (Finset.single_le_sum (fun i _ => hD i) (Finset.mem_univ j))
  · have := mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun i _ => hL i) (Finset.mem_univ j)) (dist_nonneg (x := a) (y := b))
    linarith [hl j a b]

theorem cut (f : ℝ → ℝ≥0∞) (a s t b : ℝ) :
    (∫⁻ σ in Ioc a b, f σ) ≤ (∫⁻ σ in Ioc a s, f σ) + (∫⁻ σ in Ioc s t, f σ) + ∫⁻ σ in Ioc t b, f σ := by
  have h : Ioc a b ⊆ (Ioc a s ∪ Ioc s t) ∪ Ioc t b := by
    intro x hx
    rcases le_or_gt x s with h₁ | h₁
    · exact Or.inl (Or.inl ⟨hx.1,h₁⟩)
    rcases le_or_gt x t with h₂ | h₂
    · exact Or.inl (Or.inr ⟨h₁,h₂⟩)
    · exact Or.inr ⟨h₂,hx.2⟩
  exact (lintegral_mono_set h).trans ((lintegral_union_le _ _ _).trans (add_le_add (lintegral_union_le _ _ _) le_rfl))

/-- The numbers of the construction. -/
structure Numbers (T η L D A W₀ δ Δ₀ ε η₁ E₀ : ℝ) (K N : ℕ) (Δ : ℝ) : Prop where
  step : 0 < Δ
  many : 0 < K
  some : 0 < N
  total : (N:ℝ)*Δ = T
  short : K*Δ ≤ δ/2
  one : K*Δ ≤ 1
  fine : Δ ≤ K*Δ
  rest : Δ ≤ Δ₀
  loss : 2*A/K*W₀ ≤ E₀/2
  small : K*Δ*(D + 2*(T+1)*L + L*W₀) ≤ η/4

theorem numbers_exist {T η L D A W₀ δ Δ₀ ε η₁ E₀ : ℝ} (hT : 0 < T) (hη : 0 < η) (hL : 0 ≤ L) (hD : 0 ≤ D) (hW : 0 ≤ W₀)
    (hδ : 0 < δ) (hΔ₀ : 0 < Δ₀) (hE : 0 < E₀) : ∃ (K N : ℕ) (Δ : ℝ), Numbers T η L D A W₀ δ Δ₀ ε η₁ E₀ K N Δ := by
  let c := D + 2*(T+1)*L + L*W₀
  have hc : 0 ≤ c := by positivity
  let h := min (min 1 (δ/2)) (η/(4*(c+1)))
  have hh : 0 < h := by positivity
  obtain ⟨q,hq⟩ := exists_nat_gt (T/h)
  have hq0 : (0:ℝ) < q := (by positivity : 0 < T/h).trans hq
  have hTq : T/q ≤ h := by rw [div_le_iff₀ hq0]; rw [div_lt_iff₀ hh] at hq; linarith
  obtain ⟨K,hK⟩ := exists_nat_gt (max (T/(q*Δ₀)) (4*A*W₀/E₀))
  have hK1 := (le_max_left _ _).trans_lt hK
  have hK2 := (le_max_right _ _).trans_lt hK
  have hK0 : (0:ℝ) < K := (by positivity : 0 < T/(q*Δ₀)).trans hK1
  have hK' : 0 < K := by exact_mod_cast hK0
  have hq' : 0 < q := by exact_mod_cast hq0
  have e : (K:ℝ)*(T/(q*K)) = T/q := by field_simp
  refine ⟨K,q*K,T/(q*K),by positivity,hK',Nat.mul_pos hq' hK',by push_cast; field_simp,?_,?_,?_,?_,?_,?_⟩
  · rw [e]; exact hTq.trans ((min_le_left _ _).trans (min_le_right _ _))
  · rw [e]; exact hTq.trans ((min_le_left _ _).trans (min_le_left _ _))
  · exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast hK')
  · rw [div_le_iff₀ (by positivity)]; rw [div_lt_iff₀ (by positivity)] at hK1; nlinarith
  · rw [div_lt_iff₀ hE] at hK2
    rw [div_mul_eq_mul_div,div_le_iff₀ hK0]; linarith
  · rw [e]
    calc T/q*c ≤ h*(c+1) := mul_le_mul hTq (by linarith) hc hh.le
      _ ≤ η/(4*(c+1))*(c+1) := mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = η/4 := by field_simp

end Kinetic.Super.Flow

namespace Kinetic.Super
open Flow

/-- First half of the superposition principle. -/
theorem approximable : Approximable := by
  intro T ν c S m k g hg η hη
  have F := field_of_stream S m
  have hT := S.pos
  let κ := clockKernel S
  let u := wind T c m
  let W₀ := (∫⁻ σ, rush κ u σ).toReal
  have hW₀ : (∫⁻ σ, rush κ u σ) = ENNReal.ofReal W₀ := (ENNReal.ofReal_toReal F.fin.ne).symm
  have hW0 : 0 ≤ W₀ := ENNReal.toReal_nonneg
  let η₁ := η/(8*(T+1))
  have hη₁ : 0 < η₁ := by positivity
  have eη₁ : (T+1)*η₁ = η/8 := by simp only [η₁]; field_simp
  obtain ⟨L,D,hL0,hD0,hgg⟩ := coarse hg hη₁
  let ε := min (η/8) (η/(4*((T+1)*L+1)))
  have hε : 0 < ε := by positivity
  have hε1 : ε ≤ η/8 := min_le_left _ _
  have hε2 : (T+1)*L*ε ≤ η/4 := by
    calc (T+1)*L*ε ≤ ((T+1)*L+1)*(η/(4*((T+1)*L+1))) := mul_le_mul (by linarith) (min_le_right _ _) hε.le (by positivity)
      _ = η/4 := by field_simp
  obtain ⟨A,M,G,Sh⟩ := shifts_exist m hε
  have hA := Sh.a0
  let E₀ := η/(8*(T*D+1))
  have hE₀ : 0 < E₀ := by positivity
  have hE1 : E₀ ≤ η/8 := by
    simp only [E₀]; exact div_le_div_of_nonneg_left hη.le (by norm_num) (by nlinarith [mul_nonneg hT.le hD0])
  have hE2 : T*D*E₀ ≤ η/8 := by
    calc T*D*E₀ ≤ (T*D+1)*E₀ := mul_le_mul_of_nonneg_right (by linarith) hE₀.le
      _ = η/8 := by simp only [E₀]; field_simp
  let W := η/(4*(1+A))
  have hW : 0 < W := by positivity
  have eW : (1+A)*W = η/4 := by simp only [W]; field_simp
  have hW4 : W ≤ η/4 := by rw [← eW]; exact le_mul_of_one_le_left hW.le (by linarith)
  obtain ⟨δ,hδ,hshort⟩ := short_small F.fin hW
  change ∀ s t, t - s ≤ δ → (∫⁻ σ in Ioc s t, rush κ u σ) ≤ ENNReal.ofReal W at hshort
  obtain ⟨Δ₀,hΔ₀,hrest⟩ := rest_small F hA Sh.m0 (show 0 < E₀/2 by positivity)
  obtain ⟨K,N,Δ,Nu⟩ := numbers_exist (ε := ε) (η₁ := η₁) (A := A) hT hη hL0 hD0 hW0 hδ hΔ₀ hE₀
  have hΔ := Nu.step
  have hK := Nu.many
  have hNΔ := Nu.total
  have hh : 0 < (K:ℝ)*Δ := mul_pos (by exact_mod_cast hK) hΔ
  have hKΔ := hh.le
  have : ∀ i : ℕ, IsProbabilityMeasure (lot κ (first m) u G (K*Δ) (i*Δ)) := fun i => lot_prob F Sh hh
  obtain ⟨Ω,mΩ,ρ,Y,v,B,C⟩ := chain_exists (fun i : ℕ => lot κ (first m) u G (K*Δ) (i*Δ)) Δ
    (fun i => toll κ u A M Δ (K*Δ) (i*Δ)) (fun i Z hZ => by
      have := drift (a := (i:ℝ)*Δ) F Sh hh hΔ (by positivity) hZ
      rwa [show (i:ℝ)*Δ+Δ = ((i+1 : ℕ):ℝ)*Δ by push_cast; ring] at this) N
  have hlost (l : ℕ) (hl : l ≤ N) : ρ (B l)ᶜ ≤ ENNReal.ofReal E₀ := by
    refine (C.loss l hl).trans ((Finset.sum_le_sum_of_subset (Finset.range_mono hl)).trans ((toll_sum hA hΔ hK N).trans ?_))
    rw [hW₀,← ENNReal.ofReal_mul (by positivity)]
    calc _ ≤ ENNReal.ofReal (E₀/2) + ENNReal.ofReal (E₀/2) := add_le_add (hrest Δ hΔ Nu.rest) (ENNReal.ofReal_le_ofReal Nu.loss)
      _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  have hvin {σ : ℝ} (hσ : σ ∈ Ioc 0 T) (x : ℕ → ℝ) (i : Fin m) : u (σ,x) i = c σ x i := by simp only [u]; rw [wind_in hσ]
  have hκ {σ : ℝ} (hσ : σ ∈ Icc 0 T) : κ σ = (ν σ : Measure (ℕ → ℝ)) := clockKernel_eq S hσ
  refine ⟨Ω,mΩ,ρ,curve Δ N Y v,velo Δ N v,C.prob,curve_meas C.ymeas C.vmeas,velo_meas C.vmeas,fun ω i =>
    ⟨(velo_integral (Y := Y) hΔ ω i hT.le).1,fun s t _ hst _ => (velo_integral hΔ ω i hst).2⟩,fun t ht φ hb hφ => ?_,
    fun i s t hs hst ht => ?_,fun i j => ?_⟩
  · obtain ⟨l,hl,h₁,h₂⟩ : ∃ l < N, (l:ℝ)*Δ ≤ t ∧ t ≤ ((l+1 : ℕ):ℝ)*Δ := by
      rcases lt_or_eq_of_le ht.2 with h | h
      · refine ⟨⌊t/Δ⌋₊,?_,?_,?_⟩
        · rw [Nat.floor_lt (div_nonneg ht.1 hΔ.le),div_lt_iff₀ hΔ,hNΔ]; exact h
        · have := Nat.floor_le (div_nonneg ht.1 hΔ.le)
          rwa [le_div_iff₀ hΔ] at this
        · have := (Nat.lt_floor_add_one (t/Δ)).le
          rw [div_le_iff₀ hΔ] at this
          push_cast; exact this
      · obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero Nu.some.ne'
        refine ⟨n,by omega,?_,?_⟩
        · rw [h,← hNΔ,hn]; push_cast; linarith
        · rw [h,← hNΔ,hn]
    have h₃ := law_final F Sh hΔ hK C hl h₁ h₂ hb hφ hW.le (hshort _ _ ?_)
      (ENNReal.toReal_le_of_le_ofReal hE₀.le (hlost l hl.le))
    · rw [show clockKernel S t = (ν t : Measure (ℕ → ℝ)) from clockKernel_eq S ht] at h₃
      refine h₃.trans ?_
      linarith
    · have : ((l+1+K : ℕ):ℝ)*Δ - (l:ℝ)*Δ = Δ + K*Δ := by push_cast; ring
      rw [this]; linarith [Nu.fine,Nu.short]
  · have ht0 := hs.trans hst
    let p := ⌊s/Δ⌋₊
    let q := ⌈t/Δ⌉₊
    have hp1 : (p:ℝ)*Δ ≤ s := by
      have := Nat.floor_le (div_nonneg hs hΔ.le)
      rwa [le_div_iff₀ hΔ] at this
    have hp2 : s ≤ (p:ℝ)*Δ + Δ := by
      have := (Nat.lt_floor_add_one (s/Δ)).le
      rw [div_le_iff₀ hΔ] at this
      linarith
    have hq1 : t ≤ (q:ℝ)*Δ := by
      have := Nat.le_ceil (t/Δ)
      rwa [div_le_iff₀ hΔ] at this
    have hq2 : (q:ℝ)*Δ ≤ t + Δ := by
      have := (Nat.ceil_lt_add_one (div_nonneg ht0 hΔ.le)).le
      have h₁ := mul_le_mul_of_nonneg_right this hΔ.le
      rw [add_mul,one_mul,div_mul_cancel₀ _ hΔ.ne'] at h₁
      exact h₁
    have hqN : q ≤ N := by
      refine Nat.ceil_le.mpr ?_
      rw [div_le_iff₀ hΔ,hNΔ]; exact ht
    have hpq : p ≤ q := by
      have h₁ : (p:ℝ)*Δ ≤ (q:ℝ)*Δ := hp1.trans (hst.trans hq1)
      exact_mod_cast le_of_mul_le_mul_right h₁ hΔ
    refine (speed_final F Sh hΔ hK C hpq hqN hp1 hq1 i).trans ((cut _ _ s t _).trans ?_)
    have hle (a b : ℝ) (hab : b - a ≤ δ) : (∫⁻ σ in Ioc a b, ∫⁻ x, ENNReal.ofReal |u (σ,x) i| ∂κ σ) ≤ ENNReal.ofReal W :=
      (lintegral_mono fun σ => lintegral_mono fun x => ENNReal.ofReal_le_ofReal (norm_le_pi_norm (u (σ,x)) i)).trans (hshort a b hab)
    have h₁ := hle ((p:ℝ)*Δ) s (by linarith [Nu.fine,Nu.short])
    have h₂ := hle t (((q+K : ℕ):ℝ)*Δ) (by push_cast; linarith [Nu.fine,Nu.short])
    have h₃ : (∫⁻ σ in Ioc s t, ∫⁻ x, ENNReal.ofReal |u (σ,x) i| ∂κ σ) =
        ∫⁻ τ in Ioc s t, ∫⁻ x, ENNReal.ofReal |c τ x i| ∂(ν τ : Measure (ℕ → ℝ)) := by
      refine setLIntegral_congr_fun measurableSet_Ioc fun σ hσ => ?_
      have hσ' : σ ∈ Ioc 0 T := ⟨hs.trans_lt hσ.1,hσ.2.trans ht⟩
      simp only [hvin hσ',hκ ⟨hσ'.1.le,hσ'.2⟩]
    calc _ ≤ ENNReal.ofReal W + (∫⁻ τ in Ioc s t, ∫⁻ x, ENNReal.ofReal |c τ x i| ∂(ν τ : Measure (ℕ → ℝ))) + ENNReal.ofReal W :=
          add_le_add (add_le_add h₁ h₃.le) h₂
      _ = (∫⁻ τ in Ioc s t, ∫⁻ x, ENNReal.ofReal |c τ x i| ∂(ν τ : Measure (ℕ → ℝ))) + (ENNReal.ofReal W + ENNReal.ofReal W) := by ring
      _ ≤ _ := by
          refine add_le_add le_rfl ?_
          rw [← ENNReal.ofReal_add hW.le hW.le]
          exact ENNReal.ofReal_le_ofReal (by linarith)
  · have hgm : Measurable (g j) := (hg j).1.continuous.measurable
    have h₁ := near_final F Sh hΔ hK C hgm (hgg j).1 hL0 hη₁.le (hgg j).2 (fun l hl => hlost l hl.le) i hε.le
    rw [hNΔ] at h₁
    refine h₁.trans ?_
    let b := ((N+K : ℕ):ℝ)*Δ
    have hb : b = T + K*Δ := by simp only [b]; push_cast; rw [add_mul,hNΔ]
    let f (σ : ℝ) : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal |u (σ,x) i - g j (σ,first m x)| ∂κ σ
    let r := η₁ + L*(K*Δ+ε)
    have hr : 0 ≤ r := by positivity
    have hNof (y : ℝ) (hy : 0 ≤ y) : (N:ℝ≥0∞) * (ENNReal.ofReal Δ * ENNReal.ofReal y) = ENNReal.ofReal (T*y) := by
      rw [← ENNReal.ofReal_natCast N,← ENNReal.ofReal_mul hΔ.le,← ENNReal.ofReal_mul (by positivity),← mul_assoc,hNΔ]
    have g₁ : (∫⁻ σ in Ioc 0 b, (f σ + ENNReal.ofReal r)) ≤
        (∫⁻ τ in Ioc 0 T, ∫⁻ x, ENNReal.ofReal |c τ x i - g j (τ,first m x)| ∂(ν τ : Measure (ℕ → ℝ))) +
          ENNReal.ofReal (D*(K*Δ) + r*(T+K*Δ)) := by
      rw [lintegral_add_right _ measurable_const,setLIntegral_const,Real.volume_Ioc,sub_zero]
      have k₁ := cut f 0 T T b
      rw [Ioc_self,Measure.restrict_empty,lintegral_zero_measure,add_zero] at k₁
      have k₂ : (∫⁻ σ in Ioc 0 T, f σ) = ∫⁻ τ in Ioc 0 T, ∫⁻ x, ENNReal.ofReal |c τ x i - g j (τ,first m x)| ∂(ν τ : Measure (ℕ → ℝ)) := by
        refine setLIntegral_congr_fun measurableSet_Ioc fun σ hσ => ?_
        simp only [f,hvin hσ,hκ ⟨hσ.1.le,hσ.2⟩]
      have k₃ : (∫⁻ σ in Ioc T b, f σ) ≤ ENNReal.ofReal (D*(K*Δ)) := by
        have := F.markov
        calc _ ≤ ∫⁻ _ in Ioc T b, ENNReal.ofReal D := by
              refine setLIntegral_mono' measurableSet_Ioc fun σ hσ => ?_
              have hz (x) : u (σ,x) i = 0 := by simp only [u]; rw [wind_out (fun h => absurd h.2 (not_le.mpr hσ.1))]; rfl
              simp only [f,hz,zero_sub,abs_neg]
              calc _ ≤ ∫⁻ _, ENNReal.ofReal D ∂κ σ := lintegral_mono fun x => ENNReal.ofReal_le_ofReal ((hgg j).1 _)
                _ = ENNReal.ofReal D := by
                    have : IsProbabilityMeasure (κ σ) := F.markov.isProbabilityMeasure σ
                    rw [lintegral_const,measure_univ,mul_one]
          _ = _ := by rw [setLIntegral_const,Real.volume_Ioc,hb,add_sub_cancel_left,← ENNReal.ofReal_mul hD0]
      rw [hb,← ENNReal.ofReal_mul hr,ENNReal.ofReal_add (by positivity) (by positivity),← add_assoc]
      refine add_le_add ?_ le_rfl
      rw [← k₂,← hb]
      exact k₁.trans (add_le_add le_rfl k₃)
    refine (add_le_add g₁ le_rfl).trans ?_
    rw [hNof _ (by positivity),hW₀,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul hD0,hNof _ (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity),add_assoc,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_)
    have hone := Nu.one
    have hfine := Nu.fine
    have hsm := Nu.small
    have a₁ : r*(T+K*Δ) ≤ (T+1)*η₁ + (T+1)*L*(K*Δ) + (T+1)*L*ε := by
      have : r*(T+K*Δ) ≤ r*(T+1) := mul_le_mul_of_nonneg_left (by linarith) hr
      refine this.trans (le_of_eq ?_)
      simp only [r]; ring
    have a₂ : T*(η₁+L*Δ) ≤ (T+1)*η₁ + (T+1)*L*(K*Δ) := by
      have b₁ : L*Δ ≤ L*(K*Δ) := mul_le_mul_of_nonneg_left hfine hL0
      have b₂ : T*(η₁+L*Δ) ≤ (T+1)*(η₁+L*(K*Δ)) := mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      refine b₂.trans (le_of_eq ?_); ring
    have a₃ : L*Δ*W₀ ≤ L*W₀*(K*Δ) := by
      have := mul_le_mul_of_nonneg_left hfine (mul_nonneg hL0 hW0)
      linarith
    have a₄ : T*(D*E₀) ≤ η/8 := by rw [← mul_assoc]; exact hE2
    rw [eη₁] at a₁ a₂
    have a₅ : K*Δ*(D + 2*(T+1)*L + L*W₀) = D*(K*Δ) + (T+1)*L*(K*Δ) + (T+1)*L*(K*Δ) + L*W₀*(K*Δ) := by ring
    rw [a₅] at hsm
    linarith

end Kinetic.Super
end
