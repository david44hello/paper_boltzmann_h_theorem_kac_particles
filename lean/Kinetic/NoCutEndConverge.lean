module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.NoCutCore
public import Kinetic.KacTheorems

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Kinetic.Kac
open scoped ENNReal Topology NNReal
namespace Kinetic.NoCut

/-- The means of the smooth functions change little in short times, uniformly for late systems. -/
def Sways {n : ℕ → ℕ} (P : ∀ k, ℝ → Law (n k + 2)) : Prop :=
  ∀ (m : ℕ) (ψ : (Fin m → ℝ) → ℝ) (φ : Fin m → Density), ContDiff ℝ 1 ψ → (∀ i, IsTest (φ i)) →
    ∀ ε > 0, ∃ δ > 0, ∀ᶠ k in atTop, ∀ s t, 0 ≤ s → s ≤ t → t ≤ s + δ →
      |(∫ V, P k t V * cyl ψ φ (cloud V)) - ∫ V, P k s V * cyl ψ φ (cloud V)| ≤ ε

theorem Sways.near {n : ℕ → ℕ} {P : ∀ k, ℝ → Law (n k + 2)} (h : Sways P) {m : ℕ} {ψ : (Fin m → ℝ) → ℝ} {φ : Fin m → Density}
    (hψ : ContDiff ℝ 1 ψ) (hφ : ∀ i, IsTest (φ i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ k in atTop, ∀ s t, 0 ≤ s → 0 ≤ t → |s-t| ≤ δ →
      |(∫ V, P k s V * cyl ψ φ (cloud V)) - ∫ V, P k t V * cyl ψ φ (cloud V)| ≤ ε := by
  obtain ⟨δ,hδ,h₁⟩ := h m ψ φ hψ hφ ε hε
  refine ⟨δ,hδ,h₁.mono fun k hk s t hs ht hst => ?_⟩
  have h₂ := abs_le.mp hst
  rcases le_total t s with h | h
  · exact hk t s ht h (by linarith)
  · rw [abs_sub_comm]; exact hk s t hs h (by linarith)

section
variable {g : Density} {n : ℕ → ℕ} {B : ℕ → Kernel} {P : ∀ k, ℝ → Law (n k + 2)}

/-- One subsequence along which the laws of the clouds converge at all times. -/
theorem converge_sway (hH : ∀ k, Herd (B k) g (P k)) (hs : Sways P) {C : ℝ} (hC : 0 ≤ C) (hL : ∀ k, Level g C (P k 0)) :
    ∃ p : ℕ → ℕ, StrictMono p ∧ ∃ Q : ℝ → ProbabilityMeasure Cloud, ContinuousOn Q (Ici 0) ∧
      (∀ t ≥ 0, (∫⁻ μ, warmth μ ∂(Q t : Measure Cloud)) ≤ ENNReal.ofReal C) ∧
      ∀ t ≥ 0, Tendsto (fun k => cloudLaw (P (p k) t)) atTop (𝓝 (Q t)) := by
  let S := {R : ProbabilityMeasure Cloud | (∫⁻ μ, warmth μ ∂(R : Measure Cloud)) ≤ ENNReal.ofReal C}
  have hS : IsCompact S := laws_compact C
  have hin (k) {t : ℝ} (ht : 0 ≤ t) : cloudLaw (P k t) ∈ S := law_warmth (herd_sober (hH k) (hL k) ht)
  have hval (k) {t : ℝ} (ht : 0 ≤ t) (m : ℕ) {ψ : (Fin m → ℝ) → ℝ} (hψ : ContDiff ℝ 1 ψ) :
      (∫ μ, cyl ψ (firsts m) μ ∂(cloudLaw (P k t) : Measure Cloud)) = ∫ V, P k t V * cyl ψ (firsts m) (cloud V) :=
    cloudLaw_integral ((hH k).sym t ht) (cyl_cont hψ (firsts_test m)).measurable
  -- rational times
  let T := {q : ℚ // 0 ≤ q}
  have hT : IsCompact (univ.pi fun _ : T => S) := isCompact_univ_pi fun _ => hS
  obtain ⟨R,hR,p,hp,hl⟩ := hT.tendsto_subseq (x := fun k (q : T) => cloudLaw (P k ((q : ℚ) : ℝ)))
    fun k q _ => hin k (by exact_mod_cast q.2)
  have hrat (q : T) : Tendsto (fun k => cloudLaw (P (p k) ((q : ℚ) : ℝ))) atTop (𝓝 (R q)) := (tendsto_pi_nhds.mp hl) q
  -- the means converge at all times
  have hmean (t : ℝ) (ht : 0 ≤ t) (m : ℕ) (ψ : (Fin m → ℝ) → ℝ) (hψ : ContDiff ℝ 1 ψ) :
      CauchySeq fun k => ∫ V, P (p k) t V * cyl ψ (firsts m) (cloud V) := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨δ,hδ,hmod⟩ := hs.near hψ (firsts_test m) (show 0 < ε/4 by positivity)
    obtain ⟨K,hK⟩ := eventually_atTop.mp (hp.tendsto_atTop.eventually hmod)
    obtain ⟨q,hq₁,hq₂⟩ := exists_rat_btwn (show t < t+δ by linarith)
    have hq0 : (0:ℝ) ≤ q := ht.trans hq₁.le
    have hstep (k) (hk : K ≤ k) : |(∫ V, P (p k) q V * cyl ψ (firsts m) (cloud V)) - ∫ V, P (p k) t V * cyl ψ (firsts m) (cloud V)| ≤ ε/4 :=
      hK k hk q t hq0 ht (by rw [abs_of_nonneg (by linarith)]; linarith)
    have hc := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (hrat ⟨q,by exact_mod_cast hq0⟩))
    obtain ⟨c,hcb⟩ := cyl_bdd hψ (firsts_test m)
    have hc' := hc (BoundedContinuousFunction.ofNormedAddCommGroup (cyl ψ (firsts m)) (cyl_cont hψ (firsts_test m)) c hcb)
    have hc'' : CauchySeq fun k => ∫ V, P (p k) q V * cyl ψ (firsts m) (cloud V) :=
      (hc'.congr fun k => hval (p k) hq0 m hψ).cauchySeq
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hc'' (ε/4) (by positivity)
    refine ⟨max N K,fun k hk => ?_⟩
    have a₁ := hN k ((le_max_left _ _).trans hk) (max N K) (le_max_left _ _)
    rw [Real.dist_eq] at a₁ ⊢
    have a₂ := abs_le.mp (hstep k ((le_max_right _ _).trans hk))
    have a₃ := abs_le.mp (hstep (max N K) (le_max_right _ _))
    have a₄ := abs_lt.mp a₁
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  have hex (t : ℝ) (ht : 0 ≤ t) : ∃ R ∈ S, Tendsto (fun k => cloudLaw (P (p k) t)) atTop (𝓝 R) := by
    obtain ⟨R,hR,j,hj,hlj⟩ := hS.tendsto_subseq (x := fun k => cloudLaw (P (p k) t)) fun k => hin _ ht
    refine ⟨R,hR,law_tendsto hC (fun k => hin _ ht) hR fun m ψ hψ => ?_⟩
    obtain ⟨c,hcb⟩ := cyl_bdd hψ (firsts_test m)
    have h₁ := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlj
      (BoundedContinuousFunction.ofNormedAddCommGroup (cyl ψ (firsts m)) (cyl_cont hψ (firsts_test m)) c hcb)
    have h₂ : CauchySeq fun k => ∫ μ, cyl ψ (firsts m) μ ∂(cloudLaw (P (p k) t) : Measure Cloud) := by
      have := hmean t ht m ψ hψ
      simpa only [hval _ ht m hψ] using this
    exact tendsto_nhds_of_cauchySeq_of_subseq h₂ hj.tendsto_atTop h₁
  choose! Q hQ hQl using hex
  refine ⟨p,hp,Q,?_,fun t ht => hQ t ht,fun t ht => hQl t ht⟩
  -- continuity in time
  intro t ht
  refine tendsto_of_seq_tendsto fun x hx => ?_
  have hx0 : ∀ᶠ j in atTop, 0 ≤ x j := hx.eventually self_mem_nhdsWithin
  have hxt : Tendsto x atTop (𝓝 t) := hx.mono_right nhdsWithin_le_nhds
  have hfix : Tendsto (fun j => Q (max (x j) 0)) atTop (𝓝 (Q t)) := by
    refine law_tendsto hC (fun j => hQ _ (le_max_right _ _)) (hQ t ht) fun m ψ hψ => ?_
    obtain ⟨c,hcb⟩ := cyl_bdd hψ (firsts_test m)
    have hlim (s : ℝ) (hs : 0 ≤ s) : Tendsto (fun k => ∫ V, P (p k) s V * cyl ψ (firsts m) (cloud V)) atTop
        (𝓝 (∫ μ, cyl ψ (firsts m) μ ∂(Q s : Measure Cloud))) :=
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (hQl s hs)
        (BoundedContinuousFunction.ofNormedAddCommGroup (cyl ψ (firsts m)) (cyl_cont hψ (firsts_test m)) c hcb)).congr
        fun k => hval (p k) hs m hψ
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ,hδ,hmod⟩ := hs.near hψ (firsts_test m) (show 0 < ε/2 by positivity)
    have hy : Tendsto (fun j => max (x j) 0) atTop (𝓝 t) := by
      have := hxt.max (tendsto_const_nhds (x := (0:ℝ)))
      rwa [max_eq_left ht] at this
    obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hy δ hδ
    refine ⟨N,fun j hj => ?_⟩
    have h₁ := hN j hj
    rw [Real.dist_eq] at h₁ ⊢
    refine lt_of_le_of_lt (le_of_tendsto ((hlim _ (le_max_right _ _)).sub (hlim t ht)).abs ?_) (half_lt_self hε)
    exact (hp.tendsto_atTop.eventually hmod).mono fun k hk => hk _ _ (le_max_right _ _) ht h₁.le
  refine hfix.congr' ?_
  filter_upwards [hx0] with j hj
  rw [max_eq_left hj]
  rfl

end

end Kinetic.NoCut
end
