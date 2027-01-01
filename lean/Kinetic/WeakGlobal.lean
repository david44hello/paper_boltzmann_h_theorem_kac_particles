module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.WeakStability

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic

namespace Weak

variable {M H T : ℝ}

/-- A diagonal sequence for countably many properties that pass to subsequences. -/
theorem diagonal {P : ℕ → Filter ℕ → Prop} (hP : ∀ N F G, G ≤ F → P N F → P N G)
    (h : ∀ N, ∀ q : ℕ → ℕ, StrictMono q → ∃ r : ℕ → ℕ, StrictMono r ∧ P N (map (q ∘ r) atTop)) :
    ∃ p : ℕ → ℕ, StrictMono p ∧ ∀ N, P N (map p atTop) := by
  choose! r hr hPr using h
  let Q : ℕ → {q : ℕ → ℕ // StrictMono q} := fun N => Nat.rec ⟨id ∘ r 0 id,strictMono_id.comp (hr 0 id strictMono_id)⟩
    (fun N q => ⟨q.1 ∘ r (N+1) q.1,q.2.comp (hr (N+1) q.1 q.2)⟩) N
  have hQ (N) : (Q (N+1)).1 = (Q N).1 ∘ r (N+1) (Q N).1 := rfl
  have hPQ (N) : P N (map (Q N).1 atTop) := by
    cases N with
    | zero => exact hPr 0 id strictMono_id
    | succ N => exact hPr (N+1) (Q N).1 (Q N).2
  have hsub (N k : ℕ) : ∃ s : ℕ → ℕ, StrictMono s ∧ (Q (N+k)).1 = (Q N).1 ∘ s := by
    induction k with
    | zero => exact ⟨id,strictMono_id,rfl⟩
    | succ k ih =>
      obtain ⟨s,hs,he⟩ := ih
      refine ⟨s ∘ r (N+k+1) (Q (N+k)).1,hs.comp (hr _ _ (Q (N+k)).2),?_⟩
      rw [← add_assoc,hQ,he]
      rfl
  refine ⟨fun n => (Q n).1 n,strictMono_nat_of_lt_succ fun n => ?_,fun N => ?_⟩
  · rw [hQ]
    exact (Q n).2 ((Nat.lt_succ_self n).trans_le ((hr _ _ (Q n).2).id_le (n+1)))
  · refine hP N _ _ ?_ (hPQ N)
    intro A hA
    rw [mem_map,mem_atTop_sets] at hA ⊢
    obtain ⟨m,hm⟩ := hA
    refine ⟨max N m,fun n hn => ?_⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ((le_max_left N m).trans hn)
    obtain ⟨s,hs,he⟩ := hsub N k
    have h₁ := hm (s (N+k)) (((le_max_right N m).trans hn).trans (hs.id_le _))
    simp only [mem_preimage] at h₁ ⊢
    rw [he]
    exact h₁

variable {Dₙ : ℕ → Dissipation} {d : Dissipation}
    {Q : ℕ → Density → Density → ℝ} {q : Density → Density → ℝ}

/-- The weak limits at all times along one sequence are a solution, and nothing is lost. -/
theorem Passage.along (h : Passage M H Dₙ d Q q) {u : ℕ → Path} {g : Density}
    (hu : ∀ n, Run M H T (Dₙ n) (u n)) (he : ∀ n, Evolves (Q n) (u n) T)
    (hg : InitialLimit u g) {S : Path → Prop}
    (hS : ∀ f, EnergyBound f T → (∀ t ∈ Icc 0 T, Tame M (entropyLevel M H) (f t)) →
      EntropyFinite (f 0) → AEMeasurable (d ∘ f) (volume.restrict (Ioc 0 T)) →
      total (d ∘ f) 0 T < ⊤ → Evolves q f T → S f ∧ Balance f (d ∘ f) T)
    {f : Path} (hfm : Measurable (Function.uncurry f))
    (hf : ∀ t ∈ Icc 0 T, Tame M (entropyLevel M H) (f t) ∧ WeakL1 (fun n => u n t) (f t)) :
    S f ∧ fromData g f ∧ StrongLimit u f Dₙ d (Icc 0 T) false := by
  have hT : 0 < T := (hu 0).pos
  have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hT.le⟩
  have hmod := modulus_of_dominated hu he h.dom
  have hw₀ := narrow_weak (M := M) (H := H) (fun n => (hu n).tame h0) hg.1 hg.2.2.1
  have hf₀ : f 0 =ᵐ[volume] g := (hf 0 h0).2.unique hw₀ (hf 0 h0).1.adm.2.2.1 hg.1.2.2.1
  have hent : entropy (f 0) = entropy g := integral_congr_ae (hf₀.mono fun v hv => by simp only [hv])
  have hfin₀ : EntropyFinite (f 0) :=
    hg.2.1.congr (hf₀.symm.mono fun v hv => by simp only [hv])
  have hdm := h.measurable_production hT.le (fun t ht => (hf t ht).1)
    (limit_modulus hmod fun t ht => (hf t ht).2)
  have hlow : ∀ t ∈ Icc 0 T, d (f t) ≤ liminf (fun n => Dₙ n (u n t)) atTop := by
    intro t ht
    refine le_liminf_of_closed fun r hr C hC => ?_
    exact h.low r hr (fun n => u (r n) t) (f t)
      (fun n => (hu _).tame ht) (hf t ht).1 ((hf t ht).2.comp hr) C hC
  have hlow' : ∀ᵐ t ∂volume.restrict (Ioc 0 T), d (f t) ≤ liminf (fun n => Dₙ n (u n t)) atTop :=
    (ae_restrict_mem measurableSet_Ioc).mono fun t ht => hlow t (Ioc_subset_Icc_self ht)
  have htot := total_lower hu hlow'
  have hfin : total (d ∘ f) 0 T < ⊤ := htot.trans_lt ENNReal.ofReal_lt_top
  have hB : 0 ≤ runBudget M H := ENNReal.toReal_nonneg.trans (hu 0).budget
  have hfB : (total (d ∘ f) 0 T).toReal ≤ runBudget M H := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top htot
    rwa [ENNReal.toReal_ofReal hB] at this
  have hev : Evolves q f T := evolves_limit hu he h.dom' h.app hf hfm hdm hfin hfB
    fun φ hφ => (h.qmeas φ hφ f hfm).aestronglyMeasurable
  have hE : EnergyBound f T := ⟨hT,hfm,fun t ht => (hf t ht).1.adm,M,fun t ht => (hf t ht).1.bound⟩
  obtain ⟨hs,hbal⟩ := hS f hE (fun t ht => (hf t ht).1) hfin₀ hdm hfin hev
  refine ⟨hs,hf₀,no_loss hu hmod hf ?_ hlow' hdm hbal⟩
  rw [hent]
  exact hg.2.2.2.2

/-- One subsequence and one limit for all bounded intervals of time. -/
theorem Passage.global (h : Passage M H Dₙ d Q q) {u : ℕ → Path} {g : Density}
    (hu : ∀ T > 0, ∀ n, Run M H T (Dₙ n) (u n)) (he : ∀ T > 0, ∀ n, Evolves (Q n) (u n) T)
    (hg : InitialLimit u g) {S : ℝ → Path → Prop}
    (hS : ∀ T > 0, ∀ f, EnergyBound f T → (∀ t ∈ Icc 0 T, Tame M (entropyLevel M H) (f t)) →
      EntropyFinite (f 0) → AEMeasurable (d ∘ f) (volume.restrict (Ioc 0 T)) →
      total (d ∘ f) 0 T < ⊤ → Evolves q f T → S T f ∧ Balance f (d ∘ f) T) :
    ∃ p : ℕ → ℕ, StrictMono p ∧ ∃ f, (∀ T > 0, S T f) ∧ fromData g f ∧
      ∀ T > 0, StrongLimit (u ∘ p) f (fun n => Dₙ (p n)) d (Icc 0 T) false := by
  have hκ := entropyLevel_limit M H
  have hN (N : ℕ) : (0:ℝ) < N+1 := by positivity
  let P (N : ℕ) (F : Filter ℕ) : Prop := ∃ f : Path, Measurable (Function.uncurry f) ∧
    ∀ t ∈ Icc (0:ℝ) (N+1), Tame M (entropyLevel M H) (f t) ∧ ∀ φ : Density, Measurable φ →
      (∃ C, ∀ v, |φ v| ≤ C) → Tendsto (fun n => ∫ v, φ v * u n t v) F (𝓝 (∫ v, φ v * f t v))
  obtain ⟨p,hp,hPp⟩ := diagonal (P := P)
    (fun N F G hGF ⟨f,hfm,hf⟩ => ⟨f,hfm,fun t ht => ⟨(hf t ht).1,fun φ hφ hb => ((hf t ht).2 φ hφ hb).mono_left hGF⟩⟩)
    (fun N r hr => by
      obtain ⟨s,hs,f,hfm,hf⟩ := curve_compact hκ (hN N).le (u := fun n => u (r n))
        (fun n t ht => (hu _ (hN N) _).tame ht) fun φ hφ => by
          obtain ⟨C,hC,hb⟩ := modulus_of_dominated (hu _ (hN N)) (he _ (hN N)) h.dom φ hφ
          exact ⟨C,hC,fun n => hb (r n)⟩
      exact ⟨s,hs,f,hfm,fun t ht => ⟨(hf t ht).1,fun φ hφ hb => tendsto_map'_iff.mpr ((hf t ht).2 φ hφ hb)⟩⟩)
  choose F hFm hF using hPp
  let f : Path := fun t => F ⌊t⌋₊ t
  have hfm : Measurable (Function.uncurry f) := by
    have h₁ : Measurable fun x : ℕ × (ℝ × Vel) => F x.1 x.2.1 x.2.2 :=
      measurable_from_prod_countable_right fun n => hFm n
    exact h₁.comp ((Nat.measurable_floor.comp measurable_fst).prodMk measurable_id)
  have hf (t : ℝ) (ht : 0 ≤ t) : Tame M (entropyLevel M H) (f t) ∧ WeakL1 (fun n => u (p n) t) (f t) := by
    obtain ⟨h₁,h₂⟩ := hF ⌊t⌋₊ t ⟨ht,(Nat.lt_floor_add_one t).le⟩
    exact ⟨h₁,fun φ hφ hb => tendsto_map'_iff.mp (h₂ φ hφ hb)⟩
  have hg' : InitialLimit (fun n => u (p n)) g :=
    ⟨hg.1,hg.2.1,fun φ hφ hb => (hg.2.2.1 φ hφ hb).comp hp.tendsto_atTop,
      hg.2.2.2.1.mono (by rintro _ ⟨n,rfl⟩; exact ⟨p n,rfl⟩),hg.2.2.2.2.comp hp.tendsto_atTop⟩
  have key (T : ℝ) (hT : 0 < T) := (h.comp hp).along (fun n => hu T hT (p n)) (fun n => he T hT (p n)) hg'
    (hS T hT) hfm fun t ht => hf t ht.1
  exact ⟨p,hp,f,fun T hT => (key T hT).1,(key 1 one_pos).2.1,fun T hT => (key T hT).2.2⟩

end Weak

end Kinetic
end
