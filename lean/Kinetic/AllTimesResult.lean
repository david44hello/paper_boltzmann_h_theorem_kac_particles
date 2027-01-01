module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.AllTimes
public import Kinetic.GrazingResult

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic

namespace Tail

open Weak

variable {γ M H M' : ℝ} {K : Dynamics} {Dₙ : ℕ → Dissipation} {u : ℕ → Path} {f : Path}

theorem error_nn (a b : Density) (w : Bool) : 0 ≤ L1error a b w := integral_nonneg fun v => by
  cases w <;> simp only [if_true,Bool.false_eq_true,if_false] <;> positivity

theorem error_triangle {a b c : Density} (ha : Integrable a) (hb : Integrable b) (hc : Integrable c) :
    L1error a b false ≤ L1error a c false + L1error b c false := by
  simp only [L1error,Bool.false_eq_true,if_false,one_mul]
  have i₁ : Integrable (fun v => |a v - c v|) := (ha.sub hc).abs
  have i₂ : Integrable (fun v => |b v - c v|) := (hb.sub hc).abs
  rw [← integral_add i₁ i₂]
  refine integral_mono (ha.sub hb).abs (i₁.add i₂) fun v => ?_
  have := abs_sub_le (a v) (c v) (b v)
  rw [abs_sub_comm (c v) (b v)] at this
  exact this

theorem error_weight {a b : Density} (ha : Admissible a) (hb : Admissible b) :
    L1error a b false ≤ L1error a b true := by
  simp only [L1error,Bool.false_eq_true,if_false,one_mul,if_true]
  refine integral_mono (ha.2.2.1.sub hb.2.2.1).abs ?_ fun v => ?_
  · refine ((moment_int ha).sub (moment_int hb)).abs.congr (ae_of_all _ fun v => ?_)
    simp only [Pi.sub_apply]
    rw [← mul_sub,abs_mul,abs_of_nonneg (by positivity)]
  · exact le_mul_of_one_le_left (abs_nonneg _) (by linarith [sq_nonneg ‖v‖])

/-- Convergence without the weight, uniformly for all times. -/
theorem Follows.uniform (h : Follows M H Dₙ u γ K f M') {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∀ n ≥ N, ∀ t, 0 ≤ t → L1error (u n t) (f t) false + |entropy (u n t) - entropy (f t)| < ε := by
  obtain ⟨T₁,hT₁,N₁,h₁⟩ := h.late (half_pos hε)
  obtain ⟨_,h₂,h₃⟩ := h.settled.equilibrates
  have h₄ : Tendsto (fun t => L1error (f t) (associated (f 0)) true +
      |entropy (f t) - entropy (associated (f 0))|) atTop (𝓝 0) := by
    have := h₃.add (h₂.sub_const (entropy (associated (f 0)))).abs
    rwa [sub_self,abs_zero,add_zero] at this
  obtain ⟨T₂,hT₂⟩ := eventually_atTop.1 (h₄.eventually (gt_mem_nhds (half_pos hε)))
  let T := max T₁ T₂
  have hT : 0 < T := lt_max_of_lt_left hT₁
  obtain ⟨N₂,hN₂⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.mp (h.lim T hT).1 ε hε)
  have hA : Admissible (associated (f 0)) := gaussian_weighted (fun b hb => gauss_int hb) _ _
    h.settled.pos (temperature_pos (h.settled.adm le_rfl) h.settled.pos)
  refine ⟨max N₁ N₂,fun n hn t ht => ?_⟩
  rcases le_total t T with htT|htT
  · have h₅ := hN₂ n ((le_max_right _ _).trans hn) t ⟨ht,htT⟩
    rwa [Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg (add_nonneg (error_nn _ _ _) (abs_nonneg _))] at h₅
  · have k₁ := h₁ n ((le_max_left _ _).trans hn) t ((le_max_left _ _).trans htT)
    have k₂ := hT₂ t ((le_max_right _ _).trans htT)
    have hf := h.settled.adm ht
    have k₃ := error_triangle (h.tame n ht).adm.2.2.1 hf.2.2.1 hA.2.2.1
    have k₄ := error_weight hf hA
    have k₅ := abs_sub_le (entropy (u n t)) (entropy (associated (f 0))) (entropy (f t))
    rw [abs_sub_comm (entropy (associated (f 0))) (entropy (f t))] at k₅
    linarith

/-- The production after a late time is small, uniformly along the sequence. -/
theorem Follows.late_production (h : Follows M H Dₙ u γ K f M') {ε : ℝ} (hε : 0 < ε) :
    ∃ T > 0, ∃ N, ∀ n ≥ N, (∫⁻ t in Ioi T, Dₙ n (u n t)) ≤ ENNReal.ofReal ε := by
  obtain ⟨T₁,hT₁,N₁,h₁⟩ := h.late_upper (half_pos hε)
  obtain ⟨T₂,hT₂,N₂,h₂⟩ := h.late (half_pos hε)
  refine ⟨T₁,hT₁,max N₁ N₂,fun n hn => ?_⟩
  have hle (k : ℕ) : (∫⁻ t in Ioc T₁ (T₁+T₂+k), Dₙ n (u n t)) ≤ ENNReal.ofReal ε := by
    let S : ℝ := T₁+T₂+k
    have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
    have hS1 : T₁ ≤ S := by simp only [S]; linarith
    have hS2 : T₂ ≤ S := by simp only [S]; linarith
    have hS : 0 < S := by linarith
    have hr := h.run S hS n
    have hi := hr.ineq S ⟨hS.le,le_rfl⟩
    have k₁ := (h₁ n ((le_max_left _ _).trans hn) T₁ le_rfl).1
    have k₂ := h₂ n ((le_max_right _ _).trans hn) S hS2
    have k₃ := error_nn (u n S) (associated (f 0)) false
    have k₄ := (abs_lt.mp (show |entropy (u n S) - entropy (associated (f 0))| < ε/2 by linarith)).1
    have hsplit : total (Dₙ n ∘ u n) 0 S = total (Dₙ n ∘ u n) 0 T₁ + ∫⁻ t in Ioc T₁ S, Dₙ n (u n t) := by
      unfold total
      rw [← Ioc_union_Ioc_eq_Ioc hT₁.le hS1,lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]
      rfl
    have hfin := hr.fin
    rw [hsplit] at hfin hi
    have f₁ := ne_top_of_le_ne_top hfin.ne le_self_add
    have f₂ := ne_top_of_le_ne_top hfin.ne le_add_self
    rw [ENNReal.toReal_add f₁ f₂] at hi
    refine (ENNReal.le_ofReal_iff_toReal_le f₂ hε.le).mpr ?_
    linarith
  have hu : Ioi T₁ = ⋃ k : ℕ, Ioc T₁ (T₁+T₂+k) := by
    ext t
    simp only [mem_Ioi,mem_iUnion,mem_Ioc]
    constructor
    · intro ht
      obtain ⟨k,hk⟩ := exists_nat_ge t
      exact ⟨k,ht,by linarith⟩
    · rintro ⟨k,ht,_⟩
      exact ht
  have hm : Monotone fun k : ℕ => Ioc T₁ (T₁+T₂+k) := fun a b hab =>
    Ioc_subset_Ioc_right (by simp only [add_le_add_iff_left]; exact_mod_cast hab)
  rw [hu,setLIntegral_iUnion_of_directed _ hm.directed_le]
  exact iSup_le hle

theorem Follows.whole_production (h : Follows M H Dₙ u γ K f M') (n : ℕ) :
    (∫⁻ t in Ici 0, Dₙ n (u n t)) < ⊤ := by
  have hle (k : ℕ) : (∫⁻ t in Ioc (0:ℝ) (k+1), Dₙ n (u n t)) ≤ ENNReal.ofReal (runBudget M H) := by
    have hr := h.run (k+1) (by positivity) n
    exact (ENNReal.ofReal_toReal hr.fin.ne).symm.le.trans (ENNReal.ofReal_le_ofReal hr.budget)
  have hu : Ioi (0:ℝ) = ⋃ k : ℕ, Ioc (0:ℝ) (k+1) := by
    ext t
    simp only [mem_Ioi,mem_iUnion,mem_Ioc]
    constructor
    · intro ht
      obtain ⟨k,hk⟩ := exists_nat_ge t
      exact ⟨k,ht,by linarith⟩
    · rintro ⟨k,ht,_⟩
      exact ht
  have hm : Monotone fun k : ℕ => Ioc (0:ℝ) (k+1) := fun a b hab =>
    Ioc_subset_Ioc_right (by simp only [add_le_add_iff_right]; exact_mod_cast hab)
  rw [← setLIntegral_congr Ioi_ae_eq_Ici,hu,setLIntegral_iUnion_of_directed _ hm.directed_le]
  exact (iSup_le hle).trans_lt ENNReal.ofReal_lt_top

/-- The whole convergence for all times. -/
theorem Follows.result (h : Follows M H Dₙ u γ K f M') :
    StrongLimit u f Dₙ (prodD γ K) (Ici 0) true := by
  refine ⟨?_,?_,h.whole_production,?_⟩
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨δ,hδ,N₁,h₁⟩ := h.weighted (half_pos hε)
    obtain ⟨N₂,h₂⟩ := h.uniform (lt_min hδ (half_pos hε))
    filter_upwards [eventually_ge_atTop (max N₁ N₂)] with n hn t ht
    have k₁ := h₂ n ((le_max_right _ _).trans hn) t ht
    have k₂ := error_nn (u n t) (f t) false
    have k₃ := abs_nonneg (entropy (u n t) - entropy (f t))
    have k₄ := k₁.trans_le (min_le_left _ _)
    have k₅ := k₁.trans_le (min_le_right _ _)
    have k₆ := h₁ n ((le_max_left _ _).trans hn) t ht (by linarith)
    rw [Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg (add_nonneg (error_nn _ _ _) k₃)]
    linarith
  · rw [← setLIntegral_congr Ioi_ae_eq_Ici]
    exact h.settled.production
  · rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    by_cases hεt : ε = ⊤
    · rw [hεt]
      exact Eventually.of_forall fun n => le_top
    have hε' : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεt
    let δ := ε.toReal/3
    have hδ : 0 < δ := by positivity
    obtain ⟨T₁,hT₁,N,h₁⟩ := h.late_production hδ
    obtain ⟨T₂,hT₂,h₂⟩ := h.settled.late hδ
    let T := max T₁ T₂
    have hT : 0 < T := lt_max_of_lt_left hT₁
    have h₃ := ENNReal.tendsto_nhds_zero.mp (h.lim T hT).2.2.2 (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ)
    filter_upwards [h₃,eventually_ge_atTop N] with n hn hnN
    have hsub : Ici (0:ℝ) ⊆ Icc 0 T ∪ Ioi T := fun t ht => (le_or_gt t T).imp (fun h => ⟨ht,h⟩) id
    refine (lintegral_mono_set hsub).trans ((lintegral_union_le _ _ _).trans ?_)
    have k₁ : (∫⁻ t in Ioi T, ENNReal.ofReal |(Dₙ n (u n t)).toReal - (prodD γ K (f t)).toReal|) ≤
        ENNReal.ofReal δ + ENNReal.ofReal δ := by
      have hpt (t : ℝ) : ENNReal.ofReal |(Dₙ n (u n t)).toReal - (prodD γ K (f t)).toReal| ≤
          Dₙ n (u n t) + prodD γ K (f t) := by
        have a₁ := ENNReal.toReal_nonneg (a := Dₙ n (u n t))
        have a₂ := ENNReal.toReal_nonneg (a := prodD γ K (f t))
        refine (ENNReal.ofReal_le_ofReal (show _ ≤ (Dₙ n (u n t)).toReal + (prodD γ K (f t)).toReal from
          abs_le.mpr ⟨by linarith,by linarith⟩)).trans ?_
        rw [ENNReal.ofReal_add a₁ a₂]
        exact add_le_add ENNReal.ofReal_toReal_le ENNReal.ofReal_toReal_le
      refine (lintegral_mono hpt).trans ?_
      have hm : AEMeasurable (fun t => prodD γ K (f t)) (volume.restrict (Ioi T)) := by
        have hu : Ioi T ⊆ ⋃ k : ℕ, Ioc (0:ℝ) (k+1) := fun t ht => by
          obtain ⟨k,hk⟩ := exists_nat_ge t
          exact mem_iUnion.mpr ⟨k,hT.trans ht,by linarith⟩
        refine AEMeasurable.mono_set hu (aemeasurable_iUnion_iff.mpr fun k => ?_)
        exact sol_measurable (admits_of_active h.settled.active) (h.settled.sol (k+1) (by positivity))
      rw [lintegral_add_right' _ hm]
      exact add_le_add ((lintegral_mono_set (Ioi_subset_Ioi (le_max_left _ _))).trans (h₁ n hnN))
        (h₂ T (le_max_right _ _))
    refine (add_le_add hn k₁).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_add hδ.le hδ.le,← ENNReal.ofReal_add hδ.le (by positivity),← ENNReal.ofReal_toReal hεt]
    congr 1
    simp only [δ]
    ring

end Tail

/-- Corollary 6.6. -/
theorem all_times_result : corAllTimes := by
  intro γ hl hg u g hu hmg hE K Kₙ hcase hsol
  have h01 : (0:ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have hadm (n) : Admissible (u n 0) := (sol_energy (hsol n 1 one_pos)).2.2.1 0 h01
  -- the end of the proof is common for both cases
  have finish {M H : ℝ} {p : ℕ → ℕ} (hp : StrictMono p) (hK : Active K) {f : Path} (hf : Global γ K f)
      (hfg : fromData g f) (hrun : ∀ T > 0, ∀ n, Weak.Run M H T (prodD γ (Kₙ (p n))) (u (p n)))
      (hsame : ∀ n t, 0 ≤ t → SameMoments (u (p n) t) (u (p n) 0))
      (hlim : ∀ T > 0, StrongLimit (u ∘ p) f (fun n => prodD γ (Kₙ (p n))) (prodD γ K) (Icc 0 T) false) :
      StrongLimit (u ∘ p) f (fun n => prodD γ (Kₙ (p n))) (prodD γ K) (Ici 0) true := by
    have hm : mass (f 0) = mass g := integral_congr_ae hfg
    have he : energy (f 0) = energy g := integral_congr_ae (hfg.mono fun v hv => by simp only [hv])
    have hF : Tail.Follows M H (fun n => prodD γ (Kₙ (p n))) (u ∘ p) γ K f (mass (f 0) + energy (f 0)) :=
      ⟨hrun,hsame,⟨hl,hg,hK,hf,by rw [hm]; exact hmg,le_rfl⟩,by rw [he]; exact hE.comp hp.tendsto_atTop,hlim⟩
    exact hF.result
  rcases hcase with ⟨hK,hKn⟩|⟨rfl,b,hb,hbn⟩
  · obtain rfl : Kₙ = fun _ => K := funext hKn
    have hKa := Tail.admits_of_active hK
    obtain ⟨M,H,hM,hH⟩ := Weak.initial_bounds hu hadm
    have hrun (T) (hT : T > 0) (n) := Weak.run_of_sol hl hg hT hKa (hsol n T hT) (hM n) (hH n)
    obtain ⟨p,hp,f,hf,hfg,hlim⟩ := (Weak.passage_fixed hl hg hKa M H).global hrun
      (fun T hT n => Weak.evolves_of_sol (hsol n T hT)) hu (S := fun T f => Sol γ K f T)
      (fun T hT f h₁ h₂ h₃ h₄ h₅ h₆ => by
        have hs := Weak.sol_of_evolves hl hg hKa h₁ h₂ h₃ h₄ h₅ h₆
        exact ⟨hs,balance_of_sol hl hg hT hKa hs⟩)
    exact ⟨p,hp,f,hf,hfg,finish hp hK hf hfg (fun T hT n => hrun T hT (p n)) (fun n t ht =>
      Weak.conserves_admitted hl hg (by linarith : 0 < t+1) hKa _ (hsol _ _ (by linarith)) t
        ⟨ht,by linarith⟩) hlim⟩
  · obtain rfl : Kₙ = fun n => .boltzmann (b n) := funext fun n => (hbn n).1
    have hin (n) := (hbn n).2
    obtain ⟨m,hm⟩ := eventually_atTop.1 (hb.2.1.eventually (ge_mem_nhds (show (16:ℝ≥0∞) < 17 by norm_num)))
    have hb' := Graze.grazes_shift hb m
    have h17 (n) : angularMoment (b (n+m)) 2 ≤ 17 := hm _ (Nat.le_add_left m n)
    have hsm : StrictMono fun n : ℕ => n+m := fun a b h => Nat.add_lt_add_right h m
    have hu' : InitialLimit (fun n => u (n+m)) g :=
      ⟨hu.1,hu.2.1,fun φ hφ hbd => (hu.2.2.1 φ hφ hbd).comp hsm.tendsto_atTop,
        hu.2.2.2.1.mono (by rintro _ ⟨n,rfl⟩; exact ⟨n+m,rfl⟩),hu.2.2.2.2.comp hsm.tendsto_atTop⟩
    obtain ⟨M,H,hM,hH⟩ := Weak.initial_bounds hu' fun n => hadm (n+m)
    have hrun (T) (hT : T > 0) (n) : Weak.Run M H T (productionB (power γ (b (n+m)))) (u (n+m)) :=
      Graze.run_of_inequality hl hg hT (hb'.1 n).1 (hb'.1 n).2 (h17 n)
        (hsol (n+m) T hT) (hin (n+m) T hT) (hM n) (hH n)
    obtain ⟨p,hp,f,hf,hfg,hlim⟩ := (Graze.graze_passage hl hg hb' h17 M H).global hrun
      (fun T hT n => Weak.evolves_of_continuity (hsol (n+m) T hT).2.2.2) hu' (S := fun T f => HSolL γ f T)
      (fun T hT f h₁ h₂ h₃ h₄ h₅ h₆ => by
        have hs := Weak.landau_of_evolves hl hg h₁ h₂ h₃ h₄ h₅ h₆
        exact ⟨hs,balance_of_sol hl hg hT (K := .landau) trivial hs⟩)
    have hpm := hsm.comp hp
    refine ⟨_,hpm,f,hf,hfg,finish hpm trivial hf hfg (fun T hT n => hrun T hT (p n)) (fun n t ht => ?_) hlim⟩
    exact boltzmann_conserves hl hg (hb'.1 (p n)).1 (fun θ _ => (hb'.1 (p n)).2 θ)
      ((h17 (p n)).trans_lt (by norm_num)) (by linarith : 0 < t+1) _ (hsol _ _ (by linarith)) t
      ⟨ht,by linarith⟩

end Kinetic
end
