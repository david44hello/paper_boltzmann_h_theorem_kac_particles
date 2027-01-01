module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.WeakGlobal
public import Kinetic.GibbsState
public import Kinetic.EquilibriumResult

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic

namespace Tail

open Weak

variable {γ M H M' : ℝ} {K : Dynamics} {Dₙ : ℕ → Dissipation} {u : ℕ → Path} {f : Path}

/-- A sequence of runs for all times that converges on bounded intervals to a solution. -/
structure Follows (M H : ℝ) (Dₙ : ℕ → Dissipation) (u : ℕ → Path) (γ : ℝ) (K : Dynamics) (f : Path)
    (M' : ℝ) : Prop where
  run : ∀ T > 0, ∀ n, Run M H T (Dₙ n) (u n)
  same : ∀ n t, 0 ≤ t → SameMoments (u n t) (u n 0)
  settled : Settled γ K f M'
  start : Tendsto (fun n => energy (u n 0)) atTop (𝓝 (energy (f 0)))
  lim : ∀ T > 0, StrongLimit u f Dₙ (prodD γ K) (Icc 0 T) false

theorem Follows.tame (h : Follows M H Dₙ u γ K f M') (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Tame M (entropyLevel M H) (u n t) := (h.run (t+1) (by linarith) n).tame ⟨ht,by linarith⟩

theorem Follows.fin (h : Follows M H Dₙ u γ K f M') (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    EntropyFinite (u n t) := (h.run (t+1) (by linarith) n).ent t ⟨ht,by linarith⟩

theorem Follows.weak (h : Follows M H Dₙ u γ K f M') : WeakL1 (fun n => u n 0) (f 0) :=
  strong_tests (h.lim 1 one_pos) ⟨le_rfl,zero_le_one⟩ (fun n => (h.tame n le_rfl).adm.2.2.1)
    (h.settled.adm le_rfl).2.2.1

/-- The masses of the sequence converge. -/
theorem Follows.mass_lim (h : Follows M H Dₙ u γ K f M') :
    Tendsto (fun n => mass (u n 0)) atTop (𝓝 (mass (f 0))) := mass_limit h.weak

/-- The weight of the energy costs only the difference of the moments and the tails of one state. -/
theorem weighted_le {a b : Density} (ha : Admissible a) (hb : Admissible b) (ρ : ℝ) :
    L1error a b true ≤ (mass a - mass b) + (energy a - energy b) +
      2 * ((1+ρ^2) * L1error a b false + ∫ v, outer ρ v * b v) := by
  have i₁ := (moment_int ha).sub (moment_int hb)
  have i₂ : Integrable (fun v => |a v - b v|) := (ha.2.2.1.sub hb.2.2.1).abs
  have i₃ := outer_int hb ρ
  have i₄ : Integrable (fun v => (1+ρ^2) * |a v - b v| + outer ρ v * b v) := (i₂.const_mul _).add i₃
  have hmom {w : Density} (hw : Admissible w) : (∫ v, (1+‖v‖^2) * w v) = mass w + energy w := by
    have e : (fun v => (1+‖v‖^2) * w v) = fun v => w v + ‖v‖^2 * w v := by ext v; ring
    rw [e,integral_add hw.2.2.1 hw.2.2.2]
    rfl
  have hpt (v : Vel) : (1+‖v‖^2) * |a v - b v| ≤ ((1+‖v‖^2) * a v - (1+‖v‖^2) * b v) +
      2 * ((1+ρ^2) * |a v - b v| + outer ρ v * b v) := by
    have ha0 := ha.2.1 v
    have hb0 := hb.2.1 v
    have hW : 0 ≤ 1+‖v‖^2 := by positivity
    have ho := mul_nonneg (outer_nn ρ v) hb0
    have hr : 0 ≤ (1+ρ^2) * |a v - b v| := by positivity
    rcases le_total (b v) (a v) with h|h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hr ⊢
      linarith [mul_sub (1+‖v‖^2) (a v) (b v)]
    · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hr ⊢
      have key : (1+‖v‖^2) * (b v - a v) ≤ (1+ρ^2) * -(a v - b v) + outer ρ v * b v := by
        by_cases hv : ρ ≤ ‖v‖
        · have : outer ρ v = 1+‖v‖^2 := if_pos hv
          rw [this]
          have := mul_nonneg hW ha0
          linarith [mul_sub (1+‖v‖^2) (b v) (a v)]
        · have h₁ := pow_le_pow_left₀ (norm_nonneg v) (not_le.mp hv).le 2
          have h₂ := mul_le_mul_of_nonneg_right (by linarith : 1+‖v‖^2 ≤ 1+ρ^2) (sub_nonneg.mpr h)
          have h₃ : (1+ρ^2) * -(a v - b v) = (1+ρ^2) * (b v - a v) := by ring
          linarith
      have e₁ : (1+‖v‖^2) * -(a v - b v) = (1+‖v‖^2) * (b v - a v) := by ring
      have e₂ : (1+‖v‖^2) * a v - (1+‖v‖^2) * b v = -((1+‖v‖^2) * (b v - a v)) := by ring
      rw [e₁,e₂]
      linarith
  have i₅ : Integrable (fun v => (1+‖v‖^2) * a v - (1+‖v‖^2) * b v) := i₁
  have h₁ := integral_mono_of_nonneg (ae_of_all _ fun v => by positivity) (i₅.add (i₄.const_mul 2))
    (ae_of_all _ hpt)
  have e : (∫ v, (((1+‖v‖^2) * a v - (1+‖v‖^2) * b v) + 2 * ((1+ρ^2) * |a v - b v| + outer ρ v * b v))) =
      (mass a - mass b) + (energy a - energy b) +
      2 * ((1+ρ^2) * L1error a b false + ∫ v, outer ρ v * b v) := by
    rw [integral_add i₅ (i₄.const_mul 2),integral_sub (moment_int ha) (moment_int hb),hmom ha,hmom hb,
      integral_const_mul,integral_add (i₂.const_mul _) i₃,integral_const_mul]
    simp only [L1error,Bool.false_eq_true,if_false,one_mul]
    ring
  simp only [L1error,if_true] at h₁ ⊢
  exact h₁.trans_eq e

/-- Nearness without the weight gives nearness with the weight, uniformly in time. -/
theorem Follows.weighted (h : Follows M H Dₙ u γ K f M') {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ N, ∀ n ≥ N, ∀ t, 0 ≤ t → L1error (u n t) (f t) false < δ → L1error (u n t) (f t) true < ε := by
  obtain ⟨ρ,_,hρ⟩ := h.settled.tight (show 0 < ε/8 by positivity)
  have h₁ := (h.mass_lim.sub_const (mass (f 0))).add (h.start.sub_const (energy (f 0)))
  rw [sub_self,sub_self,add_zero] at h₁
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h₁.eventually (gt_mem_nhds (show 0 < ε/4 by positivity)))
  refine ⟨ε/(8*(1+ρ^2)),by positivity,N,fun n hn t ht hd => ?_⟩
  have h₂ := weighted_le (h.tame n ht).adm (h.settled.adm ht) ρ
  have h₃ : (∫ v, outer ρ v * f t v) ≤ ε/8 := hρ t ht
  have h₄ := hN n hn
  rw [(h.same n t ht).1,(h.same n t ht).2.2,(h.settled.same ht).1,(h.settled.same ht).2.2] at h₂
  have h₅ : (1+ρ^2) * L1error (u n t) (f t) false < ε/8 := by
    have := mul_lt_mul_of_pos_left hd (show 0 < 1+ρ^2 by positivity)
    refine this.trans_eq ?_
    field_simp
  linarith

theorem Follows.start_lim (h : Follows M H Dₙ u γ K f M') :
    Tendsto (fun n => L1error (u n 0) (f 0) true) atTop (𝓝 0) := by
  have h₁ := Metric.tendstoUniformlyOn_iff.mp (h.lim 1 one_pos).1
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ,hδ,N,hN⟩ := h.weighted hε
  filter_upwards [h₁ δ hδ,eventually_ge_atTop N] with n hn hnN
  have h₂ := hn 0 ⟨le_rfl,zero_le_one⟩
  have hp : 0 ≤ L1error (u n 0) (f 0) false := integral_nonneg fun v => by simp
  have hp' : 0 ≤ L1error (u n 0) (f 0) true := integral_nonneg fun v => by
    simp only [if_true]
    positivity
  rw [Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg (add_nonneg hp (abs_nonneg _))] at h₂
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hp']
  exact hN n hnN 0 le_rfl (by linarith [abs_nonneg (entropy (u n 0) - entropy (f 0))])

theorem around_near (a : Vel) {w z : Density} (hw : Admissible w) (hz : Admissible z) :
    |around a w - around a z| ≤ 2*(1+‖a‖^2) * L1error w z true := by
  have i₁ := (around_int a hw).1
  have i₂ := (around_int a hz).1
  have i₃ : Integrable (fun v => (1+‖v‖^2) * |w v - z v|) := by
    refine ((moment_int hw).sub (moment_int hz)).abs.congr (ae_of_all _ fun v => ?_)
    simp only [Pi.sub_apply]
    rw [← mul_sub,abs_mul,abs_of_nonneg (by positivity)]
  unfold around
  rw [← integral_sub i₁ i₂]
  have h₁ := norm_integral_le_of_norm_le (f := fun v => ‖v-a‖^2 * w v - ‖v-a‖^2 * z v)
    (i₃.const_mul (2*(1+‖a‖^2))) (ae_of_all _ fun v => by
      rw [← mul_sub,norm_mul,Real.norm_of_nonneg (sq_nonneg _),Real.norm_eq_abs,← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have h₂ := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le v a) 2
      nlinarith [sq_nonneg (‖v‖-‖a‖),sq_nonneg (‖v‖*‖a‖)])
  rw [integral_const_mul] at h₁
  simpa only [L1error,if_true,Real.norm_eq_abs] using h₁

theorem Follows.around_lim (h : Follows M H Dₙ u γ K f M') (a : Vel) :
    Tendsto (fun n => around a (u n 0)) atTop (𝓝 (around a (f 0))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h₁ := h.start_lim.const_mul (2*(1+‖a‖^2))
  rw [mul_zero] at h₁
  exact squeeze_zero (fun n => norm_nonneg _)
    (fun n => around_near a (h.tame n le_rfl).adm (h.settled.adm le_rfl)) h₁

/-- The entropy at each time converges. -/
theorem Follows.entropy_lim (h : Follows M H Dₙ u γ K f M') {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n => entropy (u n t)) atTop (𝓝 (entropy (f t))) := by
  have h₁ := Metric.tendstoUniformlyOn_iff.mp (h.lim (t+1) (by linarith)).1
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h₁ ε hε] with n hn
  have h₂ := hn t ⟨ht,by linarith⟩
  have hp : 0 ≤ L1error (u n t) (f t) false := integral_nonneg fun v => by simp
  rw [Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg (add_nonneg hp (abs_nonneg _))] at h₂
  rw [Real.dist_eq]
  linarith

/-- The production on a bounded interval converges. -/
theorem Follows.total_lim (h : Follows M H Dₙ u γ K f M') {T : ℝ} (hT : 0 < T) :
    Tendsto (fun n => (total (Dₙ n ∘ u n) 0 T).toReal) atTop
      (𝓝 (total (prodD γ K ∘ f) 0 T).toReal) := by
  obtain ⟨_,h₂,_,h₄⟩ := h.lim T hT
  have hsol := h.settled.sol T hT
  have hK := admits_of_active h.settled.active
  have m₂ := sol_measurable hK hsol
  have f₂ := (sol_data hsol).2
  have i₂ : IntegrableOn (fun r => (prodD γ K (f r)).toReal) (Ioc 0 T) :=
    integrable_toReal_of_lintegral_ne_top m₂ f₂.ne
  have e₂ : (∫ r in Ioc 0 T, (prodD γ K (f r)).toReal) = (total (prodD γ K ∘ f) 0 T).toReal :=
    integral_toReal m₂ (ae_lt_top' m₂ f₂.ne)
  have h₅ : Tendsto (fun n => (∫⁻ t in Ioc 0 T,
      ENNReal.ofReal |(Dₙ n (u n t)).toReal - (prodD γ K (f t)).toReal|).toReal) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h₄
    rw [ENNReal.toReal_zero] at this
    refine this.congr fun n => ?_
    simp only [Function.comp_apply]
    rw [setLIntegral_congr Ioc_ae_eq_Icc]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) h₅
  have hr := h.run T hT n
  have i₁ := production_int hr
  have e₁ : (∫ r in Ioc 0 T, (Dₙ n (u n r)).toReal) = (total (Dₙ n ∘ u n) 0 T).toReal :=
    integral_toReal hr.dmeas (ae_lt_top' hr.dmeas hr.fin.ne)
  rw [← e₁,← e₂,← integral_sub i₁ i₂]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  have := integral_eq_lintegral_of_nonneg_ae (μ := volume.restrict (Ioc 0 T))
    (f := fun t => ‖(Dₙ n (u n t)).toReal - (prodD γ K (f t)).toReal‖) (ae_of_all _ fun t => norm_nonneg _)
    (i₁.sub i₂).norm.aestronglyMeasurable
  simp only [Real.norm_eq_abs] at this ⊢
  exact this

/-- For late times the entropy of the sequence is below the limit entropy. -/
theorem Follows.late_upper (h : Follows M H Dₙ u γ K f M') {ε : ℝ} (hε : 0 < ε) :
    ∃ T > 0, ∃ N, ∀ n ≥ N, ∀ t ≥ T, entropy (u n 0) - (total (Dₙ n ∘ u n) 0 T).toReal ≤
      entropy (associated (f 0)) + ε ∧ entropy (u n t) ≤ entropy (associated (f 0)) + ε := by
  obtain ⟨_,h₂,_⟩ := h.settled.equilibrates
  obtain ⟨T₀,hT₀⟩ := eventually_atTop.1 (h₂.eventually (gt_mem_nhds (show entropy (associated (f 0)) <
    entropy (associated (f 0)) + ε/2 by linarith)))
  let T := max T₀ 1
  have hT : 0 < T := lt_max_of_lt_right one_pos
  have h₃ := (h.settled.entropy_facts le_rfl hT.le).2
  have h₄ := hT₀ T (le_max_left _ _)
  have h₅ := (h.entropy_lim le_rfl).sub (h.total_lim hT)
  have h₆ : entropy (f 0) - (total (prodD γ K ∘ f) 0 T).toReal = entropy (f T) := by
    rw [← h₃]
    simp only [total,Function.comp_apply]
    ring
  rw [h₆] at h₅
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h₅.eventually (gt_mem_nhds (show entropy (f T) <
    entropy (f T) + ε/2 by linarith)))
  refine ⟨T,hT,N,fun n hn t ht => ?_⟩
  have h₇ := hN n hn
  have h₈ : entropy (u n 0) - (total (Dₙ n ∘ u n) 0 T).toReal ≤ entropy (associated (f 0)) + ε := by linarith
  refine ⟨h₈,?_⟩
  have ht0 : 0 < t := hT.trans_le ht
  have hr := h.run t ht0 n
  have h₉ := hr.ineq t ⟨ht0.le,le_rfl⟩
  have h₁₀ : (total (Dₙ n ∘ u n) 0 T).toReal ≤ (total (Dₙ n ∘ u n) 0 t).toReal :=
    ENNReal.toReal_mono hr.fin.ne (lintegral_mono_set (Ioc_subset_Ioc_right ht))
  linarith

/-- Along moving late times a subsequence tends to the Maxwellian. -/
theorem Follows.late_state (h : Follows M H Dₙ u γ K f M') {p : ℕ → ℕ} (hp : Tendsto p atTop atTop)
    {t : ℕ → ℝ} (ht : ∀ n, 0 ≤ t n) (hl : Tendsto t atTop atTop) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ Tendsto (fun n => L1error (u (p (r n)) (t (r n))) (associated (f 0)) false +
      |entropy (u (p (r n)) (t (r n))) - entropy (associated (f 0))|) atTop (𝓝 0) := by
  have hκ := entropyLevel_limit M H
  have hf0 := h.settled.adm le_rfl
  have hm := h.settled.pos
  have hθ := temperature_pos hf0 hm
  have hA : Admissible (associated (f 0)) := gaussian_weighted (fun b hb => gauss_int hb) _ _ hm hθ
  obtain ⟨r,hr,g,_,hg⟩ := curve_compact (T := 0) hκ le_rfl (u := fun n _ => u (p n) (t n))
    (fun n _ _ => h.tame _ (ht n)) fun φ _ => ⟨0,le_rfl,fun n s _ r _ => by simp⟩
  obtain ⟨hgt,hgw⟩ := hg 0 ⟨le_rfl,le_rfl⟩
  set w := g 0
  let x (n : ℕ) := u (p (r n)) (t (r n))
  have hxt (n) : Tame M (entropyLevel M H) (x n) := h.tame _ (ht _)
  have hxi (n) : EntropyFinite (x n) := h.fin _ (ht _)
  have hpr : Tendsto (fun n => p (r n)) atTop atTop := hp.comp hr.tendsto_atTop
  have hsame := associated_same hf0 hm hA
  -- the mass
  have h₁ : mass w = mass (associated (f 0)) := by
    rw [hsame.1]
    refine tendsto_nhds_unique (mass_limit hgw) ((h.mass_lim.comp hpr).congr fun n => ?_)
    exact ((h.same _ _ (ht _)).1).symm
  -- the energy around the mean velocity
  have h₂ (a : Vel) : around a w ≤ around a (associated (f 0)) := by
    rw [around_same a hA hf0 hsame]
    have hlim := h.around_lim a
    refine around_lower a (fun n => (hxt n).adm) hgt.adm hgw fun ε hε => ?_
    filter_upwards [(hlim.comp hpr).eventually (gt_mem_nhds (show around a (f 0) < around a (f 0) + ε by linarith))]
      with n hn
    simp only [Function.comp_apply] at hn
    have := around_same a (hxt n).adm (h.tame (p (r n)) le_rfl).adm (h.same _ _ (ht _))
    rw [this]
    exact hn.le
  -- the entropy
  have hupper : ∀ ε > 0, ∀ᶠ n in atTop, entropy (x n) ≤ entropy (associated (f 0)) + ε := by
    intro ε hε
    obtain ⟨T,_,N,hN⟩ := h.late_upper hε
    filter_upwards [hpr.eventually_ge_atTop N,(hl.comp hr.tendsto_atTop).eventually_ge_atTop T] with n h₁ h₂
    exact (hN _ h₁ _ h₂).2
  have hlow : ∀ ε > 0, EntropyFinite w ∧ entropy w ≤ entropy (associated (f 0)) + ε := by
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.1 (hupper ε hε)
    exact entropy_lower hκ (fun n => hxt (n+N)) hgt (hgw.comp (strictMono_id.add_const N))
      (fun n => hxi (n+N)) fun n => hN _ (Nat.le_add_left N n)
  have hwi := (hlow 1 one_pos).1
  have h₃ : entropy w ≤ entropy (associated (f 0)) := le_of_forall_pos_le_add fun ε hε => (hlow ε hε).2
  obtain ⟨hAi,hae⟩ := gibbs_state ((mass (f 0))⁻¹ • momentum (f 0)) hm hθ hA hgt.adm hwi h₁ (h₂ _) h₃
  have hAt : Tame M (entropyLevel M H) (associated (f 0)) := hgt.congr hA.1 hA.2.1 hae
  have hAw : WeakL1 x (associated (f 0)) := WeakL1.congr hgw hae
  have hs := strong_of_entropy hκ hxt hAt hAw hxi hAi hupper
  have he : Tendsto (fun n => |entropy (x n) - entropy (associated (f 0))|) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hupper (ε/2) (half_pos hε),entropy_eventually hκ hxt hAt hAw hxi (half_pos hε)] with n h₁ h₂
    rw [Real.dist_eq,sub_zero,abs_abs,abs_lt]
    constructor <;> linarith
  refine ⟨r,hr,?_⟩
  have := hs.add he
  rw [add_zero] at this
  refine this.congr fun n => ?_
  simp [L1error,x]

/-- For all late times and all large indices the sequence is near the Maxwellian. -/
theorem Follows.late (h : Follows M H Dₙ u γ K f M') {ε : ℝ} (hε : 0 < ε) :
    ∃ T > 0, ∃ N, ∀ n ≥ N, ∀ t ≥ T, L1error (u n t) (associated (f 0)) false +
      |entropy (u n t) - entropy (associated (f 0))| < ε := by
  by_contra hn
  push Not at hn
  choose p hp t ht hb using fun n : ℕ => hn (n+1) (by positivity) n
  have hpt : Tendsto p atTop atTop := tendsto_atTop_mono hp tendsto_id
  have ht0 (n : ℕ) : 0 ≤ t n := le_trans (by positivity) (ht n)
  have htt : Tendsto t atTop atTop :=
    tendsto_atTop_mono (fun n => (le_add_of_nonneg_right zero_le_one).trans (ht n)) tendsto_natCast_atTop_atTop
  obtain ⟨r,_,hr⟩ := h.late_state hpt ht0 htt
  obtain ⟨n,hn⟩ := (hr.eventually (gt_mem_nhds hε)).exists
  exact absurd hn (not_lt.mpr (hb _))

end Tail

end Kinetic
end
