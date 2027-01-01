module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.SuperCore

@[expose] public section
noncomputable section
open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal Topology NNReal
namespace Kinetic.Super

variable {T : ℝ} {ν : ℝ → ProbabilityMeasure (ℕ → ℝ)} {c : ℝ → (ℕ → ℝ) → ℕ → ℝ} {s t ε : ℝ}

/-! ### The laws on the whole line -/

/-- The nearest time in the interval. -/
def hold (T t : ℝ) : ℝ := max 0 (min t T)

theorem hold_mem (hT : 0 ≤ T) (t : ℝ) : hold T t ∈ Icc 0 T := ⟨le_max_left _ _,max_le hT (min_le_right _ _)⟩
theorem hold_same (ht : t ∈ Icc 0 T) : hold T t = t := by unfold hold; rw [min_eq_left ht.2,max_eq_right ht.1]
theorem hold_cont (T : ℝ) : Continuous (hold T) := by unfold hold; fun_prop
theorem hold_mono (T : ℝ) : Monotone (hold T) := fun _ _ h => max_le_max le_rfl (min_le_min h le_rfl)

theorem Stream.cont' (S : Stream T ν c) : Continuous (fun t => ν (hold T t)) :=
  S.cont.comp_continuous (hold_cont T) fun t => hold_mem S.pos.le t

/-- The laws as a kernel. -/
def Stream.kern (S : Stream T ν c) : ProbabilityTheory.Kernel ℝ (ℕ → ℝ) :=
  ⟨fun t => (ν (hold T t) : Measure (ℕ → ℝ)),Kac.laws_measurable S.cont'⟩

theorem Stream.kern_apply (S : Stream T ν c) (t : ℝ) : S.kern t = (ν (hold T t) : Measure (ℕ → ℝ)) := rfl

instance (S : Stream T ν c) : IsMarkovKernel S.kern := ⟨fun t => by rw [S.kern_apply]; infer_instance⟩

/-- Time and state together. -/
def Stream.both (S : Stream T ν c) : Measure (ℝ × (ℕ → ℝ)) := (volume.restrict (Ioc 0 T)) ⊗ₘ S.kern

instance (S : Stream T ν c) : IsFiniteMeasure S.both := by unfold Stream.both; infer_instance

theorem Stream.both_lintegral (S : Stream T ν c) {F : ℝ × (ℕ → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F p ∂S.both) = ∫⁻ τ in Ioc 0 T, ∫⁻ x, F (τ,x) ∂(ν τ : Measure (ℕ → ℝ)) := by
  rw [Stream.both,Measure.lintegral_compProd hF]
  refine setLIntegral_congr_fun measurableSet_Ioc fun τ hτ => ?_
  simp only [S.kern_apply,hold_same ⟨hτ.1.le,hτ.2⟩]

theorem Stream.comp_meas (S : Stream T ν c) (l : ℕ) : Measurable (fun p : ℝ × (ℕ → ℝ) => c p.1 p.2 l) :=
  (measurable_pi_apply l).comp S.meas

/-! ### Nice functions near the field -/

/-- Finitely many coordinates, and zeros behind them. -/
def pad (m : ℕ) (y : Fin m → ℝ) : ℕ → ℝ := fun i => if h : i < m then y ⟨i,h⟩ else 0

theorem pad_cont (m : ℕ) : Continuous (pad m) := by
  refine continuous_pi fun i => ?_
  unfold pad
  split_ifs with h
  · exact continuous_apply _
  · exact continuous_const

theorem first_cont (m : ℕ) : Continuous (first m) := continuous_pi fun i => continuous_apply _

theorem pad_limit (x : ℕ → ℝ) : Tendsto (fun m => pad m (first m x)) atTop (𝓝 x) := by
  refine tendsto_pi_nhds.mpr fun i => tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop i] with m hm
  simp [pad,first,hm]

/-- A cut-off in the space of finitely many coordinates. -/
def dome (R : ℝ) {E : Type*} [NormedAddCommGroup E] (z : E) : ℝ := max 0 (1 - max 0 (‖z‖ - R))

theorem dome_cont (R : ℝ) {E : Type*} [NormedAddCommGroup E] : Continuous (dome R : E → ℝ) := by unfold dome; fun_prop
theorem dome_nn (R : ℝ) {E : Type*} [NormedAddCommGroup E] (z : E) : 0 ≤ dome R z := le_max_left _ _
theorem dome_le (R : ℝ) {E : Type*} [NormedAddCommGroup E] (z : E) : dome R z ≤ 1 :=
  max_le zero_le_one (by linarith [le_max_left 0 (‖z‖-R)])
theorem dome_one {R : ℝ} {E : Type*} [NormedAddCommGroup E] {z : E} (h : ‖z‖ ≤ R) : dome R z = 1 := by
  unfold dome
  rw [max_eq_left (by linarith : ‖z‖ - R ≤ 0)]
  norm_num
theorem dome_support (R : ℝ) {E : Type*} [NormedAddCommGroup E] [ProperSpace E] : HasCompactSupport (dome R : E → ℝ) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:E) (R+1)) fun z hz => ?_
  rw [Metric.mem_closedBall,dist_zero_right]
  by_contra h
  refine hz ?_
  unfold dome
  refine max_eq_left ?_
  have := le_max_right 0 (‖z‖-R)
  linarith [not_le.mp h]

theorem Stream.near_field (S : Stream T ν c) (l : ℕ) (hε : 0 < ε) : ∃ (M : ℕ) (G : ℝ × (Fin M → ℝ) → ℝ),
    UniformContinuous G ∧ (∃ C, ∀ z, |G z| ≤ C) ∧
    (∫⁻ τ in Ioc 0 T, ∫⁻ x, ENNReal.ofReal |c τ x l - G (τ,first M x)| ∂(ν τ : Measure (ℕ → ℝ))) ≤ ENNReal.ofReal ε := by
  let f (p : ℝ × (ℕ → ℝ)) := c p.1 p.2 l
  have hfm : Measurable f := S.comp_meas l
  have hf : Integrable f S.both := by
    refine ⟨hfm.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm,S.both_lintegral hfm.norm.ennreal_ofReal]
    exact S.fin l
  obtain ⟨h,h₁,-⟩ := hf.exists_boundedContinuous_integral_sub_le (show 0 < ε/3 by positivity)
  have hb (z) : |h z| ≤ ‖h‖ := h.norm_coe_le_norm z
  have hh : Integrable h S.both := Integrable.of_bound h.continuous.measurable.aestronglyMeasurable ‖h‖ (ae_of_all _ hb)
  -- finitely many coordinates
  let hM (m : ℕ) (p : ℝ × (ℕ → ℝ)) : ℝ := h (p.1,pad m (first m p.2))
  have hMc (m) : Continuous (hM m) := h.continuous.comp (continuous_fst.prodMk ((pad_cont m).comp ((first_cont m).comp continuous_snd)))
  have l₁ : Tendsto (fun m => ∫ p, |h p - hM m p| ∂S.both) atTop (𝓝 (∫ _, 0 ∂S.both)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖h‖+‖h‖) (fun m => ?_) (integrable_const _) (fun m => ae_of_all _ fun p => ?_)
      (ae_of_all _ fun p => ?_)
    · exact (h.continuous.sub (hMc m)).abs.measurable.aestronglyMeasurable
    · rw [Real.norm_eq_abs,abs_abs]
      exact (abs_sub _ _).trans (add_le_add (hb _) (hb _))
    · have h₂ : Tendsto (fun m => hM m p) atTop (𝓝 (h p)) :=
        (h.continuous.tendsto p).comp (tendsto_const_nhds.prodMk_nhds (pad_limit p.2))
      have := (tendsto_const_nhds (x := h p)).sub h₂ |>.abs
      simpa using this
  rw [integral_zero] at l₁
  obtain ⟨M,hM₁⟩ := (l₁.eventually (gt_mem_nhds (show 0 < ε/3 by positivity))).exists
  -- compact support
  let H (z : ℝ × (Fin M → ℝ)) : ℝ := h (z.1,pad M z.2)
  have hHc : Continuous H := h.continuous.comp (continuous_fst.prodMk ((pad_cont M).comp continuous_snd))
  let G (R : ℕ) (z : ℝ × (Fin M → ℝ)) : ℝ := dome (R:ℝ) z * H z
  have hGc (R) : Continuous (G R) := (dome_cont _).mul hHc
  let π (p : ℝ × (ℕ → ℝ)) : ℝ × (Fin M → ℝ) := (p.1,first M p.2)
  have hπ : Continuous π := continuous_fst.prodMk ((first_cont M).comp continuous_snd)
  have l₂ : Tendsto (fun R => ∫ p, |hM M p - G R (π p)| ∂S.both) atTop (𝓝 (∫ _, 0 ∂S.both)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖h‖+1*‖h‖) (fun R => ?_) (integrable_const _) (fun R => ae_of_all _ fun p => ?_)
      (ae_of_all _ fun p => ?_)
    · exact ((hMc M).sub ((hGc R).comp hπ)).abs.measurable.aestronglyMeasurable
    · rw [Real.norm_eq_abs,abs_abs]
      refine (abs_sub _ _).trans (add_le_add (hb _) ?_)
      simp only [G,abs_mul,abs_of_nonneg (dome_nn _ _)]
      exact mul_le_mul (dome_le _ _) (hb _) (abs_nonneg _) zero_le_one
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ⌈‖π p‖⌉₊] with R hR
      have : dome (R:ℝ) (π p) = 1 := dome_one ((Nat.le_ceil _).trans (by exact_mod_cast hR))
      simp only [G,this,one_mul]
      change 0 = |h (p.1,pad M (first M p.2)) - h (p.1,pad M (first M p.2))|
      simp
  rw [integral_zero] at l₂
  obtain ⟨R,hR⟩ := (l₂.eventually (gt_mem_nhds (show 0 < ε/3 by positivity))).exists
  refine ⟨M,G R,?_,⟨‖h‖,fun z => ?_⟩,?_⟩
  · exact HasCompactSupport.uniformContinuous_of_continuous ((dome_support (R:ℝ)).mul_right) (hGc R)
  · simp only [G,abs_mul,abs_of_nonneg (dome_nn _ _)]
    exact (mul_le_mul (dome_le _ _) (hb _) (abs_nonneg _) zero_le_one).trans (one_mul _).le
  · have hGm : Measurable (fun p => G R (π p)) := ((hGc R).comp hπ).measurable
    have hGi : Integrable (fun p => G R (π p)) S.both := Integrable.of_bound hGm.aestronglyMeasurable (1*‖h‖) (ae_of_all _ fun p => by
      simp only [G,Real.norm_eq_abs,abs_mul,abs_of_nonneg (dome_nn _ _)]
      exact mul_le_mul (dome_le _ _) (hb _) (abs_nonneg _) zero_le_one)
    have hMi : Integrable (hM M) S.both := Integrable.of_bound (hMc M).measurable.aestronglyMeasurable ‖h‖ (ae_of_all _ fun p => hb _)
    have i₀ : Integrable (fun p => |f p - G R (π p)|) S.both := (hf.sub hGi).abs
    rw [← S.both_lintegral (F := fun p => ENNReal.ofReal |c p.1 p.2 l - G R (π p)|) (hfm.sub hGm).abs.ennreal_ofReal]
    change (∫⁻ p, ENNReal.ofReal |f p - G R (π p)| ∂S.both) ≤ _
    rw [← ofReal_integral_eq_lintegral_ofReal i₀ (ae_of_all _ fun _ => abs_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have i₁ : Integrable (fun p => ‖f p - h p‖) S.both := (hf.sub hh).norm
    have i₂ : Integrable (fun p => |h p - hM M p|) S.both := (hh.sub hMi).abs
    have i₃ : Integrable (fun p => |hM M p - G R (π p)|) S.both := (hMi.sub hGi).abs
    have i₄ : Integrable (fun p => ‖f p - h p‖ + |h p - hM M p|) S.both := i₁.add i₂
    have : (∫ p, |f p - G R (π p)| ∂S.both) ≤ ∫ p, ((‖f p - h p‖ + |h p - hM M p|) + |hM M p - G R (π p)|) ∂S.both := by
      refine integral_mono i₀ (i₄.add i₃) fun p => ?_
      have h₁ := abs_sub_le (f p) (h p) (G R (π p))
      have h₂ := abs_sub_le (h p) (hM M p) (G R (π p))
      change |f p - G R (π p)| ≤ |f p - h p| + |h p - hM M p| + |hM M p - G R (π p)|
      linarith
    refine this.trans ?_
    rw [integral_add i₄ i₃,integral_add i₁ i₂]
    linarith

/-- The mean speed of a coordinate in an interval. -/
def pull (ν : ℝ → ProbabilityMeasure (ℕ → ℝ)) (c : ℝ → (ℕ → ℝ) → ℕ → ℝ) (l : ℕ) (s t : ℝ) : ℝ≥0∞ :=
  ∫⁻ τ in Ioc s t, ∫⁻ x, ENNReal.ofReal |c τ x l| ∂(ν τ : Measure (ℕ → ℝ))

theorem Stream.pull_fin (S : Stream T ν c) (l : ℕ) (hs : 0 ≤ s) (ht : t ≤ T) : pull ν c l s t < ⊤ :=
  (lintegral_mono_set (Ioc_subset_Ioc hs ht)).trans_lt (S.fin l)

theorem Stream.modulus (S : Stream T ν c) (l : ℕ) (hε : 0 < ε) : ∃ h > 0, ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → t - s ≤ h →
    pull ν c l s t ≤ ENNReal.ofReal ε := by
  obtain ⟨δ,hδ,h⟩ := exists_pos_setLIntegral_lt_of_measure_lt (S.fin l).ne (ENNReal.ofReal_pos.mpr hε).ne'
  obtain ⟨r,hr,hr'⟩ : ∃ r > (0:ℝ), ENNReal.ofReal r < δ := by
    have hl : Tendsto (fun r : ℝ => ENNReal.ofReal r) (𝓝[>] 0) (𝓝 0) := by
      have := (ENNReal.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
      rwa [ENNReal.ofReal_zero] at this
    obtain ⟨r,h₁,h₂⟩ := ((hl.eventually (gt_mem_nhds hδ)).and self_mem_nhdsWithin).exists
    exact ⟨r,h₂,h₁⟩
  refine ⟨r,hr,fun s t hs hst ht hh => ?_⟩
  have h₁ := h (Ioc s t) (by
    refine (Measure.restrict_apply_le _ _).trans_lt ?_
    rw [Real.volume_Ioc]
    exact (ENNReal.ofReal_le_ofReal hh).trans_lt hr')
  rw [Measure.restrict_restrict measurableSet_Ioc,inter_eq_left.mpr (Ioc_subset_Ioc hs ht)] at h₁
  exact h₁.le

/-! ### Approximating curves with values in the sequences -/

/-- Random curves as in the first half, filled with zeros, and measured against the first functions of a list. -/
structure Swarm (T : ℝ) (ν : ℝ → ProbabilityMeasure (ℕ → ℝ)) (c : ℝ → (ℕ → ℝ) → ℕ → ℝ) (M : ℕ → ℕ)
    (G : ∀ i, ℝ × (Fin (M i) → ℝ) → ℝ) (n : ℕ) {Ω : Type} [MeasurableSpace Ω] (ρ : Measure Ω) (X V : Ω → ℝ → ℕ → ℝ) : Prop where
  prob : IsProbabilityMeasure ρ
  xmeas : Measurable (Function.uncurry X)
  vmeas : Measurable (Function.uncurry V)
  path : ∀ ω l, IntegrableOn (fun τ => V ω τ l) (Ioc 0 T) ∧
    ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → X ω t l - X ω s l = ∫ τ in Ioc s t, V ω τ l
  law : ∀ t ∈ Icc 0 T, ∀ K ≤ n, ∀ φ : (Fin K → ℝ) → ℝ, (∀ y, |φ y| ≤ 1) → LipschitzWith 1 φ →
    |(∫ ω, φ (first K (X ω t)) ∂ρ) - ∫ x, φ (first K x) ∂(ν t : Measure (ℕ → ℝ))| ≤ 1/((n:ℝ)+1)
  speed : ∀ l s t, 0 ≤ s → s ≤ t → t ≤ T → (∫⁻ ω, (∫⁻ τ in Ioc s t, ENNReal.ofReal |V ω τ l|) ∂ρ) ≤
    pull ν c l s t + ENNReal.ofReal (1/((n:ℝ)+1))
  near : ∀ i ≤ n, ∀ l ≤ n, (∫⁻ ω, (∫⁻ τ in Ioc 0 T, ENNReal.ofReal |V ω τ l - G i (τ,first (M i) (X ω τ))|) ∂ρ) ≤
    (∫⁻ τ in Ioc 0 T, ∫⁻ x, ENNReal.ofReal |c τ x l - G i (τ,first (M i) x)| ∂(ν τ : Measure (ℕ → ℝ))) + ENNReal.ofReal (1/((n:ℝ)+1))

/-- Fewer coordinates. -/
def fewer {K m : ℕ} (h : K ≤ m) (y : Fin m → ℝ) : Fin K → ℝ := fun i => y (Fin.castLE h i)

theorem fewer_lip {K m : ℕ} (h : K ≤ m) : LipschitzWith 1 (fewer h) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one,one_mul,dist_pi_le_iff dist_nonneg]
  exact fun i => dist_le_pi_dist x y _

theorem first_pad {K m : ℕ} (h : K ≤ m) (y : Fin m → ℝ) : first K (pad m y) = fewer h y := by
  funext i
  have : (i:ℕ) < m := i.2.trans_le h
  simp only [first,pad,fewer,dif_pos this]
  rfl

theorem fewer_first {K m : ℕ} (h : K ≤ m) (x : ℕ → ℝ) : fewer h (first m x) = first K x := rfl

theorem swarm_exists (A : Approximable) (S : Stream T ν c) {M : ℕ → ℕ} {G : ∀ i, ℝ × (Fin (M i) → ℝ) → ℝ}
    (hG : ∀ i, UniformContinuous (G i) ∧ ∃ C, ∀ z, |G i z| ≤ C) (n : ℕ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ρ : Measure Ω) (X V : Ω → ℝ → ℕ → ℝ), Swarm T ν c M G n ρ X V := by
  let m := n + 1 + ∑ i ∈ Finset.range (n+1), M i
  have hM (i : ℕ) (hi : i < n+1) : M i ≤ m :=
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hi)).trans (Nat.le_add_left _ _)
  have hn : n < m := by simp only [m]; omega
  have hη : 0 < 1/((n:ℝ)+1) := by positivity
  let g (j : Fin (n+1)) (z : ℝ × (Fin m → ℝ)) : ℝ := G j (z.1,fewer (hM j j.2) z.2)
  obtain ⟨Ω,mΩ,ρ,X,V,N⟩ := A T ν c S m (n+1) g (fun j => by
    obtain ⟨h₁,C,hC⟩ := hG j
    exact ⟨h₁.comp (uniformContinuous_fst.prodMk ((fewer_lip (hM j j.2)).uniformContinuous.comp uniformContinuous_snd)),C,fun z => hC _⟩) _ hη
  have hpm (l : ℕ) : Measurable (fun y : Fin m → ℝ => pad m y l) := (measurable_pi_apply l).comp (pad_cont m).measurable
  refine ⟨Ω,mΩ,ρ,fun ω τ => pad m (X ω τ),fun ω τ => pad m (V ω τ),N.prob,(pad_cont m).measurable.comp N.xmeas,
    (pad_cont m).measurable.comp N.vmeas,fun ω l => ?_,fun t ht K hK φ hφ hL => ?_,fun l s t hs hst ht => ?_,fun i hi l hl => ?_⟩
  · by_cases h : l < m
    · simp only [pad,dif_pos h]
      exact N.path ω ⟨l,h⟩
    · simp only [pad,dif_neg h]
      exact ⟨integrableOn_zero,fun _ _ _ _ _ => by simp⟩
  · have hKm : K ≤ m := hK.trans hn.le
    have := N.law t ht (φ ∘ fewer hKm) (fun y => hφ _) (by simpa using hL.comp (fewer_lip hKm))
    simp only [Function.comp_apply,fewer_first] at this
    simp only [first_pad hKm]
    exact this
  · by_cases h : l < m
    · simp only [pad,dif_pos h]
      exact N.speed ⟨l,h⟩ s t hs hst ht
    · simp [pad,dif_neg h]
  · have h : l < m := hl.trans_lt hn
    have hi' : i < n+1 := Nat.lt_succ_of_le hi
    have := N.near ⟨l,h⟩ ⟨i,hi'⟩
    simp only [g,fewer_first] at this
    simp only [first_pad (hM i hi')]
    simp only [pad,dif_pos h]
    exact this

/-- A list of nice functions that comes near to each coordinate of the field. -/
theorem Stream.list (S : Stream T ν c) : ∃ (M : ℕ → ℕ) (G : ∀ i, ℝ × (Fin (M i) → ℝ) → ℝ),
    (∀ i, UniformContinuous (G i) ∧ ∃ C, ∀ z, |G i z| ≤ C) ∧ ∀ l, ∀ ε > (0:ℝ), ∃ i,
      (∫⁻ τ in Ioc 0 T, ∫⁻ x, ENNReal.ofReal |c τ x l - G i (τ,first (M i) x)| ∂(ν τ : Measure (ℕ → ℝ))) ≤ ENNReal.ofReal ε := by
  have h (i : ℕ) := S.near_field i.unpair.1 (show 0 < 1/((i.unpair.2:ℝ)+1) by positivity)
  choose M G h₁ h₂ h₃ using h
  refine ⟨M,G,fun i => ⟨h₁ i,h₂ i⟩,fun l ε hε => ?_⟩
  obtain ⟨j,hj⟩ := exists_nat_one_div_lt hε
  refine ⟨Nat.pair l j,?_⟩
  have := h₃ (Nat.pair l j)
  simp only [Nat.unpair_pair] at this
  exact this.trans (ENNReal.ofReal_le_ofReal hj.le)

end Kinetic.Super
end
