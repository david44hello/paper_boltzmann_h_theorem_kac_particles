module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.SuperLimitLaw

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Super

variable {T : ℝ} {ν : ℝ → ProbabilityMeasure (ℕ → ℝ)} {c : ℝ → (ℕ → ℝ) → ℕ → ℝ} {s t ε : ℝ}
  {M : ℕ → ℕ} {G : ∀ i, ℝ × (Fin (M i) → ℝ) → ℝ}
  {Ω : ℕ → Type} {mΩ : ∀ n, MeasurableSpace (Ω n)} {ρ : ∀ n, Measure (Ω n)} {X V : ∀ n, Ω n → ℝ → ℕ → ℝ}
  {P : ProbabilityMeasure Grid} {p : ℕ → ℕ}

/-- Uniform continuity as a linear bound. -/
theorem gentle {m : ℕ} {g : ℝ × (Fin m → ℝ) → ℝ} (h : UniformContinuous g) {C : ℝ} (hC : ∀ z, |g z| ≤ C) (hε : 0 < ε) :
    ∃ K, 0 ≤ K ∧ ∀ τ x y, |g (τ,x) - g (τ,y)| ≤ ε + K * ∑ j, |x j - y j| := by
  obtain ⟨δ,hδ,h'⟩ := Metric.uniformContinuous_iff.mp h ε hε
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  refine ⟨2*C/δ,by positivity,fun τ x y => ?_⟩
  have hsum : 0 ≤ ∑ j, |x j - y j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  by_cases hd : dist x y < δ
  · have h₁ := h' (a := (τ,x)) (b := (τ,y)) (by rw [Prod.dist_eq]; simpa [hδ] using hd)
    rw [Real.dist_eq] at h₁
    have : 0 ≤ 2*C/δ * ∑ j, |x j - y j| := by positivity
    linarith
  · have h₁ : dist x y ≤ ∑ j, |x j - y j| := by
      rw [dist_pi_le_iff hsum]
      intro j
      rw [Real.dist_eq]
      exact Finset.single_le_sum (f := fun j => |x j - y j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    have h₂ : δ ≤ ∑ j, |x j - y j| := (not_lt.mp hd).trans h₁
    have h₃ : 2*C ≤ 2*C/δ * ∑ j, |x j - y j| := by
      calc 2*C = 2*C/δ*δ := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left h₂ (by positivity)
    have h₄ := (abs_sub (g (τ,x)) (g (τ,y))).trans (add_le_add (hC _) (hC _))
    linarith

/-! ### Rational times before a given time -/

def walk (N : ℕ) (τ : ℝ) : ℚ := (⌊τ*((N:ℝ)+1)⌋ : ℚ) / ((N:ℚ)+1)

theorem walk_cast (N : ℕ) (τ : ℝ) : ((walk N τ : ℚ) : ℝ) = (⌊τ*((N:ℝ)+1)⌋ : ℝ) / ((N:ℝ)+1) := by unfold walk; push_cast; rfl

theorem walk_le (N : ℕ) (τ : ℝ) : (walk N τ : ℝ) ≤ τ := by
  rw [walk_cast,div_le_iff₀ (by positivity)]
  exact Int.floor_le _

theorem walk_near (N : ℕ) (τ : ℝ) : τ - walk N τ ≤ 1/((N:ℝ)+1) := by
  rw [walk_cast,sub_le_iff_le_add,← add_div,le_div_iff₀ (by positivity)]
  have := (Int.lt_floor_add_one (τ*((N:ℝ)+1))).le
  linarith

theorem walk_nn (N : ℕ) {τ : ℝ} (h : 0 ≤ τ) : (0:ℝ) ≤ walk N τ := by
  rw [walk_cast]
  have : (0:ℤ) ≤ ⌊τ*((N:ℝ)+1)⌋ := Int.floor_nonneg.mpr (by positivity)
  have : (0:ℝ) ≤ (⌊τ*((N:ℝ)+1)⌋ : ℝ) := by exact_mod_cast this
  positivity

theorem walk_mem (N : ℕ) {τ : ℝ} (h : τ ∈ Icc 0 T) : (walk N τ : ℝ) ∈ Icc 0 T := ⟨walk_nn N h.1,(walk_le N τ).trans h.2⟩

theorem walk_limit (τ : ℝ) : Tendsto (fun N => (walk N τ : ℝ)) atTop (𝓝 τ) := by
  have h₁ : Tendsto (fun N : ℕ => τ - 1/((N:ℝ)+1)) atTop (𝓝 (τ-0)) := tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
  rw [sub_zero] at h₁
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h₁ tendsto_const_nhds (fun N => by have := walk_near N τ; change τ - 1/((N:ℝ)+1) ≤ walk N τ; linarith)
    (fun N => walk_le N τ)

/-- The state at the last rational time of the step. -/
theorem walk_meas (N : ℕ) : Measurable (fun q : Grid × ℝ => row (walk N q.2) q.1) := by
  have h : Measurable (fun q : Grid × ℤ => row ((q.2 : ℚ)/((N:ℚ)+1)) q.1) :=
    measurable_from_prod_countable_left fun k => (row_cont ((k:ℚ)/((N:ℚ)+1))).measurable
  exact h.comp (measurable_fst.prodMk (Int.measurable_floor.comp (measurable_snd.mul_const _)))

theorem hold_walk (N : ℕ) {τ : ℝ} (h : τ ∈ Icc 0 T) : hold T (walk N τ) = walk N τ := hold_same (walk_mem N h)

/-! ### Increments -/

theorem Swarm.step {n : ℕ} {Ω : Type} [MeasurableSpace Ω] {ρ : Measure Ω} {X V : Ω → ℝ → ℕ → ℝ} (W : Swarm T ν c M G n ρ X V)
    (l : ℕ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    (∫⁻ ω, ENNReal.ofReal |X ω t l - X ω s l| ∂ρ) ≤ pull ν c l s t + ENNReal.ofReal (1/((n:ℝ)+1)) := by
  refine (lintegral_mono fun ω => ?_).trans (W.speed l s t hs hst ht)
  rw [(W.path ω l).2 s t hs hst ht]
  have h₁ := enorm_integral_le_lintegral_enorm (μ := volume.restrict (Ioc s t)) (fun τ => V ω τ l)
  simpa only [Real.enorm_eq_ofReal_abs] using h₁

/-- The truncated distance. -/
def near1 (x : ℝ) : ℝ := min 1 |x|

theorem near1_nn (x : ℝ) : 0 ≤ near1 x := le_min zero_le_one (abs_nonneg _)
theorem near1_le (x : ℝ) : near1 x ≤ 1 := min_le_left _ _
theorem near1_abs (x : ℝ) : near1 x ≤ |x| := min_le_right _ _
theorem near1_bd (x : ℝ) : |near1 x| ≤ 1 := by rw [abs_of_nonneg (near1_nn x)]; exact near1_le x
theorem near1_cont : Continuous near1 := by unfold near1; fun_prop
theorem near1_add (x y : ℝ) : near1 (x+y) ≤ near1 x + near1 y := by
  unfold near1
  have h := abs_add_le x y
  rcases le_total 1 |x| with h₁ | h₁ <;> rcases le_total 1 |y| with h₂ | h₂
  · rw [min_eq_left h₁,min_eq_left h₂]; exact (min_le_left _ _).trans (by norm_num)
  · rw [min_eq_left h₁]; exact (min_le_left _ _).trans (by have := le_min zero_le_one (abs_nonneg y); linarith)
  · rw [min_eq_left h₂]; exact (min_le_left _ _).trans (by have := le_min zero_le_one (abs_nonneg x); linarith)
  · rw [min_eq_right h₁,min_eq_right h₂]; exact (min_le_right _ _).trans h

theorem real_of_lintegral {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [IsFiniteMeasure ρ] {f : Ω → ℝ} (hf : Measurable f) (h0 : ∀ ω, 0 ≤ f ω)
    {C : ℝ} (hC : ∀ ω, f ω ≤ C) {a : ℝ} (ha : 0 ≤ a) (h : (∫⁻ ω, ENNReal.ofReal (f ω) ∂ρ) ≤ ENNReal.ofReal a) : (∫ ω, f ω ∂ρ) ≤ a := by
  have hi : Integrable f ρ := Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ fun ω => by
    rw [Real.norm_of_nonneg (h0 ω)]; exact hC ω)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ h0)] at h
  exact (ENNReal.ofReal_le_ofReal_iff ha).mp h

/-- The increments in the limit. -/
theorem Swarms.step_le (W : Swarms T ν c M G ρ X V) (S : Stream T ν c) (hl : Tendsto (fun n => W.law (p n)) atTop (𝓝 P)) (hp : StrictMono p)
    (l : ℕ) {r r' : ℚ} (h0 : (0:ℝ) ≤ r) (hr : r ≤ r') (hT : (r':ℝ) ≤ T) {a : ℝ} (ha : 0 ≤ a) (h : pull ν c l r r' ≤ ENNReal.ofReal a) :
    (∫ z, near1 (z (r',l) - z (r,l)) ∂(P : Measure Grid)) ≤ a := by
  have hr' : (r:ℝ) ≤ r' := by exact_mod_cast hr
  have hcont : Continuous (fun z : Grid => near1 (z (r',l) - z (r,l))) :=
    near1_cont.comp ((continuous_apply (r',l)).sub (continuous_apply (r,l)))
  refine W.mean_le hl hp hcont (fun z => near1_bd _) fun δ hδ => ?_
  have h₁ := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hδ)
  filter_upwards [h₁] with n hn
  letI := (W n).prob
  have e₁ : hold T r = r := hold_same ⟨h0,hr'.trans hT⟩
  have e₂ : hold T r' = r' := hold_same ⟨h0.trans hr',hT⟩
  refine real_of_lintegral (f := fun ω => near1 (grid T (X n ω) (r',l) - grid T (X n ω) (r,l))) (hcont.measurable.comp (W n).grid_meas) (fun _ => near1_nn _) (fun _ => near1_le _)
    (by positivity) ?_
  have h₂ := (W n).step l h0 hr' hT
  refine (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (near1_abs _)).trans ?_
  simp only [grid,e₁,e₂]
  refine h₂.trans ?_
  rw [ENNReal.ofReal_add ha hδ.le]
  exact add_le_add h (ENNReal.ofReal_le_ofReal hn.le)

/-! ### Integrals of nice functions along the rational times -/

def riem (G : ∀ i, ℝ × (Fin (M i) → ℝ) → ℝ) (i N : ℕ) (s t : ℝ) (z : Grid) : ℝ :=
  ∫ τ in Ioc s t, G i (τ,first (M i) (row (walk N τ) z))

theorem riem_cont (hG : ∀ i, UniformContinuous (G i) ∧ ∃ C, ∀ z, |G i z| ≤ C) (i N : ℕ) (s t : ℝ) : Continuous (riem G i N s t) := by
  obtain ⟨h₁,C,hC⟩ := hG i
  refine continuous_of_dominated (bound := fun _ => C) (fun z => ?_) (fun z => ae_of_all _ fun τ => hC _) (integrable_const _) (ae_of_all _ fun τ => ?_)
  · have : Measurable (fun τ : ℝ => row (walk N τ) z) := (walk_meas N).comp (measurable_const.prodMk measurable_id)
    exact (h₁.continuous.measurable.comp (measurable_id.prodMk ((first_cont _).measurable.comp this))).aestronglyMeasurable
  · exact h₁.continuous.comp (continuous_const.prodMk ((first_cont _).comp (row_cont _)))

/-- The equation with a nice function in place of the field, with a small error. -/
theorem Swarms.riem_le (W : Swarms T ν c M G ρ X V) (S : Stream T ν c) (hG : ∀ i, UniformContinuous (G i) ∧ ∃ C, ∀ z, |G i z| ≤ C)
    (hl : Tendsto (fun n => W.law (p n)) atTop (𝓝 P)) (hp : StrictMono p) (i l : ℕ) {r r' : ℚ} (h0 : (0:ℝ) ≤ r) (hr : r ≤ r')
    (hT : (r':ℝ) ≤ T) {a : ℝ} (ha : 0 ≤ a)
    (h : (∫⁻ τ in Ioc 0 T, ∫⁻ x, ENNReal.ofReal |c τ x l - G i (τ,first (M i) x)| ∂(ν τ : Measure (ℕ → ℝ))) ≤ ENNReal.ofReal a) (hε : 0 < ε) :
    ∃ N₀, ∀ N ≥ N₀, (∫ z, near1 (z (r',l) - z (r,l) - riem G i N r r' z) ∂(P : Measure Grid)) ≤ a + ε := by
  have hr' : (r:ℝ) ≤ r' := by exact_mod_cast hr
  have hTpos := S.pos
  obtain ⟨hg,C,hC⟩ := hG i
  obtain ⟨K,hK,hKb⟩ := gentle hg hC (show 0 < ε/(4*T) by positivity)
  let w : ℝ := ε/(4*T*(K+1)*(M i+1))
  have hw : 0 < w := by positivity
  choose h₁ h₁0 h₁' using fun j : Fin (M i) => S.modulus (j:ℕ) hw
  have hNex : ∀ᶠ N : ℕ in atTop, ∀ j : Fin (M i), 1/((N:ℝ)+1) ≤ h₁ j :=
    eventually_all.mpr fun j => ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds (h₁0 j))).mono fun _ h => h.le
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp hNex
  refine ⟨N₀,fun N hN => ?_⟩
  have hNj := hN₀ N hN
  have hcont : Continuous (fun z : Grid => near1 (z (r',l) - z (r,l) - riem G i N r r' z)) :=
    near1_cont.comp (((continuous_apply (r',l)).sub (continuous_apply (r,l))).sub (riem_cont hG i N r r'))
  refine W.mean_le hl hp hcont (fun z => near1_bd _) fun δ hδ => ?_
  let B : ℝ := 1 + K * (M i * T)
  have hB : 0 < B := by positivity
  have hn₁ := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds (show 0 < δ/B by positivity))
  filter_upwards [hn₁,eventually_ge_atTop i,eventually_ge_atTop l] with n hn hni hnl
  letI := (W n).prob
  have e₁ : hold T r = r := hold_same ⟨h0,hr'.trans hT⟩
  have e₂ : hold T r' = r' := hold_same ⟨h0.trans hr',hT⟩
  have hηp : 0 < 1/((n:ℝ)+1) := by positivity
  let η := 1/((n:ℝ)+1)
  let D (ω : Ω n) (τ : ℝ) (j : Fin (M i)) : ℝ := X n ω τ j - X n ω (hold T (walk N τ)) j
  have hwm : Measurable (fun τ : ℝ => hold T (walk N τ)) := by
    refine (hold_cont T).measurable.comp ?_
    have e : (fun τ : ℝ => ((walk N τ : ℚ) : ℝ)) = fun τ => (⌊τ*((N:ℝ)+1)⌋ : ℝ) / ((N:ℝ)+1) := funext (walk_cast N)
    rw [e]
    exact (measurable_from_top.comp (Int.measurable_floor.comp (measurable_id.mul_const _))).div_const _
  have hDm (j) : Measurable (fun q : Ω n × ℝ => D q.1 q.2 j) :=
    ((measurable_pi_apply (j:ℕ)).comp (W n).xmeas).sub ((measurable_pi_apply (j:ℕ)).comp ((W n).xmeas.comp (measurable_fst.prodMk (hwm.comp measurable_snd))))
  -- each state
  have hpt (ω : Ω n) : ENNReal.ofReal (near1 (grid T (X n ω) (r',l) - grid T (X n ω) (r,l) - riem G i N r r' (grid T (X n ω)))) ≤
      (∫⁻ τ in Ioc 0 T, ENNReal.ofReal |V n ω τ l - G i (τ,first (M i) (X n ω τ))|) +
        ∫⁻ τ in Ioc 0 T, (ENNReal.ofReal (ε/(4*T)) + ENNReal.ofReal K * ∑ j, ENNReal.ofReal |D ω τ j|) := by
    have hxm : Measurable (fun τ => X n ω τ) := (W n).xmeas.comp measurable_prodMk_left
    have hgm : Measurable (fun τ => G i (τ,first (M i) (row (walk N τ) (grid T (X n ω))))) := by
      have : Measurable (fun τ : ℝ => row (walk N τ) (grid T (X n ω))) :=
        (walk_meas N).comp (f := fun τ : ℝ => (grid T (X n ω),τ)) (measurable_const.prodMk measurable_id)
      exact hg.continuous.measurable.comp (measurable_id.prodMk ((first_cont _).measurable.comp this))
    have hgi : Integrable (fun τ => G i (τ,first (M i) (row (walk N τ) (grid T (X n ω))))) (volume.restrict (Ioc (r:ℝ) r')) :=
      Integrable.of_bound hgm.aestronglyMeasurable C (ae_of_all _ fun τ => hC _)
    have hsub : Ioc (r:ℝ) r' ⊆ Ioc 0 T := Ioc_subset_Ioc h0 hT
    obtain ⟨hv,hpath⟩ := (W n).path ω l
    have e₃ : grid T (X n ω) (r',l) - grid T (X n ω) (r,l) - riem G i N r r' (grid T (X n ω)) =
        ∫ τ in Ioc (r:ℝ) r', (V n ω τ l - G i (τ,first (M i) (row (walk N τ) (grid T (X n ω))))) := by
      rw [integral_sub (hv.mono_set hsub) hgi]
      simp only [grid,e₁,e₂]
      rw [hpath r r' h0 hr' hT]
      rfl
    refine (ENNReal.ofReal_le_ofReal (near1_abs _)).trans ?_
    rw [e₃]
    have h₂ := enorm_integral_le_lintegral_enorm (μ := volume.restrict (Ioc (r:ℝ) r')) (fun τ => V n ω τ l - G i (τ,first (M i) (row (walk N τ) (grid T (X n ω)))))
    simp only [Real.enorm_eq_ofReal_abs] at h₂
    refine h₂.trans ((lintegral_mono_set hsub).trans ?_)
    have hm₁ : Measurable (fun τ => ENNReal.ofReal |V n ω τ l - G i (τ,first (M i) (X n ω τ))|) :=
      (((measurable_pi_apply l).comp ((W n).vmeas.comp measurable_prodMk_left)).sub
        (hg.continuous.measurable.comp (measurable_id.prodMk ((first_cont _).measurable.comp hxm)))).abs.ennreal_ofReal
    rw [← lintegral_add_left hm₁]
    refine setLIntegral_mono' measurableSet_Ioc fun τ hτ => ?_
    have h₃ := hKb τ (first (M i) (X n ω τ)) (first (M i) (row (walk N τ) (grid T (X n ω))))
    have e₄ : ∑ j, |first (M i) (X n ω τ) j - first (M i) (row (walk N τ) (grid T (X n ω))) j| = ∑ j, |D ω τ j| := rfl
    rw [e₄] at h₃
    have h₄ := abs_sub_le (V n ω τ l) (G i (τ,first (M i) (X n ω τ))) (G i (τ,first (M i) (row (walk N τ) (grid T (X n ω)))))
    have hsum : 0 ≤ ∑ j, |D ω τ j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _,← ENNReal.ofReal_mul hK,← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (abs_nonneg _) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (h₄.trans (add_le_add le_rfl h₃))
  -- the mean
  have hmean (j : Fin (M i)) : (∫⁻ ω, (∫⁻ τ in Ioc 0 T, ENNReal.ofReal |D ω τ j|) ∂ρ n) ≤ ENNReal.ofReal (T*(w+η)) := by
    rw [lintegral_lintegral_swap (μ := ρ n) (ν := volume.restrict (Ioc 0 T)) (f := fun ω τ => ENNReal.ofReal |D ω τ j|) (hDm j).abs.ennreal_ofReal.aemeasurable]
    refine (setLIntegral_mono' measurableSet_Ioc (g := fun _ => ENNReal.ofReal (w+η)) fun τ hτ => ?_).trans ?_
    · have hτ' : τ ∈ Icc 0 T := ⟨hτ.1.le,hτ.2⟩
      simp only [D,hold_walk N hτ']
      refine ((W n).step (j:ℕ) (walk_nn N hτ'.1) (walk_le N τ) hτ'.2).trans ?_
      rw [ENNReal.ofReal_add hw.le hηp.le]
      exact add_le_add (h₁' j _ _ (walk_nn N hτ'.1) (walk_le N τ) hτ'.2 ((walk_near N τ).trans (hNj j))) le_rfl
    · rw [setLIntegral_const,Real.volume_Ioc,sub_zero,← ENNReal.ofReal_mul (by positivity),mul_comm]
  have hDmω (j) (ω : Ω n) : Measurable (fun τ => ENNReal.ofReal |D ω τ j|) := ((hDm j).comp measurable_prodMk_left).abs.ennreal_ofReal
  have hm₂ (j) : Measurable (fun ω => ∫⁻ τ in Ioc 0 T, ENNReal.ofReal |D ω τ j|) := (hDm j).abs.ennreal_ofReal.lintegral_prod_right'
  have hlast : (∫⁻ ω, (∫⁻ τ in Ioc 0 T, (ENNReal.ofReal (ε/(4*T)) + ENNReal.ofReal K * ∑ j, ENNReal.ofReal |D ω τ j|)) ∂ρ n) ≤
      ENNReal.ofReal (ε/4 + K*(M i*(T*(w+η)))) := by
    have e (ω : Ω n) : (∫⁻ τ in Ioc 0 T, (ENNReal.ofReal (ε/(4*T)) + ENNReal.ofReal K * ∑ j, ENNReal.ofReal |D ω τ j|)) =
        ENNReal.ofReal (ε/4) + ENNReal.ofReal K * ∑ j, ∫⁻ τ in Ioc 0 T, ENNReal.ofReal |D ω τ j| := by
      rw [lintegral_add_left measurable_const,setLIntegral_const,Real.volume_Ioc,sub_zero,← ENNReal.ofReal_mul (by positivity),
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_finsetSum _ fun j _ => hDmω j ω]
      congr 2
      field_simp
    simp only [e]
    rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_finsetSum _ fun j _ => hm₂ j,ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul hK]
    refine add_le_add le_rfl (mul_le_mul_right ((Finset.sum_le_sum fun j _ => hmean j).trans (le_of_eq ?_)) _)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
  refine real_of_lintegral (f := fun ω => near1 (grid T (X n ω) (r',l) - grid T (X n ω) (r,l) - riem G i N r r' (grid T (X n ω))))
    (hcont.measurable.comp (W n).grid_meas) (fun _ => near1_nn _) (fun _ => near1_le _) (by positivity) ?_
  have hm₀ : Measurable (fun ω => ∫⁻ τ in Ioc 0 T, ENNReal.ofReal |V n ω τ l - G i (τ,first (M i) (X n ω τ))|) := by
    have : Measurable (fun q : Ω n × ℝ => ENNReal.ofReal |V n q.1 q.2 l - G i (q.2,first (M i) (X n q.1 q.2))|) :=
      (((measurable_pi_apply l).comp (W n).vmeas).sub (hg.continuous.measurable.comp (measurable_snd.prodMk ((first_cont _).measurable.comp (W n).xmeas)))).abs.ennreal_ofReal
    exact this.lintegral_prod_right'
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left hm₀]
  refine (add_le_add (((W n).near i hni l hnl).trans (add_le_add h le_rfl)) hlast).trans ?_
  rw [← ENNReal.ofReal_add ha hηp.le,← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h₅ : K*(M i*(T*w)) ≤ ε/4 := by
    simp only [w]
    have hM0 : (0:ℝ) ≤ M i := Nat.cast_nonneg _
    have e : K*(M i*(T*(ε/(4*T*(K+1)*(M i+1))))) = ε/4 * ((K/(K+1))*((M i:ℝ)/(M i+1))) := by field_simp
    rw [e]
    have a₁ : K/(K+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have a₂ : (M i:ℝ)/(M i+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have a₃ : (K/(K+1))*((M i:ℝ)/(M i+1)) ≤ 1 := mul_le_one₀ a₁ (by positivity) a₂
    calc ε/4 * ((K/(K+1))*((M i:ℝ)/(M i+1))) ≤ ε/4*1 := mul_le_mul_of_nonneg_left a₃ (by positivity)
      _ = _ := mul_one _
  have h₆ : η*B ≤ δ := by
    have := (mul_le_mul_of_nonneg_right hn.le hB.le)
    rwa [div_mul_cancel₀ _ hB.ne'] at this
  have e : a + 1/((n:ℝ)+1) + (ε/4 + K*(M i*(T*(w+η)))) = a + ε/4 + K*(M i*(T*w)) + η*B := by
    simp only [η,B]; ring
  rw [e]
  linarith

end Kinetic.Super
end
