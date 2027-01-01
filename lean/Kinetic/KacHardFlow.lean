module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacFlow2
public import Kinetic.KacWeakFlux
public import Kinetic.KacMargBase
public import Kinetic.RateProof

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac.Hard
open Flow

variable {n : ℕ} {γ : ℝ} {b : ℝ → ℝ}

/-- An angular function between two positive constants is bounded on the closed interval too. -/
theorem side_top (hb : TwoSided b) : ∃ A, 1 ≤ A ∧ ∀ θ ∈ Icc 0 Real.pi, max 0 (b θ) ≤ A := by
  obtain ⟨_,c,_,C,hC,h⟩ := hb
  refine ⟨max 1 (max C (max (b 0) (b Real.pi))),le_max_left _ _,fun θ hθ => ?_⟩
  refine max_le (zero_le_one.trans (le_max_left _ _)) ?_
  refine le_trans ?_ (le_max_right _ _)
  rcases hθ.1.eq_or_lt with h₀|h₀
  · rw [← h₀]
    exact (le_max_left _ _).trans (le_max_right _ _)
  rcases hθ.2.eq_or_lt with h₁|h₁
  · rw [h₁]
    exact (le_max_right _ _).trans (le_max_right _ _)
  · exact (h θ ⟨h₀,h₁⟩).2.trans (le_max_left _ _)

theorem angle_mem (k : Vel) (σ : Direction) : angle k σ ∈ Icc 0 Real.pi :=
  ⟨Real.arccos_nonneg _,Real.arccos_le_pi _⟩

/-- The power of a length grows at most like its square. -/
theorem power_square (h0 : 0 ≤ γ) (h1 : γ ≤ 1) {x : ℝ} (hx : 0 ≤ x) : x^γ ≤ 1 + x^2 := by
  rcases le_total x 1 with h|h
  · have := Real.rpow_le_one hx h h0
    nlinarith [sq_nonneg x]
  · have h₁ : x^γ ≤ x^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le h h1
    rw [Real.rpow_one] at h₁
    nlinarith

/-- One on the states with bounded energy. -/
def cool (R : ℝ) (V : State (n+2)) : ℝ := if (∑ i, ‖V i‖^2) ≤ R then 1 else 0

theorem cool_inv (R : ℝ) {V W : State (n+2)} (h : inv V = inv W) : cool R V = cool R W := by
  have : (∑ i, ‖V i‖^2) = ∑ i, ‖W i‖^2 := congrArg Prod.snd h
  simp only [cool,this]

theorem cool_meas (R : ℝ) : Measurable (cool R : State (n+2) → ℝ) :=
  Measurable.ite (measurableSet_le (by fun_prop) measurable_const) measurable_const measurable_const

theorem cool_nn (R : ℝ) (V : State (n+2)) : 0 ≤ cool R V := by unfold cool; split_ifs <;> norm_num
theorem cool_le (R : ℝ) (V : State (n+2)) : cool R V ≤ 1 := by unfold cool; split_ifs <;> norm_num
theorem cool_abs (R : ℝ) (V : State (n+2)) : |cool R V| ≤ 1 := by
  rw [abs_of_nonneg (cool_nn R V)]
  exact cool_le R V

theorem cool_jump (R : ℝ) {i j : Fin (n+2)} (h : i ≠ j) (V : State (n+2)) (σ : Direction) :
    cool R (jumpState i j V σ) = cool R V := by
  have := particle_jump_inv i j h V σ
  exact cool_inv R (Prod.ext this.1 this.2)

theorem cool_after (R : ℝ) (q : Collision × State n) : after (cool R) q = before (cool R) q :=
  cool_inv R (inv_after q)

theorem cool_limit (V : State (n+2)) {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) :
    ∀ᶠ k in atTop, cool (R k) V = 1 := by
  filter_upwards [hR.eventually_ge_atTop (∑ i, ‖V i‖^2)] with k hk
  exact if_pos hk

/-- The level of the cut-off with which a state of bounded energy is not cut. -/
theorem cool_rate (h0 : 0 ≤ γ) (h1 : γ ≤ 1) {A : ℝ} (hA : ∀ θ ∈ Icc 0 Real.pi, max 0 (b θ) ≤ A) {R r : ℝ}
    (hr : 1 + 2*R ≤ r) (hr' : A ≤ r) {V : State (n+2)} (hV : cool R V ≠ 0) {i j : Fin (n+2)} (hij : i ≠ j)
    (σ : Direction) : cutoff γ b (ENNReal.ofReal r) (V i - V j) σ = power γ b (V i - V j) σ := by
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
  have hr0 : 0 ≤ r := (le_trans (le_max_left _ _) (hA 0 ⟨le_rfl,Real.pi_pos.le⟩)).trans hr'
  rw [cutoff,if_neg ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hr0,min_eq_left h₃,
    min_eq_left ((hA _ (angle_mem _ _)).trans hr')]
  rfl

/-- The part of a state with bounded energy moves with the bounded rate. -/
theorem cool_generator (h0 : 0 ≤ γ) (h1 : γ ≤ 1) {A : ℝ} (hA : ∀ θ ∈ Icc 0 Real.pi, max 0 (b θ) ≤ A) {R r : ℝ}
    (hr : 1 + 2*R ≤ r) (hr' : A ≤ r) (Q : Law (n+2)) (a : ℝ) (V : State (n+2)) :
    generator (cutoff γ b (ENNReal.ofReal r)) (fun V => a * (cool R V * Q V)) V =
      a * cool R V * generator (power γ b) Q V := by
  have hpt {i j : Fin (n+2)} (hij : i ≠ j) (σ : Direction) :
      cutoff γ b (ENNReal.ofReal r) (V i - V j) σ * (a * (cool R (jumpState i j V σ) * Q (jumpState i j V σ)) -
        a * (cool R V * Q V)) = a * cool R V * (power γ b (V i - V j) σ * (Q (jumpState i j V σ) - Q V)) := by
    rw [cool_jump R hij]
    by_cases hV : cool R V = 0
    · simp [hV]
    · rw [cool_rate h0 h1 hA hr hr' hV hij]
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
theorem steady_master (hb : Measurable b) {r : ℝ≥0∞} (u : Vel) {θ : ℝ} (hθ : 0 < θ) :
    MasterAt (cutoff γ b r) (fun _ : ℝ => tensor (maxwellian 1 u θ) (n+2)) := by
  let G : Law (n+2) := tensor (maxwellian 1 u θ) (n+2)
  have hGm : Measurable G := tensor_meas (maxwellian_meas 1 u θ) (n+2)
  have hGi {V W : State (n+2)} (h : inv V = inv W) : G V = G W := by simp only [G,tensor_inv,h]
  have hj {i j : Fin (n+2)} (h : i ≠ j) (V : State (n+2)) (σ : Direction) : G (jumpState i j V σ) = G V := by
    have := particle_jump_inv i j h V σ
    exact hGi (Prod.ext this.1 this.2)
  obtain ⟨hg,hm,_⟩ := maxwell_state u hθ
  have h₁ := Marg.tensor_one hg.1 hg.2.1 hg.2.2.1 hm (n+2)
  have hgen (V : State (n+2)) : generator (cutoff γ b r) G V = 0 := by
    unfold generator
    rw [Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_,zero_div]
    split_ifs with hij
    · simp only [hj hij.ne,sub_self,mul_zero,integral_zero]
    · rfl
  refine ⟨hGm.comp measurable_snd,fun t _ => ⟨⟨hGm,fun V => (tensor_pos hθ V).le,h₁.1,h₁.2.1,
    fun π => ae_of_all _ fun V => hGi (inv_perm π V)⟩,ae_of_all _ fun V => ae_of_all _ fun s i j hij => ?_,
    ae_of_all _ fun V => ⟨?_,?_⟩⟩⟩
  · have : (fun σ => cutoff γ b r (V i - V j) σ * (G (jumpState i j V σ) - G V)) = fun _ => 0 := by
      funext σ
      rw [hj hij.ne,sub_self,mul_zero]
    change Integrable (fun σ => cutoff γ b r (V i - V j) σ * (G (jumpState i j V σ) - G V)) sphereLaw
    rw [this]
    exact integrable_zero _ _ _
  · have : (fun _ : ℝ => generator (cutoff γ b r) G V) = fun _ => 0 := funext fun _ => hgen V
    change IntegrableOn (fun _ : ℝ => generator (cutoff γ b r) G V) _
    rw [this]
    exact integrableOn_zero
  · change G V - G V = ∫ _ in Ioc 0 t, generator (cutoff γ b r) G V
    simp only [hgen,integral_zero,sub_self]

section herd
variable {P : ℝ → Law (n+2)} {A : ℝ}

/-- The mass of the states with bounded energy is constant. -/
theorem cool_mass (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (hb : Measurable b) (hA : ∀ θ ∈ Icc 0 Real.pi, max 0 (b θ) ≤ A)
    (h : MasterAt (power γ b) P) (R : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ V, cool R V * P t V) = ∫ V, cool R V * P 0 V := by
  obtain ⟨r,hr₁,hr₂⟩ : ∃ r : ℝ, 1 + 2*R ≤ r ∧ A ≤ r := ⟨max (1+2*R) A,le_max_left _ _,le_max_right _ _⟩
  obtain ⟨B,hBe⟩ : ∃ B : Kernel, B = cutoff γ b (ENNReal.ofReal r) := ⟨_,rfl⟩
  have hB : Mild B := hBe ▸ mild_cutoff hb ENNReal.ofReal_lt_top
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
    have h₁ := cool_generator h0 h1 hA hr₁ hr₂ (P s) 1 V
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
theorem cool_systems (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (hb : Measurable b) (hA : ∀ θ ∈ Icc 0 Real.pi, max 0 (b θ) ≤ A)
    (h : MasterAt (power γ b) P) : ∃ (U : ℕ → ℝ → Law (n+2)) (a : ℕ → ℝ),
      (∀ k, MasterAt (cutoff γ b (ENNReal.ofReal (lev k))) (U k)) ∧ Tendsto a atTop (𝓝 1) ∧
      ∀ᶠ k in atTop, 0 ≤ a k ∧ a k ≤ 2 ∧ (∀ t V, U k t V = a k * (cool (k/2) V * P t V)) ∧
        1 + 2*((k:ℝ)/2) ≤ lev k ∧ A ≤ lev k := by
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
  have hev : ∀ᶠ k in atTop, 1/2 ≤ m k ∧ A ≤ lev k :=
    (hml.eventually (Ici_mem_nhds (by norm_num : (1/2:ℝ) < 1))).and (lev_limit.eventually_ge_atTop A)
  obtain ⟨K,hK⟩ := eventually_atTop.mp hev
  classical
  refine ⟨fun k => if K ≤ k then fun t V => (m k)⁻¹ * (cool (R k) V * P t V) else
    fun _ => tensor (maxwellian 1 0 1) (n+2),fun k => (m k)⁻¹,fun k => ?_,?_,?_⟩
  · by_cases hk : K ≤ k
    · simp only [if_pos hk]
      obtain ⟨hm,hAk⟩ := hK k hk
      have hm0 : 0 < m k := by linarith
      have hlev : 1 + 2*(R k) ≤ lev k := by simp only [R,lev]; linarith
      let F (t : ℝ) : Law (n+2) := fun V => (m k)⁻¹ * (cool (R k) V * P t V)
      have hgen (s : ℝ) (V : State (n+2)) : generator (cutoff γ b (ENNReal.ofReal (lev k))) (F s) V =
          (m k)⁻¹ * cool (R k) V * generator (power γ b) (P s) V := cool_generator h0 h1 hA hlev hAk (P s) _ V
      refine ⟨measurable_const.mul (((cool_meas _).comp measurable_snd).mul h.1),fun t ht => ⟨⟨?_,fun V => ?_,?_,?_,fun π => ?_⟩,?_,?_⟩⟩
      · exact measurable_const.mul ((cool_meas _).mul (hS t ht).1)
      · exact mul_nonneg (inv_nonneg.mpr hm0.le) (mul_nonneg (cool_nn _ V) ((hS t ht).2.1 V))
      · exact ((hS t ht).2.2.1.bdd_mul (c := 1) (cool_meas _).aestronglyMeasurable (ae_of_all _ (cool_abs _))).const_mul _
      · rw [integral_const_mul,cool_mass h0 h1 hb hA h (R k) ht]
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
        · rw [cool_rate h0 h1 hA hlev hAk hV0 hij.ne]
          ring
      · filter_upwards [(h.2 t ht).2.2] with V hV
        change IntegrableOn (fun s => generator (cutoff γ b (ENNReal.ofReal (lev k))) (F s) V) _ ∧ F t V - F 0 V =
          ∫ s in Ioc 0 t, generator (cutoff γ b (ENNReal.ofReal (lev k))) (F s) V
        simp only [hgen]
        refine ⟨hV.1.const_mul _,?_⟩
        rw [integral_const_mul,← hV.2]
        simp only [F]
        ring
    · simp only [if_neg hk]
      exact steady_master hb 0 one_pos
  · have := hml.inv₀ one_ne_zero
    rwa [inv_one] at this
  · filter_upwards [eventually_ge_atTop K] with k hk
    obtain ⟨hm,hAk⟩ := hK k hk
    refine ⟨inv_nonneg.mpr (by linarith),?_,fun t V => by simp only [if_pos hk]; rfl,by simp only [lev]; linarith,hAk⟩
    exact (inv_anti₀ (by norm_num) hm).trans (by norm_num)

theorem cool_close {U : ℕ → ℝ → Law (n+2)} {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 1)) {t : ℝ} (hS : SymmetricProb (P t))
    (hU : ∀ᶠ k in atTop, 0 ≤ a k ∧ a k ≤ 2 ∧ (∀ t V, U k t V = a k * (cool ((k:ℝ)/2) V * P t V)) ∧
      1 + 2*((k:ℝ)/2) ≤ lev k ∧ A ≤ lev k) :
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
theorem herd_hard (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (hb : TwoSided b) (h : MasterAt (power γ b) P) {u : Vel} {θ : ℝ}
    (hθ : 0 < θ) : Herd (power γ b) (maxwellian 1 u θ) P := by
  obtain ⟨A,_,hA⟩ := side_top hb
  obtain ⟨U,a,hUm,ha,hUe⟩ := cool_systems h0 h1 hb.1 hA h
  have hS (s : ℝ) (hs : 0 ≤ s) := (h.2 s hs).1
  have hcl (t : ℝ) (ht : 0 ≤ t) := cool_close ha (hS t ht) hUe
  have hpm : Measurable (Function.uncurry (power γ b)) := by
    have := cutoff_meas (γ := γ) hb.1 ⊤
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
        have h₁ := same_of_master (mild_cutoff hb.1 ENNReal.ofReal_lt_top) (hUm k)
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
      cut_passage hb.1 hθ hUm h.1 hS hcl m hs hst

end herd

end Kinetic.Kac.Hard
end
