module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.NoCutCore
public import Kinetic.KacFlow

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Kinetic.Kac Kinetic.Weak
open scoped ENNReal Topology NNReal
namespace Kinetic.NoCut

variable {n m : ℕ} {γ κ E : ℝ} {b : ℝ → ℝ} {φ : Fin m → Density}

/-! ### The states with a bounded energy per particle -/

theorem calm_meas (n : ℕ) (E : ℝ) : MeasurableSet (calmSet n E) := measurableSet_le energy_meas measurable_const

theorem calm_after (E : ℝ) (q : Collision × State n) :
    join (q.1.1.1, ‖q.1.1.2‖ • q.1.2.val) q.2 ∈ calmSet n E ↔ join q.1.1 q.2 ∈ calmSet n E := by
  have h := congrArg Prod.snd (Flow.inv_after q)
  change (∑ i, ‖join (q.1.1.1, ‖q.1.1.2‖ • q.1.2.val) q.2 i‖^2) = ∑ i, ‖join q.1.1 q.2 i‖^2 at h
  simp only [calmSet,mem_setOf_eq,h]

/-- The indicator of these states. -/
def gate (E : ℝ) (V : State (n+2)) : ℝ := (calmSet n E).indicator (fun _ => 1) V

theorem gate_nn (E : ℝ) (V : State (n+2)) : 0 ≤ gate E V := indicator_nonneg (fun _ _ => zero_le_one) V
theorem gate_le (E : ℝ) (V : State (n+2)) : gate E V ≤ 1 := by
  unfold gate
  by_cases h : V ∈ calmSet n E
  · rw [indicator_of_mem h]
  · rw [indicator_of_notMem h]
    exact zero_le_one
theorem gate_meas (E : ℝ) : Measurable (gate E : State (n+2) → ℝ) := measurable_const.indicator (calm_meas n E)

theorem gate_after (E : ℝ) (q : Collision × State n) :
    gate E (join (q.1.1.1, ‖q.1.1.2‖ • q.1.2.val) q.2) = gate E (join q.1.1 q.2) := by
  unfold gate
  by_cases h : join q.1.1 q.2 ∈ calmSet n E
  · rw [indicator_of_mem h,indicator_of_mem ((calm_after E q).mpr h)]
  · rw [indicator_of_notMem h,indicator_of_notMem (fun h' => h ((calm_after E q).mp h'))]

theorem gate_perm (E : ℝ) (π : Equiv.Perm (Fin (n+2))) (V : State (n+2)) : gate E (V ∘ π) = gate E V := by
  have h : (∑ i, ‖(V ∘ π) i‖^2) = ∑ i, ‖V i‖^2 := Equiv.sum_comp π fun i => ‖V i‖^2
  have hm : V ∘ π ∈ calmSet n E ↔ V ∈ calmSet n E := by simp only [calmSet,mem_setOf_eq,h]
  unfold gate
  by_cases hV : V ∈ calmSet n E
  · rw [indicator_of_mem hV,indicator_of_mem (hm.mpr hV)]
  · rw [indicator_of_notMem hV,indicator_of_notMem (fun h' => hV (hm.mp h'))]

/-- A state law restricted to these states. -/
def cage (E : ℝ) (Q : Law (n+2)) : Law (n+2) := fun V => gate E V * Q V

theorem cage_meas {Q : Law (n+2)} (hQ : Measurable Q) (E : ℝ) : Measurable (cage E Q) := (gate_meas E).mul hQ
theorem cage_nn {Q : Law (n+2)} (h0 : ∀ V, 0 ≤ Q V) (E : ℝ) (V) : 0 ≤ cage E Q V := mul_nonneg (gate_nn E V) (h0 V)
theorem cage_le {Q : Law (n+2)} (h0 : ∀ V, 0 ≤ Q V) (E : ℝ) (V) : cage E Q V ≤ Q V :=
  mul_le_of_le_one_left (h0 V) (gate_le E V)

theorem before_cage (E : ℝ) (Q : Law (n+2)) (q : Collision × State n) :
    before (cage E Q) q = gate E (join q.1.1 q.2) * before Q q := rfl

theorem after_cage (E : ℝ) (Q : Law (n+2)) (q : Collision × State n) :
    after (cage E Q) q = gate E (join q.1.1 q.2) * after Q q := by
  change gate E (join (q.1.1.1, ‖q.1.1.2‖ • q.1.2.val) q.2) * after Q q = _
  rw [gate_after]

/-- The integral over a set of states. -/
theorem cage_lintegral {Q : Law (n+2)} (hQ : Measurable Q) (E : ℝ) {F : State (n+2) → ℝ≥0∞}
    (hF : Measurable F) : (∫⁻ V, F V ∂lawOf (cage E Q)) = ∫⁻ V in calmSet n E, F V ∂lawOf Q := by
  rw [← lintegral_indicator (calm_meas n E)]
  unfold lawOf
  rw [lintegral_withDensity_eq_lintegral_mul _ (cage_meas hQ E).ennreal_ofReal hF,
    lintegral_withDensity_eq_lintegral_mul _ hQ.ennreal_ofReal (hF.indicator (calm_meas n E))]
  refine lintegral_congr fun V => ?_
  simp only [Pi.mul_apply,cage,gate]
  by_cases h : V ∈ calmSet n E
  · rw [indicator_of_mem h,indicator_of_mem h,one_mul]
  · rw [indicator_of_notMem h,indicator_of_notMem h]
    simp

/-! ### Weights of the pairs -/

/-- The mean of a function of the first pair. -/
def weigh (F : Pair → ℝ≥0∞) (H : Law (n+2)) : ℝ≥0∞ :=
  ∫⁻ x : Pair × State n, F x.1 * ENNReal.ofReal (H (join x.1 x.2)) ∂(volume : Measure Pair).prod volume

theorem weigh_mono {F G : Pair → ℝ≥0∞} (h : ∀ p, F p ≤ G p) (H : Law (n+2)) : weigh F H ≤ weigh G H :=
  lintegral_mono fun x => mul_le_mul_of_nonneg_right (h x.1) (by positivity)

theorem weigh_add {F G : Pair → ℝ≥0∞} (hF : Measurable F) {H : Law (n+2)} (hH : Measurable H) :
    weigh (fun p => F p + G p) H = weigh F H + weigh G H := by
  have hm : Measurable (fun x : Pair × State n => F x.1 * ENNReal.ofReal (H (join x.1 x.2))) :=
    (hF.comp measurable_fst).mul (density_meas hH)
  refine Eq.trans (lintegral_congr fun x => ?_) (lintegral_add_left hm fun x : Pair × State n =>
    G x.1 * ENNReal.ofReal (H (join x.1 x.2)))
  rw [add_mul]

theorem weigh_mul {c : ℝ≥0∞} (hc : c ≠ ⊤) (F : Pair → ℝ≥0∞) (H : Law (n+2)) :
    weigh (fun p => c * F p) H = c * weigh F H := by
  unfold weigh
  rw [← lintegral_const_mul' _ _ hc]
  exact lintegral_congr fun x => mul_assoc _ _ _

theorem weigh_law {F : Pair → ℝ≥0∞} (hF : Measurable F) {H : Law (n+2)} (hH : Measurable H) :
    weigh F H = ∫⁻ V, F (duo (V 0) (V 1)) ∂lawOf H := (pair_join hH hF).symm

/-- The mass below the restriction is at most one. -/
theorem weigh_const {Q : Law (n+2)} (hQ : SymmetricProb Q) (E : ℝ) (c : ℝ≥0∞) :
    weigh (fun _ => c) (cage E Q) ≤ c := by
  unfold weigh
  rw [lintegral_const_mul _ (density_meas (cage_meas hQ.1 E))]
  refine (mul_le_mul_of_nonneg_left (?_ : _ ≤ (1:ℝ≥0∞)) (by positivity)).trans_eq (mul_one c)
  rw [← pair_total hQ]
  exact lintegral_mono fun x => ENNReal.ofReal_le_ofReal (cage_le hQ.2.1 E _)

/-! ### The angular weight of a set of collisions -/

/-- The mean over the directions, for all tests together. -/
def burden (γ : ℝ) (b : ℝ → ℝ) (φ : Fin m → Density) (S : Set Collision) (p : Pair) : ℝ≥0∞ :=
  ∫⁻ σ, ENNReal.ofReal (S.indicator (fun _ => 1) (p,σ) * ∑ i, Transport.scaledJump γ b (φ i) (p,σ)) ∂sphereLaw

theorem burden_meas (hb : Measurable b) (hφ : ∀ i, IsTest (φ i)) {S : Set Collision} (hS : MeasurableSet S) :
    Measurable (burden γ b φ S) := by
  haveI := sphere_prob
  exact Measurable.lintegral_prod_right' (ν := sphereLaw) (((measurable_const.indicator hS).mul
    (Finset.measurable_sum _ fun i _ => Transport.scaled_meas hb (hφ i) γ)).ennreal_ofReal)

theorem min_rpow {x : ℝ} (hx : 0 ≤ x) (h0 : 0 ≤ κ) (h2 : κ ≤ 2) : min 1 (x^2) ≤ x^κ := by
  rcases le_total x 1 with h | h
  · refine (min_le_right _ _).trans ?_
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge' hx h h0 h2
  · exact (min_le_left _ _).trans (Real.one_le_rpow h h0)

/-- The jumps of finitely many tests, with a power of the angle between zero and two. -/
theorem jumps_power (hφ : ∀ i, IsTest (φ i)) (h0 : 0 ≤ κ) (h2 : κ ≤ 2) : ∃ K, 0 ≤ K ∧ ∀ z : Collision,
    (∑ i, (jump (φ i) z)^2) ≤ K * (impact z * ‖z.1.2‖)^κ := by
  obtain ⟨M,hM,hMb⟩ := tests_bound hφ
  choose D hD hDd _ using fun i => compact_test_bound (hφ i)
  refine ⟨∑ i, ((4*M)^2 + (D i)^2),Finset.sum_nonneg fun i _ => by positivity,fun z => ?_⟩
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have hx : 0 ≤ impact z * ‖z.1.2‖ := mul_nonneg (Real.arccos_nonneg _) (norm_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (min_rpow hx h0 h2) (by positivity))
  have h₁ : (jump (φ i) z)^2 ≤ (4*M)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Kac.jump_bound (hMb i) z) 2
  have h₂ : (jump (φ i) z)^2 ≤ (D i)^2 * (impact z * ‖z.1.2‖)^2 := by
    rw [← sq_abs,← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (Transport.first_jump (hφ i) (hD i) (hDd i) z) 2
  rcases min_choice 1 ((impact z * ‖z.1.2‖)^2) with h | h
  · rw [h,mul_one]
    nlinarith [sq_nonneg (D i)]
  · rw [h,add_mul]
    exact h₂.trans (le_add_of_nonneg_left (by positivity))

/-- The angular weight grows at most like a power of the relative velocity. -/
theorem burden_le (hb : Measurable b) (hγ : 0 ≤ γ) (hφ : ∀ i, IsTest (φ i)) (h0 : 0 ≤ κ) (h2 : κ ≤ 2)
    (hκ : angularMoment b κ < ⊤) : ∃ K, 0 ≤ K ∧ ∀ (S : Set Collision) (p : Pair),
      burden γ b φ S p ≤ ENNReal.ofReal (K * ‖p.2‖^(γ+κ)) := by
  haveI := sphere_prob
  obtain ⟨K,hK,h⟩ := jumps_power hφ h0 h2
  refine ⟨K * (angularMoment b κ).toReal,by positivity,fun S p => ?_⟩
  have hsum (z : Collision) : (∑ i, Transport.scaledJump γ b (φ i) z) =
      rateAt (power γ b) z * ∑ i, (jump (φ i) z)^2 := by
    rw [Finset.mul_sum]
    rfl
  have hind (z : Collision) : S.indicator (fun _ => (1:ℝ)) z * ∑ i, Transport.scaledJump γ b (φ i) z ≤
      rateAt (power γ b) z * ∑ i, (jump (φ i) z)^2 := by
    rw [hsum]
    refine mul_le_of_le_one_left (mul_nonneg (rate_nonneg _ _ _) (Finset.sum_nonneg fun i _ => sq_nonneg _)) ?_
    exact (le_abs_self _).trans (Weak.ind_bound S z)
  by_cases hp : p.2 = 0
  · refine le_trans (le_of_eq ?_) bot_le
    refine (lintegral_congr fun σ => ?_).trans lintegral_zero
    have hz : (∑ i, (jump (φ i) (p,σ))^2) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have : jump (φ i) (p,σ) = 0 := by simp [jump,hp]
      rw [this]
      norm_num
    rw [ENNReal.ofReal_eq_zero]
    refine (hind _).trans ?_
    rw [hz,mul_zero]
  have hk : 0 < ‖p.2‖ := norm_pos_iff.mpr hp
  let g (θ : ℝ) : ℝ := max 0 (b θ) * |θ|^κ
  have hgm : Measurable g := (measurable_const.max hb).mul (by fun_prop)
  have hg0 (θ) : 0 ≤ g θ := mul_nonneg (le_max_left _ _) (Real.rpow_nonneg (abs_nonneg _) _)
  have hle (σ : Direction) : S.indicator (fun _ => (1:ℝ)) (p,σ) * ∑ i, Transport.scaledJump γ b (φ i) (p,σ) ≤
      (K * ‖p.2‖^(γ+κ)) * g (angle p.2 σ) := by
    have hi : 0 ≤ impact (p,σ) := Real.arccos_nonneg _
    refine (hind _).trans ((mul_le_mul_of_nonneg_left (h (p,σ)) (rate_nonneg _ _ _)).trans (le_of_eq ?_))
    change ‖p.2‖^γ * max 0 (b (impact (p,σ))) * (K * (impact (p,σ) * ‖p.2‖)^κ) =
      (K * ‖p.2‖^(γ+κ)) * (max 0 (b (impact (p,σ))) * |impact (p,σ)|^κ)
    rw [Real.mul_rpow hi hk.le,Real.rpow_add hk,abs_of_nonneg hi]
    ring
  have hc : 0 ≤ K * ‖p.2‖^(γ+κ) := mul_nonneg hK (Real.rpow_nonneg hk.le _)
  have h₁ : burden γ b φ S p ≤ ENNReal.ofReal (K * ‖p.2‖^(γ+κ)) * ∫⁻ σ, ENNReal.ofReal (g (angle p.2 σ)) ∂sphereLaw := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun σ => ?_
    dsimp only
    rw [← ENNReal.ofReal_mul hc]
    exact ENNReal.ofReal_le_ofReal (hle σ)
  have h₂ : (∫⁻ σ, ENNReal.ofReal (g (angle p.2 σ)) ∂sphereLaw) ≤ angularMoment b κ := by
    rw [Graze.sphere_angle hgm hg0 hp]
    refine setLIntegral_mono' measurableSet_Ioo fun θ hθ => ENNReal.ofReal_le_ofReal_iff'.mpr ?_
    have hs : 0 ≤ Real.sin θ := (Real.sin_pos_of_mem_Ioo hθ).le
    simp only [g,abs_of_pos hθ.1]
    rcases le_total 0 (b θ) with h' | h'
    · rw [max_eq_right h']
      exact Or.inl le_rfl
    · rw [max_eq_left h']
      right
      simp
  refine h₁.trans ((mul_le_mul_of_nonneg_left h₂ (by positivity)).trans (le_of_eq ?_))
  rw [← ENNReal.ofReal_toReal hκ.ne,← ENNReal.ofReal_mul hc,ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  congr 1
  ring

/-- The weight of the collisions with a high rate tends to zero for each pair. -/
theorem burden_vanish (hb : Measurable b) (hγ : 0 ≤ γ) (hφ : ∀ i, IsTest (φ i)) (h0 : 0 ≤ κ) (h2 : κ ≤ 2)
    (hκ : angularMoment b κ < ⊤) (p : Pair) :
    Tendsto (fun M : ℕ => burden γ b φ (lull γ b M)ᶜ p) atTop (𝓝 0) := by
  obtain ⟨K,hK,h⟩ := burden_le hb hγ hφ h0 h2 hκ
  have hm : Measurable (fun z => ∑ i, Transport.scaledJump γ b (φ i) z) :=
    Finset.measurable_sum _ fun i _ => Transport.scaled_meas hb (hφ i) γ
  have hn (z) : 0 ≤ ∑ i, Transport.scaledJump γ b (φ i) z := Finset.sum_nonneg fun i _ => Transport.scaled_nn _ _ _ _
  have := tendsto_lintegral_of_dominated_convergence (μ := sphereLaw)
    (F := fun (M : ℕ) σ => ENNReal.ofReal (((lull γ b M)ᶜ).indicator (fun _ => (1:ℝ)) (p,σ) *
      ∑ i, Transport.scaledJump γ b (φ i) (p,σ))) (f := fun _ => 0)
    (fun σ => ENNReal.ofReal ((univ : Set Collision).indicator (fun _ => (1:ℝ)) (p,σ) *
      ∑ i, Transport.scaledJump γ b (φ i) (p,σ)))
    (fun M => (((measurable_const.indicator (lull_meas hb M).compl).mul hm).comp measurable_prodMk_left).ennreal_ofReal)
    (fun M => ae_of_all _ fun σ => ENNReal.ofReal_le_ofReal ?_)
    ((h univ p).trans_lt ENNReal.ofReal_lt_top).ne (ae_of_all _ fun σ => ?_)
  · rw [lintegral_zero] at this
    exact this
  · rw [indicator_univ]
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (Weak.ind_bound _ _)) (hn _)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [calm_eventually γ b (p,σ)] with M hM
    have hx : (p,σ) ∉ (lull γ b M)ᶜ := fun h => h hM
    rw [indicator_of_notMem hx,zero_mul,ENNReal.ofReal_zero]

end Kinetic.NoCut
end
