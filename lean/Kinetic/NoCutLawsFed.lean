module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.NoCutLawsBase

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Kinetic.Kac Kinetic.Weak
open scoped ENNReal Topology NNReal
namespace Kinetic.NoCut

variable {n : ℕ} {γ κ q β E c : ℝ} {b : ℝ → ℝ} {Γ : ℝ → ℝ}

/-- The exponents: one power of the angle for the weak singularity, one moment above the critical one,
and the growth of the critical moment at the time zero. -/
structure Menu (γ : ℝ) (b : ℝ → ℝ) (κ q β : ℝ) : Prop where
  k0 : 0 ≤ κ
  k2 : κ ≤ 2
  fin : angularMoment b κ < ⊤
  gap : γ + κ < q
  b0 : 0 ≤ β
  b1 : β < 1

/-- The two moments of the restricted states of one system. -/
def Fed (γ κ q β E c : ℝ) (Γ : ℝ → ℝ) (P : ℝ → Law (n+2)) : Prop := ∀ τ > 0,
  weigh (fun p => ENNReal.ofReal (‖p.2‖^(γ+κ))) (cage E (P τ)) ≤ ENNReal.ofReal (c*(1+τ^(-β))) ∧
  weigh (fun p => ENNReal.ofReal (‖p.2‖^q)) (cage E (P τ)) ≤ ENNReal.ofReal (Γ τ)

/-- All systems with a high cut-off have these moments. -/
def Feeds (γ : ℝ) (b : ℝ → ℝ) (κ q β E c : ℝ) (Γ : ℝ → ℝ) (r₀ : ℝ) : Prop :=
  ∀ (n : ℕ) (ρ : ℝ≥0∞) (P : ℝ → Law (n+2)), ρ ≠ ⊤ → 0 < ρ → ENNReal.ofReal r₀ ≤ ρ →
    (∀ τ, 0 ≤ τ → SymmetricProb (P τ)) → MasterAt (hardCut γ b ρ) P → Fed γ κ q β E c Γ P

theorem sum_power {p : ℝ} (hp : 0 ≤ p) (v w : Vel) : ‖v-w‖^p ≤ 2^p * (‖v‖^p + ‖w‖^p) := by
  have h₁ : ‖v-w‖ ≤ 2 * max ‖v‖ ‖w‖ := (norm_sub_le v w).trans (by
    linarith [le_max_left ‖v‖ ‖w‖,le_max_right ‖v‖ ‖w‖])
  have h₂ : 0 ≤ max ‖v‖ ‖w‖ := (norm_nonneg v).trans (le_max_left _ _)
  refine (Real.rpow_le_rpow (norm_nonneg _) h₁ hp).trans ?_
  rw [Real.mul_rpow (by norm_num) h₂]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hv := Real.rpow_nonneg (norm_nonneg v) p
  have hw := Real.rpow_nonneg (norm_nonneg w) p
  rcases max_choice ‖v‖ ‖w‖ with h | h
  · rw [h]; linarith
  · rw [h]; linarith

/-- Each particle has the same moment on the restricted set. -/
theorem laws_calm_one {Q : Law (n+2)} (hQ : SymmetricProb Q) (E : ℝ) (i : Fin (n+2)) {F : Vel → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ V in calmSet n E, F (V i) ∂lawOf Q) = ∫⁻ V in calmSet n E, F (V 0) ∂lawOf Q := by
  rw [← lintegral_indicator (calm_meas n E),← lintegral_indicator (calm_meas n E)]
  let π := Equiv.swap (0 : Fin (n+2)) i
  have h := perm_law hQ π (F := (calmSet n E).indicator fun V => F (V 0))
    ((hF.comp (measurable_pi_apply 0)).indicator (calm_meas n E))
  rw [← h]
  refine lintegral_congr fun V => ?_
  have hs : (∑ j, ‖(V ∘ π) j‖^2) = ∑ j, ‖V j‖^2 := Equiv.sum_comp π fun j => ‖V j‖^2
  have hm : V ∘ π ∈ calmSet n E ↔ V ∈ calmSet n E := by simp only [calmSet,mem_setOf_eq,hs]
  have he : (V ∘ π) 0 = V i := by simp [π]
  by_cases hV : V ∈ calmSet n E
  · rw [indicator_of_mem hV,indicator_of_mem (hm.mpr hV),he]
  · rw [indicator_of_notMem hV,indicator_of_notMem (fun h' => hV (hm.mp h'))]

/-- The moments of the relative velocity from the ones of a particle. -/
theorem weigh_power {Q : Law (n+2)} (hQ : SymmetricProb Q) (E : ℝ) {p : ℝ} (hp : 0 ≤ p) :
    weigh (fun x => ENNReal.ofReal (‖x.2‖^p)) (cage E Q) ≤
      ENNReal.ofReal (2*2^p) * ∫⁻ V in calmSet n E, ENNReal.ofReal (‖V 0‖^p) ∂lawOf Q := by
  have hm : Measurable (fun x : Pair => ENNReal.ofReal (‖x.2‖^p)) := by fun_prop
  have hv : Measurable (fun v : Vel => ENNReal.ofReal (‖v‖^p)) := by fun_prop
  have hr := cage_lintegral hQ.1 E (F := fun V : State (n+2) => ENNReal.ofReal (‖(duo (V 0) (V 1)).2‖^p))
    (hm.comp (duo_place 0 1))
  rw [weigh_law hm (cage_meas hQ.1 E),hr]
  have h2 : (0:ℝ) ≤ 2^p := by positivity
  calc (∫⁻ V in calmSet n E, ENNReal.ofReal (‖(duo (V 0) (V 1)).2‖^p) ∂lawOf Q)
      ≤ ∫⁻ V in calmSet n E, (ENNReal.ofReal (2^p) * ENNReal.ofReal (‖V 0‖^p) +
          ENNReal.ofReal (2^p) * ENNReal.ofReal (‖V 1‖^p)) ∂lawOf Q := by
        refine lintegral_mono fun V => ?_
        dsimp only
        rw [← mul_add,← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_mul h2]
        exact ENNReal.ofReal_le_ofReal (sum_power hp _ _)
    _ = ENNReal.ofReal (2^p) * (∫⁻ V in calmSet n E, ENNReal.ofReal (‖V 0‖^p) ∂lawOf Q) +
          ENNReal.ofReal (2^p) * ∫⁻ V in calmSet n E, ENNReal.ofReal (‖V 1‖^p) ∂lawOf Q := by
        have hl : Measurable (fun V : State (n+2) => ENNReal.ofReal (2^p) * ENNReal.ofReal (‖V 0‖^p)) :=
          (hv.comp (measurable_pi_apply 0)).const_mul _
        rw [lintegral_add_left hl,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = _ := by
        rw [laws_calm_one hQ E 1 hv,← two_mul,← mul_assoc,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
        norm_num

/-- The energy of one particle on the restricted set. -/
theorem laws_calm_energy {Q : Law (n+2)} (hQ : SymmetricProb Q) (E : ℝ) :
    (∫⁻ V in calmSet n E, ENNReal.ofReal (‖V 0‖^2) ∂lawOf Q) ≤ ENNReal.ofReal E := by
  haveI := lawOf_prob hQ
  have hv : Measurable (fun v : Vel => ENNReal.ofReal (‖v‖^2)) := by fun_prop
  have hN : ((n+2 : ℕ) : ℝ≥0∞) ≠ 0 := by simp
  have h₁ : (∫⁻ V in calmSet n E, ENNReal.ofReal (∑ i, ‖V i‖^2) ∂lawOf Q) =
      ((n+2 : ℕ) : ℝ≥0∞) * ∫⁻ V in calmSet n E, ENNReal.ofReal (‖V 0‖^2) ∂lawOf Q := by
    have hs (V : State (n+2)) : ENNReal.ofReal (∑ i, ‖V i‖^2) = ∑ i, ENNReal.ofReal (‖V i‖^2) :=
      ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity
    simp_rw [hs]
    rw [lintegral_finsetSum (f := fun i (V : State (n+2)) => ENNReal.ofReal (‖V i‖^2)) _
      fun i _ => hv.comp (measurable_pi_apply i),Finset.sum_congr rfl fun i _ => laws_calm_one hQ E i hv]
    simp
  have h₂ : (∫⁻ V in calmSet n E, ENNReal.ofReal (∑ i, ‖V i‖^2) ∂lawOf Q) ≤ ((n+2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal E := by
    have : (∫⁻ V in calmSet n E, ENNReal.ofReal (∑ i, ‖V i‖^2) ∂lawOf Q) ≤
        ∫⁻ _ in calmSet n E, ((n+2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal E ∂lawOf Q := by
      refine setLIntegral_mono' (calm_meas n E) fun V hV => ?_
      rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal hV
    refine this.trans ?_
    rw [setLIntegral_const]
    exact mul_le_of_le_one_right bot_le prob_le_one
  rw [h₁] at h₂
  exact (ENNReal.mul_le_mul_iff_right hN (ENNReal.natCast_ne_top _)).mp h₂

theorem moment_up {κ₀ : ℝ} (hb : Angular b) (h : angularMoment b κ₀ < ⊤) (hk : κ₀ ≤ κ) : angularMoment b κ < ⊤ := by
  refine lt_of_le_of_lt (b := ENNReal.ofReal (Real.pi^(κ-κ₀)) * angularMoment b κ₀) ?_
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h)
  unfold angularMoment
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Ioo fun θ hθ => ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hs : 0 ≤ Real.sin θ := (Real.sin_pos_of_mem_Ioo hθ).le
  have hx : θ^κ = θ^(κ-κ₀) * θ^κ₀ := by rw [← Real.rpow_add hθ.1]; congr 1; ring
  have hy : θ^(κ-κ₀) ≤ Real.pi^(κ-κ₀) := Real.rpow_le_rpow hθ.1.le hθ.2.le (by linarith)
  have hz : 0 ≤ b θ * θ^κ₀ * Real.sin θ / 2 :=
    div_nonneg (mul_nonneg (mul_nonneg (hb.2.1 θ hθ) (Real.rpow_nonneg hθ.1.le _)) hs) (by norm_num)
  calc b θ * θ^κ * Real.sin θ / 2 = θ^(κ-κ₀) * (b θ * θ^κ₀ * Real.sin θ / 2) := by rw [hx]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hy hz

/-- The exponents exist, and all systems have the moments. -/
theorem menu_exists (h : Steep γ b) (E : ℝ) {C : ℝ → ℝ} {r₀ : ℝ} (hC : 0 < γ → ∀ (n : ℕ) (r : ℝ≥0∞) (P : ℝ → Law (n+2)),
    0 < r → ENNReal.ofReal r₀ ≤ r → Moves (hardCut γ b) r P → ∀ q > 2, ∀ t > 0,
      (∫⁻ V in calmSet n E, ENNReal.ofReal (‖V 0‖ ^ q) ∂lawOf (P t)) ≤ gainBound γ C q t) :
    ∃ κ q β c Γ, Menu γ b κ q β ∧ 0 ≤ c ∧ (∀ x y : ℝ, 0 < x → x ≤ y → Γ y ≤ Γ x) ∧
      (0 < γ → 2 < γ+κ ∧ β = (γ+κ-2)/γ) ∧ (γ = 0 → β = 0) ∧ Feeds γ b κ q β E c Γ r₀ := by
  obtain ⟨κ₀,hk0,hk2,hkf⟩ := h.weak
  rcases h.lo.eq_or_lt with h0 | h0
  · subst h0
    refine ⟨κ₀,2,0,1+8*|E|,fun _ => 8*|E|,⟨hk0,hk2.le,hkf,by linarith,le_rfl,zero_lt_one⟩,by positivity,
      fun _ _ _ _ => le_rfl,fun h => absurd h (lt_irrefl _),fun _ => rfl,fun n ρ P hρ h0 hρ' hs hM τ hτ => ?_⟩
    have hQ := hs τ hτ.le
    have h₁ : weigh (fun p => ENNReal.ofReal (‖p.2‖^(2:ℝ))) (cage E (P τ)) ≤ ENNReal.ofReal (8*|E|) := by
      refine (weigh_power hQ E (by norm_num)).trans ?_
      simp only [Real.rpow_two]
      refine (mul_le_mul_of_nonneg_left ((laws_calm_energy hQ E).trans (ENNReal.ofReal_le_ofReal (le_abs_self E)))
        (by positivity)).trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    refine ⟨?_,h₁⟩
    have h₂ (p : Pair) : ENNReal.ofReal (‖p.2‖^(0+κ₀)) ≤ 1 + ENNReal.ofReal (‖p.2‖^(2:ℝ)) := by
      rw [← ENNReal.ofReal_one,← ENNReal.ofReal_add zero_le_one (by positivity),zero_add]
      refine ENNReal.ofReal_le_ofReal ?_
      have hx := norm_nonneg p.2
      rcases le_total ‖p.2‖ 1 with h' | h'
      · exact (Real.rpow_le_one hx h' hk0).trans (le_add_of_nonneg_right (by positivity))
      · exact (Real.rpow_le_rpow_of_exponent_le h' hk2.le).trans (le_add_of_nonneg_left zero_le_one)
    refine (weigh_mono h₂ _).trans ?_
    rw [weigh_add measurable_const (cage_meas hQ.1 E)]
    refine (add_le_add (weigh_const hQ E 1) h₁).trans ?_
    rw [← ENNReal.ofReal_one,← ENNReal.ofReal_add zero_le_one (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [neg_zero,Real.rpow_zero]
    nlinarith [abs_nonneg E]
  · let κ := max κ₀ (2-γ/2)
    have hκ2 : κ < 2 := max_lt hk2 (by linarith)
    have hκl : 2-γ/2 ≤ κ := le_max_right _ _
    have hp : 2 < γ+κ := by linarith
    have hγ1 := h.hi
    let β := (γ+κ-2)/γ
    have hβ1 : β < 1 := by simp only [β]; rw [div_lt_one h0]; linarith
    have hβ0 : 0 ≤ β := div_nonneg (by linarith) h0.le
    let c := 2*2^(γ+κ)*|C (γ+κ)|
    let Γ (τ : ℝ) := 2*2^(3:ℝ)*(|C 3| * (1+τ^(-(3-2)/γ)))
    refine ⟨κ,3,β,c,Γ,⟨by linarith,hκ2.le,moment_up h.ang hkf (le_max_left _ _),by linarith,hβ0,hβ1⟩,by positivity,
      fun x y hx hxy => ?_,fun _ => ⟨hp,rfl⟩,fun h' => absurd h' h0.ne',fun n ρ P hρ hρ0 hρ' hs hM τ hτ => ?_⟩
    · have : y^(-(3-2)/γ) ≤ x^(-(3-2)/γ) :=
        Real.rpow_le_rpow_of_nonpos hx hxy (div_nonpos_of_nonpos_of_nonneg (by norm_num) h0.le)
      simp only [Γ]
      gcongr
    · have hQ := hs τ hτ.le
      have hMv : Moves (hardCut γ b) ρ P := by unfold Moves; rw [if_neg hρ]; exact hM
      have key (q : ℝ) (hq : 2 < q) : weigh (fun p => ENNReal.ofReal (‖p.2‖^q)) (cage E (P τ)) ≤
          ENNReal.ofReal (2*2^q*(|C q| * (1+τ^(-(q-2)/γ)))) := by
        refine (weigh_power hQ E (by linarith)).trans ?_
        have h22 : (0:ℝ) ≤ 2*2^q := by positivity
        rw [ENNReal.ofReal_mul (p := 2*2^q) h22]
        refine mul_le_mul_of_nonneg_left ((hC h0 n ρ P hρ0 hρ' hMv q hq τ hτ).trans (ENNReal.ofReal_le_ofReal ?_)) (by positivity)
        exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      refine ⟨(key _ hp).trans (le_of_eq ?_),key 3 (by norm_num)⟩
      congr 1
      have : -(γ+κ-2)/γ = -β := neg_div _ _
      rw [this]
      simp only [c]
      ring

end Kinetic.NoCut
end
