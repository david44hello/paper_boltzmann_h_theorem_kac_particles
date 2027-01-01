module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.HardPrintedStart
public import Kinetic.Cases

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Printed
open Kac Kac.Flow Build

/-! ### The hypotheses on the particles can be satisfied

For each initial state with a finite energy and entropy there are systems of particles as in the main theorems:
independent particles at the time zero, and a solution of the master equation for each of the kernels. -/

/-- A rate that is a function of the speed times a bounded function of the angle. -/
theorem rate_form {B : Kernel} {a β : ℝ → ℝ} (hB : ∀ k σ, B k σ = a ‖k‖ * β (angle k σ)) (ham : Measurable a) (hβm : Measurable β)
    (ha0 : ∀ x, 0 ≤ x → 0 ≤ a x) (hβ0 : ∀ θ, 0 ≤ β θ) {A C : ℝ} (hA : 0 ≤ A) (haA : ∀ x, 0 ≤ x → a x ≤ A * (1 + x^2))
    (hβC : ∀ θ, β θ ≤ C) : Rate B (A * C) := by
  have hC : 0 ≤ C := (hβ0 0).trans (hβC 0)
  have hang : Measurable (fun p : Vel × Direction => angle p.1 p.2) := by
    unfold angle
    exact Real.measurable_arccos.comp (by fun_prop)
  refine ⟨?_,fun k σ => ?_,fun z => ?_,fun k σ => ?_,mul_nonneg hA hC,fun k => ?_⟩
  · have e : Function.uncurry B = fun p => a ‖p.1‖ * β (angle p.1 p.2) := funext fun p => hB p.1 p.2
    rw [e]
    exact (ham.comp measurable_fst.norm).mul (hβm.comp hang)
  · rw [hB]
    exact mul_nonneg (ha0 _ (norm_nonneg _)) (hβ0 _)
  · have hn : ‖(reverseCollision z).1.2‖ = ‖z.1.2‖ := norm_direction_scaled _ _
    have hi : angle (reverseCollision z).1.2 (reverseCollision z).2 = angle z.1.2 z.2 := reverse_angle z
    change B (reverseCollision z).1.2 (reverseCollision z).2 = B z.1.2 z.2
    rw [hB,hB,hn,hi]
  · have hi : angle (-k) σ = angle k (dirMap (LinearIsometryEquiv.neg ℝ) σ) := by
      have hv : (dirMap (LinearIsometryEquiv.neg ℝ) σ).val = -σ.val := rfl
      unfold angle
      rw [hv,inner_neg_left,inner_neg_right,norm_neg]
    rw [hB,hB,hi,norm_neg]
  · haveI : IsProbabilityMeasure sphereLaw := ⟨sphere_univ⟩
    have h₁ : (∫⁻ σ, ENNReal.ofReal (B k σ) ∂sphereLaw) ≤ ∫⁻ _ : Direction, ENNReal.ofReal (A * C * (1 + ‖k‖^2)) ∂sphereLaw := by
      refine lintegral_mono fun σ => ENNReal.ofReal_le_ofReal ?_
      rw [hB]
      have h₂ := mul_le_mul (haA _ (norm_nonneg k)) (hβC (angle k σ)) (hβ0 _) (by positivity)
      exact h₂.trans (le_of_eq (by ring))
    refine h₁.trans (le_of_eq ?_)
    rw [lintegral_const,measure_univ,mul_one]

theorem rate_cutoff {γ : ℝ} {b : ℝ → ℝ} (hb : Measurable b) {r : ℝ≥0∞} (hr : r ≠ ⊤) : ∃ A, Rate (cutoff γ b r) A := by
  have h0 := ENNReal.toReal_nonneg (a := r)
  refine ⟨_,rate_form (a := fun x => min (x ^ γ) r.toReal) (β := fun θ => min (max 0 (b θ)) r.toReal) (A := r.toReal) (C := r.toReal)
    (fun k σ => by rw [cutoff,if_neg hr]) (by fun_prop) ((measurable_const.max hb).min measurable_const)
    (fun x hx => le_min (Real.rpow_nonneg hx _) h0) (fun θ => le_min (le_max_left _ _) h0) h0 (fun x _ => ?_) fun θ => min_le_right _ _⟩
  refine (min_le_right _ _).trans ?_
  nlinarith [sq_nonneg x]

theorem rate_hardCut {γ : ℝ} {b : ℝ → ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (hb : Measurable b) {r : ℝ≥0∞} (hr : r ≠ ⊤) :
    ∃ A, Rate (hardCut γ b r) A := by
  have h2 := ENNReal.toReal_nonneg (a := r)
  refine ⟨_,rate_form (a := fun x => x ^ γ) (β := fun θ => min (max 0 (b θ)) r.toReal) (A := 1) (C := r.toReal)
    (fun k σ => by rw [hardCut,if_neg hr]) (by fun_prop) ((measurable_const.max hb).min measurable_const)
    (fun x hx => Real.rpow_nonneg hx _) (fun θ => le_min (le_max_left _ _) h2) zero_le_one (fun x hx => ?_) fun θ => min_le_right _ _⟩
  rw [one_mul]
  exact Hard.power_square h0 h1 hx

theorem rate_graze {γ m C : ℝ} {b : ℝ → ℝ} (hb : Measurable b) (hb0 : ∀ θ, 0 ≤ b θ) (hC : ∀ θ, b θ ≤ C) (hm : 0 ≤ m) :
    ∃ A, Rate (fun k σ => min (‖k‖ ^ γ) m * b (angle k σ)) A := by
  refine ⟨_,rate_form (a := fun x => min (x ^ γ) m) (β := b) (A := m) (C := C) (fun k σ => rfl) (by fun_prop) hb
    (fun x hx => le_min (Real.rpow_nonneg hx _) hm) hb0 hm (fun x _ => ?_) hC⟩
  refine (min_le_right _ _).trans ?_
  nlinarith [sq_nonneg x]

/-- Independent particles and a solution of the master equation for each number of particles. -/
theorem system_of_rates {f₀ : Density} (h0 : ProbState f₀) {R : Rates} (hR : ∀ N ≥ 2, ∃ A, Rate (R N) A) :
    ∃ P : Ensemble, Initial f₀ P ∧ (∀ N, P N 0 = tensor f₀ N) ∧ Master R P := by
  have key (N : ℕ) : ∃ P : ℝ → Law N, P 0 = tensor f₀ N ∧ (2 ≤ N → MasterAt (R N) P) := by
    by_cases hN : 2 ≤ N
    · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hN
      obtain ⟨A,hA⟩ := hR (n+2) hN
      obtain ⟨⟨h₁,h₂,h₃,h₄,-⟩,h₅⟩ := tensor_sym h0 (n+2)
      obtain ⟨P,hP,hP0⟩ := system_exists hA h₁ h₂ h₃ h₄ h₅
      exact ⟨P,hP0,fun _ => hP⟩
    · exact ⟨fun _ => tensor f₀ N,rfl,fun h => absurd h hN⟩
  choose P hP₀ hP using key
  exact ⟨P,independent_initial h0 hP₀,hP₀,hP⟩

/-- The hypotheses on the particles in Theorems 1.3 to 1.9 can be satisfied for each initial state `f₀` with a finite
energy and entropy, for each kernel and for each sequence of finite levels of the cut-off. At the time zero the particles
are independent, so the initial states do not depend on the levels. -/
theorem systems_exist {f₀ : Density} (h0 : ProbState f₀) :
    (∀ (γ : ℝ) (b : ℝ → ℝ) (n : ℕ → ℝ≥0∞), Measurable b → (∀ N, n N ≠ ⊤) →
      ∃ P : Ensemble, Initial f₀ P ∧ (∀ N, P N 0 = tensor f₀ N) ∧ Evolution (cutoff γ b) n P) ∧
    (∀ (γ : ℝ) (b : ℝ → ℝ) (n : ℕ → ℝ≥0∞), 0 ≤ γ → γ ≤ 1 → Measurable b → (∀ N, n N ≠ ⊤) →
      ∃ P : Ensemble, Initial f₀ P ∧ (∀ N, P N 0 = tensor f₀ N) ∧ Evolution (hardCut γ b) n P) ∧
    (∀ (γ : ℝ) (b : ℝ → ℝ), Kinetic.Hard γ b → ∃ P : Ensemble, Initial f₀ P ∧ (∀ N, P N 0 = tensor f₀ N) ∧ Master (fun _ => power γ b) P) ∧
    ∀ (γ : ℝ) (n : ℕ → ℝ) (b : ℕ → ℝ → ℝ), Truncation n → grazes b → (∀ N, ∃ C, ∀ θ, b N θ ≤ C) →
      ∃ P : Ensemble, Initial f₀ P ∧ (∀ N, P N 0 = tensor f₀ N) ∧ Master (fun N k σ => min (‖k‖ ^ γ) (n N) * b N (angle k σ)) P := by
  refine ⟨fun γ b n hb hn => ?_,fun γ b n h1 h2 hb hn => ?_,fun γ b hh => ?_,fun γ n b hn hb hC => ?_⟩
  · obtain ⟨P,hI,hT,hP⟩ := system_of_rates h0 (R := fun N => cutoff γ b (n N)) fun N _ => rate_cutoff hb (hn N)
    exact ⟨P,hI,hT,fun N hN => by rw [if_neg (hn N)]; exact hP N hN⟩
  · obtain ⟨P,hI,hT,hP⟩ := system_of_rates h0 (R := fun N => hardCut γ b (n N)) fun N _ => rate_hardCut h1 h2 hb (hn N)
    exact ⟨P,hI,hT,fun N hN => by rw [if_neg (hn N)]; exact hP N hN⟩
  · obtain ⟨A,hA⟩ := rate_power hh
    exact system_of_rates h0 fun _ _ => ⟨A,hA⟩
  · refine system_of_rates h0 fun N hN => ?_
    obtain ⟨C,hC⟩ := hC N
    exact rate_graze (hb.1 N).1 (hb.1 N).2 hC (hn.1 N hN).le

end Kinetic.Printed
end
