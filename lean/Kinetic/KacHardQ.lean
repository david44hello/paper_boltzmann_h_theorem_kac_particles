module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacSuperTests
public import Kinetic.KacLawCut
public import Kinetic.RateProof

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac.Hard
open Weak

/-- A hard potential whose angular part is bounded by `A`. -/
structure Cap (γ : ℝ) (b : ℝ → ℝ) (A : ℝ) : Prop where
  lo : 0 ≤ γ
  hi : γ ≤ 1
  meas : Measurable b
  nn : 0 ≤ A
  top : ∀ θ ∈ Icc 0 Real.pi, max 0 (b θ) ≤ A

variable {γ A M c : ℝ} {b : ℝ → ℝ} {g φ : Density}

theorem power_quad (h0 : 0 ≤ γ) (h1 : γ ≤ 1) {x : ℝ} (hx : 0 ≤ x) : x^γ ≤ 1 + x^2 := by
  rcases le_total x 1 with h|h
  · have := Real.rpow_le_one hx h h0
    nlinarith [sq_nonneg x]
  · have h₁ : x^γ ≤ x^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le h h1
    rw [Real.rpow_one] at h₁
    nlinarith

theorem Cap.rate (h : Cap γ b A) (z : Collision) : 0 ≤ rateAt (power γ b) z ∧
    rateAt (power γ b) z ≤ A * (1 + ‖z.1.2‖^2) := by
  refine ⟨rate_nonneg _ _ _,?_⟩
  change ‖z.1.2‖^γ * max 0 (b (angle z.1.2 z.2)) ≤ _
  rw [mul_comm]
  exact mul_le_mul (h.top _ ⟨Real.arccos_nonneg _,Real.arccos_le_pi _⟩) (power_quad h.lo h.hi (norm_nonneg _))
    (Real.rpow_nonneg (norm_nonneg _) _) h.nn

/-- The majorant of the collisions of one density. -/
def crowd (A : ℝ) (g : Density) (p : Pair) : ℝ := A * ((1 + ‖p.2‖^2) * binaryDensity g p)

theorem crowd_int (hg : Admissible g) (A : ℝ) : Integrable (crowd A g) := by
  refine ((binary_integrable hg.2.2.1).add (binary_moment hg).1).const_mul A |>.congr (ae_of_all _ fun p => ?_)
  simp only [crowd,Pi.add_apply]
  ring

theorem crowd_bound (hg : Admissible g) (hA : 0 ≤ A) (hM : mass g + energy g ≤ M) : (∫ p, crowd A g p) ≤ 6*A*M^2 := by
  have ht := tame_trivial hg hM
  have h₁ := mass_square ht
  have h₂ := moment_le ht
  have h₃ : (∫ p, crowd A g p) = A * ((∫ p, binaryDensity g p) + ∫ p : Pair, ‖p.2‖^2 * binaryDensity g p) := by
    rw [← integral_add (binary_integrable hg.2.2.1) (binary_moment hg).1,← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [crowd]
    ring
  rw [h₃]
  calc _ ≤ A * (M^2 + 5*M^2) := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hA
    _ = _ := by ring

/-- The collisions before the exchange. -/
def forth (γ : ℝ) (b : ℝ → ℝ) (g : Density) (z : Collision) : ℝ := rateAt (power γ b) z * incoming g z
/-- The collisions after the exchange. -/
def back (γ : ℝ) (b : ℝ → ℝ) (g : Density) (z : Collision) : ℝ := rateAt (power γ b) z * outgoing g z

theorem forth_meas (hb : Measurable b) (hg : Measurable g) : Measurable (forth γ b g) :=
  (rate_meas hb).mul (incoming_meas hg)
theorem back_meas (hb : Measurable b) (hg : Measurable g) : Measurable (back γ b g) :=
  (rate_meas hb).mul (outgoing_meas hg)
theorem forth_nn (hg : Admissible g) (z : Collision) : 0 ≤ forth γ b g z :=
  mul_nonneg (rate_nonneg _ _ _) (incoming_nn hg z)
theorem back_nn (hg : Admissible g) (z : Collision) : 0 ≤ back γ b g z :=
  mul_nonneg (rate_nonneg _ _ _) (outgoing_nn hg z)

theorem rate_back (z : Collision) : rateAt (power γ b) (reverseCollision z) = rateAt (power γ b) z := by
  change ‖(reverseCollision z).1.2‖^γ * max 0 (b (impact (reverseCollision z))) = _
  rw [reverse_angle,show ‖(reverseCollision z).1.2‖ = ‖z.1.2‖ from norm_direction_scaled _ _]
  rfl

theorem forth_reverse (z : Collision) : forth γ b g (reverseCollision z) = back γ b g z := by
  simp only [forth,back,rate_back]
  rfl

theorem forth_le (h : Cap γ b A) (hg : Admissible g) (z : Collision) : forth γ b g z ≤ crowd A g z.1 := by
  refine (mul_le_mul_of_nonneg_right (h.rate z).2 (incoming_nn hg z)).trans (le_of_eq ?_)
  simp only [crowd]
  rw [mul_assoc]
  rfl

theorem forth_int (h : Cap γ b A) (hg : Admissible g) : Integrable (forth γ b g) collisionLaw := by
  let := sphere_prob
  refine ((crowd_int hg A).comp_fst sphereLaw).mono' (forth_meas h.meas hg.1).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [Real.norm_of_nonneg (forth_nn hg z)]
  exact forth_le h hg z

theorem forth_total (h : Cap γ b A) (hg : Admissible g) (hM : mass g + energy g ≤ M) :
    (∫ z, forth γ b g z ∂collisionLaw) ≤ 6*A*M^2 := by
  let := sphere_prob
  refine (integral_mono (forth_int h hg) ((crowd_int hg A).comp_fst sphereLaw) (forth_le h hg)).trans ?_
  change (∫ z : Pair × Direction, crowd A g z.1 ∂(volume : Measure Pair).prod sphereLaw) ≤ _
  rw [integral_fun_fst]
  simpa using crowd_bound hg h.nn hM

/-- A change of variables for the collisions before and after. -/
theorem swap_integral {F : Collision → ℝ} (hF : Integrable F collisionLaw) :
    Integrable (fun z => F (reverseCollision z)) collisionLaw ∧
    (∫ z, F (reverseCollision z) ∂collisionLaw) = ∫ z, F z ∂collisionLaw := by
  refine ⟨reverse_preserving.integrable_comp_of_integrable hF,?_⟩
  have := integral_map reverse_preserving.measurable.aemeasurable (f := F)
    (by rw [reverse_preserving.map_eq]; exact hF.aestronglyMeasurable)
  rw [reverse_preserving.map_eq] at this
  exact this.symm

theorem back_int (h : Cap γ b A) (hg : Admissible g) : Integrable (back γ b g) collisionLaw :=
  (swap_integral (forth_int h hg)).1.congr (ae_of_all _ forth_reverse)

theorem back_total (h : Cap γ b A) (hg : Admissible g) (hM : mass g + energy g ≤ M) :
    (∫ z, back γ b g z ∂collisionLaw) ≤ 6*A*M^2 := by
  have := (swap_integral (forth_int h hg)).2
  simp only [forth_reverse] at this
  rw [this]
  exact forth_total h hg hM

theorem jump_measurable (hφ : Measurable φ) : Measurable (jump φ) := by
  unfold Density at φ
  unfold jump pairTest
  fun_prop

theorem jump_four (hc : ∀ v, |φ v| ≤ c) (z : Collision) : |jump φ z| ≤ 4*c := by
  have h (a b d e : Vel) : |φ a + φ b - (φ d + φ e)| ≤ 4*c := by
    have h₁ := abs_le.mp (hc a)
    have h₂ := abs_le.mp (hc b)
    have h₃ := abs_le.mp (hc d)
    have h₄ := abs_le.mp (hc e)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  exact h _ _ _ _

/-- The weak right side before the exchange. -/
theorem pairing_half (h : Cap γ b A) (hg : Admissible g) (hφ : Measurable φ) (hc : ∀ v, |φ v| ≤ c) :
    Integrable (fun z => forth γ b g z * jump φ z) collisionLaw ∧
    Integrable (fun z => back γ b g z * jump φ z) collisionLaw ∧
    pairingB γ b φ g = (∫ z, forth γ b g z * jump φ z ∂collisionLaw) / 2 := by
  have hj := (jump_measurable hφ).aestronglyMeasurable (μ := collisionLaw)
  have h₁ : Integrable (fun z => forth γ b g z * jump φ z) collisionLaw :=
    ((forth_int h hg).bdd_mul (c := 4*c) hj (ae_of_all _ (jump_four hc))).congr (ae_of_all _ fun z => mul_comm _ _)
  have h₂ : Integrable (fun z => back γ b g z * jump φ z) collisionLaw :=
    ((back_int h hg).bdd_mul (c := 4*c) hj (ae_of_all _ (jump_four hc))).congr (ae_of_all _ fun z => mul_comm _ _)
  refine ⟨h₁,h₂,?_⟩
  have h₃ := (swap_integral h₁).2
  simp only [forth_reverse,reverse_jump,mul_neg,integral_neg] at h₃
  have h₄ : (∫ z, fluxDensity γ b φ g z ∂collisionLaw) =
      (∫ z, forth γ b g z * jump φ z ∂collisionLaw) - ∫ z, back γ b g z * jump φ z ∂collisionLaw := by
    rw [← integral_sub h₁ h₂]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [fluxDensity,forth,back]
    ring
  rw [pairingB,h₄]
  linarith

/-! ### The operator in the strong form -/

/-- The exchange of the names of the two particles. -/
def rename (z : Collision) : Collision := ((z.1.1,-z.1.2),dirMap (LinearIsometryEquiv.neg ℝ) z.2)

theorem rename_preserving : MeasurePreserving rename collisionLaw collisionLaw := by
  let : IsProbabilityMeasure sphereLaw := ⟨sphere_univ⟩
  have h₁ : MeasurePreserving (fun k : Vel => -k) volume volume := Measure.measurePreserving_neg volume
  exact ((MeasurePreserving.id (volume : Measure Vel)).prod h₁).prod (direction_preserving _)

theorem rename_facts (z : Collision) : forth γ b g (rename z) = forth γ b g z ∧ back γ b g (rename z) = back γ b g z := by
  obtain ⟨⟨c,k⟩,σ⟩ := z
  have hr : rateAt (power γ b) (rename ((c,k),σ)) = rateAt (power γ b) ((c,k),σ) := by
    change ‖-k‖^γ * max 0 (b (angle (-k) (dirMap (LinearIsometryEquiv.neg ℝ) σ))) = ‖k‖^γ * max 0 (b (angle k σ))
    have : angle (-k) (dirMap (LinearIsometryEquiv.neg ℝ) σ) = angle k σ := by
      change Real.arccos (inner ℝ (-k) (-σ.val) / ‖-k‖) = _
      rw [inner_neg_neg,norm_neg]
      rfl
    rw [this,norm_neg]
  have h₁ : incoming g (rename ((c,k),σ)) = incoming g ((c,k),σ) := by
    change g (c + (1/2:ℝ) • (-k)) * g (c - (1/2:ℝ) • (-k)) = g (c + (1/2:ℝ) • k) * g (c - (1/2:ℝ) • k)
    rw [smul_neg,sub_neg_eq_add,← sub_eq_add_neg,mul_comm]
  have h₂ : outgoing g (rename ((c,k),σ)) = outgoing g ((c,k),σ) := by
    change g (c + (1/2:ℝ) • (‖-k‖ • (-σ.val))) * g (c - (1/2:ℝ) • (‖-k‖ • (-σ.val))) =
      g (c + (1/2:ℝ) • (‖k‖ • σ.val)) * g (c - (1/2:ℝ) • (‖k‖ • σ.val))
    rw [norm_neg,smul_neg,smul_neg,sub_neg_eq_add,← sub_eq_add_neg,mul_comm]
  simp only [forth,back,hr,h₁,h₂,and_self]

/-- One velocity with its partner and the direction, as a collision. -/
def meet (x : Vel × (Vel × Direction)) : Collision := (((1/2:ℝ) • (x.1 + x.2.1),x.1 - x.2.1),x.2.2)

theorem meet_preserving : MeasurePreserving meet ((volume : Measure Vel).prod ((volume : Measure Vel).prod sphereLaw)) collisionLaw := by
  let : IsProbabilityMeasure sphereLaw := ⟨sphere_univ⟩
  have h₁ : MeasurePreserving (MeasurableEquiv.prodAssoc : (Vel × Vel) × Direction ≃ᵐ _).symm
      ((volume : Measure Vel).prod ((volume : Measure Vel).prod sphereLaw)) (((volume : Measure Vel).prod volume).prod sphereLaw) :=
    (measurePreserving_prodAssoc _ _ _).symm
  have h₂ : MeasurePreserving velocityEquiv.symm (volume : Measure Pair) volume := coordinate_volume.symm
  have h₃ := (h₂.prod (MeasurePreserving.id sphereLaw)).comp h₁
  refine (?_ : meet = _) ▸ h₃
  funext x
  rfl

theorem meet_integrand (γ : ℝ) (b : ℝ → ℝ) (g : Density) (x : Vel × (Vel × Direction)) :
    hardIntegrand (power γ b) g x.1 x.2 = back γ b g (meet x) - forth γ b g (meet x) := by
  obtain ⟨v,w,σ⟩ := x
  have h₁ : (1/2:ℝ) • (v+w) + (1/2:ℝ) • (v-w) = v := by module
  have h₂ : (1/2:ℝ) • (v+w) - (1/2:ℝ) • (v-w) = w := by module
  have h₃ : incoming g (meet (v,(w,σ))) = g v * g w := by
    change g ((1/2:ℝ) • (v+w) + (1/2:ℝ) • (v-w)) * g ((1/2:ℝ) • (v+w) - (1/2:ℝ) • (v-w)) = _
    rw [h₁,h₂]
  simp only [forth,back,h₃,← mul_sub]
  rfl

theorem collision_move {F : Collision → ℝ} (hF : Integrable F collisionLaw) :
    Integrable (fun x => F (meet x)) ((volume : Measure Vel).prod ((volume : Measure Vel).prod sphereLaw)) ∧
    (∫ x, F (meet x) ∂((volume : Measure Vel).prod ((volume : Measure Vel).prod sphereLaw))) = ∫ z, F z ∂collisionLaw := by
  refine ⟨meet_preserving.integrable_comp_of_integrable hF,?_⟩
  have := integral_map meet_preserving.measurable.aemeasurable (f := F)
    (by rw [meet_preserving.map_eq]; exact hF.aestronglyMeasurable)
  rw [meet_preserving.map_eq] at this
  exact this.symm

theorem hard_joint (h : Cap γ b A) (hg : Admissible g) :
    Integrable (fun x : Vel × (Vel × Direction) => hardIntegrand (power γ b) g x.1 x.2)
      ((volume : Measure Vel).prod ((volume : Measure Vel).prod sphereLaw)) := by
  have := (collision_move ((back_int h hg).sub (forth_int h hg))).1
  exact this.congr (ae_of_all _ fun x => (meet_integrand γ b g x).symm)

/-- The facts about the collision operator of one density. -/
theorem hard_facts (h : Cap γ b A) (hg : Admissible g) (hM : mass g + energy g ≤ M) :
    (∀ᵐ v, Integrable (hardIntegrand (power γ b) g v) ((volume : Measure Vel).prod sphereLaw)) ∧
    Integrable (hardQ (power γ b) g) ∧ (∫ v, |hardQ (power γ b) g v|) ≤ 12*A*M^2 := by
  let : IsProbabilityMeasure sphereLaw := ⟨sphere_univ⟩
  have hj := hard_joint h hg
  refine ⟨hj.prod_right_ae,hj.integral_prod_left,?_⟩
  have h₁ : (∫ v, |hardQ (power γ b) g v|) ≤ ∫ x, |hardIntegrand (power γ b) g x.1 x.2|
      ∂((volume : Measure Vel).prod ((volume : Measure Vel).prod sphereLaw)) := by
    rw [integral_prod _ hj.abs]
    exact integral_mono hj.integral_prod_left.abs hj.abs.integral_prod_left fun v => abs_integral_le_integral_abs
  refine h₁.trans ?_
  have hd := (back_int h hg).sub (forth_int h hg)
  have h₂ := (collision_move hd.abs).2
  have h₃ : (∫ x, |hardIntegrand (power γ b) g x.1 x.2| ∂((volume : Measure Vel).prod ((volume : Measure Vel).prod sphereLaw))) =
      ∫ z, |back γ b g z - forth γ b g z| ∂collisionLaw := by
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_)) h₂
    simp only [meet_integrand]
    rfl
  rw [h₃]
  calc _ ≤ ∫ z, (back γ b g z + forth γ b g z) ∂collisionLaw := by
        refine integral_mono hd.abs ((back_int h hg).add (forth_int h hg)) fun z => ?_
        have a₁ := back_nn (γ := γ) (b := b) hg z
        have a₂ := forth_nn (γ := γ) (b := b) hg z
        change |back γ b g z - forth γ b g z| ≤ back γ b g z + forth γ b g z
        exact abs_le.mpr ⟨by linarith,by linarith⟩
    _ ≤ _ := by
        rw [integral_add (back_int h hg) (forth_int h hg)]
        have := back_total h hg hM
        have := forth_total h hg hM
        linarith

/-- The strong form, tested with a bounded function, is the weak right side. -/
theorem hard_test (h : Cap γ b A) (hg : Admissible g) (hφ : Measurable φ) (hc : ∀ v, |φ v| ≤ c) :
    Integrable (fun v => φ v * hardQ (power γ b) g v) ∧
    (∫ v, φ v * hardQ (power γ b) g v) = (∫ z, forth γ b g z * jump φ z ∂collisionLaw) / 2 := by
  let : IsProbabilityMeasure sphereLaw := ⟨sphere_univ⟩
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc 0)
  have hM := hard_facts h hg le_rfl
  refine ⟨hM.2.1.bdd_mul (c := c) hφ.aestronglyMeasurable (ae_of_all _ hc),?_⟩
  let D (z : Collision) := back γ b g z - forth γ b g z
  have hD : Integrable D collisionLaw := (back_int h hg).sub (forth_int h hg)
  let p (z : Collision) := φ (z.1.1 + (1/2:ℝ) • z.1.2)
  let q (z : Collision) := φ (z.1.1 - (1/2:ℝ) • z.1.2)
  have hpm : Measurable p := hφ.comp (by fun_prop)
  have hqm : Measurable q := hφ.comp (by fun_prop)
  have hpD : Integrable (fun z => p z * D z) collisionLaw := hD.bdd_mul (c := c) hpm.aestronglyMeasurable (ae_of_all _ fun z => hc _)
  have hqD : Integrable (fun z => q z * D z) collisionLaw := hD.bdd_mul (c := c) hqm.aestronglyMeasurable (ae_of_all _ fun z => hc _)
  have e₁ : (∫ v, φ v * hardQ (power γ b) g v) = ∫ z, p z * D z ∂collisionLaw := by
    obtain ⟨i₁,i₂⟩ := collision_move hpD
    rw [← i₂,integral_prod _ i₁]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    simp only [hardQ]
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have h₁ : p (meet (v,x)) = φ v := by
      change φ ((1/2:ℝ) • (v+x.1) + (1/2:ℝ) • (v-x.1)) = _
      congr 1
      module
    simp only [h₁,D]
    rw [← meet_integrand γ b g (v,x)]
  have e₂ : (∫ z, p z * D z ∂collisionLaw) = ∫ z, q z * D z ∂collisionLaw := by
    have := integral_map rename_preserving.measurable.aemeasurable (f := fun z => p z * D z)
      (by rw [rename_preserving.map_eq]; exact hpD.aestronglyMeasurable)
    rw [rename_preserving.map_eq] at this
    rw [this]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    have h₁ : p (rename z) = q z := by
      change φ (z.1.1 + (1/2:ℝ) • (-z.1.2)) = φ (z.1.1 - (1/2:ℝ) • z.1.2)
      rw [smul_neg,← sub_eq_add_neg]
    simp only [D,(rename_facts z).1,(rename_facts z).2,h₁]
  -- the sum of both, before and after
  let T (z : Collision) := pairTest φ z.1.1 z.1.2
  have hTm : Measurable T := hpm.add hqm
  have hTb (z) : |T z| ≤ 2*c := by
    have h₁ := abs_le.mp (hc (z.1.1 + (1/2:ℝ) • z.1.2))
    have h₂ := abs_le.mp (hc (z.1.1 - (1/2:ℝ) • z.1.2))
    change |φ (z.1.1 + (1/2:ℝ) • z.1.2) + φ (z.1.1 - (1/2:ℝ) • z.1.2)| ≤ _
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hTf : Integrable (fun z => T z * forth γ b g z) collisionLaw :=
    (forth_int h hg).bdd_mul (c := 2*c) hTm.aestronglyMeasurable (ae_of_all _ hTb)
  have hTk : Integrable (fun z => T z * back γ b g z) collisionLaw :=
    (back_int h hg).bdd_mul (c := 2*c) hTm.aestronglyMeasurable (ae_of_all _ hTb)
  have e₃ : 2 * (∫ z, p z * D z ∂collisionLaw) = (∫ z, T z * back γ b g z ∂collisionLaw) - ∫ z, T z * forth γ b g z ∂collisionLaw := by
    rw [two_mul]
    nth_rewrite 2 [e₂]
    rw [← integral_add hpD hqD,← integral_sub hTk hTf]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [T,pairTest,p,q,D]
    ring
  have e₄ : (∫ z, T z * back γ b g z ∂collisionLaw) = ∫ z, pairTest φ z.1.1 (‖z.1.2‖ • z.2.val) * forth γ b g z ∂collisionLaw := by
    obtain ⟨i₁,i₂⟩ := swap_integral hTk
    rw [← i₂]
    refine integral_congr_ae ?_
    have hrr : ∀ᵐ z ∂collisionLaw, reverseCollision (reverseCollision z) = z := by
      have h₁ : ∀ᵐ p : Pair, 0 < ‖p.2‖ := pair_norm_pos
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae h₁] with z hz
      refine Prod.ext (Prod.ext rfl ?_) (scaled_unitDir hz z.2)
      change ‖‖z.1.2‖ • z.2.val‖ • (unitDir z.1.2).val = z.1.2
      rw [norm_direction_scaled,restore_direction]
    filter_upwards [hrr] with z hz
    have h₁ : back γ b g (reverseCollision z) = forth γ b g z := by rw [← forth_reverse,hz]
    simp only [h₁,T]
    rfl
  have e₅ : (∫ z, forth γ b g z * jump φ z ∂collisionLaw) =
      (∫ z, pairTest φ z.1.1 (‖z.1.2‖ • z.2.val) * forth γ b g z ∂collisionLaw) - ∫ z, T z * forth γ b g z ∂collisionLaw := by
    have i₁ : Integrable (fun z : Collision => pairTest φ z.1.1 (‖z.1.2‖ • z.2.val) * forth γ b g z) collisionLaw := by
      refine (((pairing_half h hg hφ hc).1).add hTf).congr (ae_of_all _ fun z => ?_)
      simp only [Pi.add_apply,jump,T]
      ring
    rw [← integral_sub i₁ hTf]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [jump,T]
    ring
  rw [e₁]
  linarith

theorem hard_pairing (h : Cap γ b A) (hg : Admissible g) (hφ : Measurable φ) (hc : ∀ v, |φ v| ≤ c) :
    pairingB γ b φ g = ∫ v, φ v * hardQ (power γ b) g v :=
  (pairing_half h hg hφ hc).2.2.trans (hard_test h hg hφ hc).2.symm

/-- The operator is measurable along a measurable family of densities. -/
theorem hard_meas {Y : Type*} [MeasurableSpace Y] {w : Y → Density} (hb : Measurable b)
    (hw : Measurable (Function.uncurry w)) : Measurable fun x : Y × Vel => hardQ (power γ b) (w x.1) x.2 := by
  let : IsProbabilityMeasure sphereLaw := ⟨sphere_univ⟩
  have hr : Measurable fun y : (Y × Vel) × (Vel × Direction) => rateAt (power γ b) (meet (y.1.2,y.2)) :=
    (rate_meas hb).comp (meet_preserving.measurable.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hh : Measurable fun y : (Y × Vel) × (Vel × Direction) => hardIntegrand (power γ b) (w y.1.1) y.1.2 y.2 := by
    have h₁ : Measurable fun y : (Y × Vel) × (Vel × Direction) =>
        w y.1.1 ((1/2:ℝ) • (y.1.2 + y.2.1) + (1/2:ℝ) • (‖y.1.2 - y.2.1‖ • y.2.2.val)) :=
      hw.comp ((measurable_fst.comp measurable_fst).prodMk (by fun_prop :
        Measurable fun y : (Y × Vel) × (Vel × Direction) =>
          (1/2:ℝ) • (y.1.2 + y.2.1) + (1/2:ℝ) • (‖y.1.2 - y.2.1‖ • y.2.2.val)))
    have h₂ : Measurable fun y : (Y × Vel) × (Vel × Direction) =>
        w y.1.1 ((1/2:ℝ) • (y.1.2 + y.2.1) - (1/2:ℝ) • (‖y.1.2 - y.2.1‖ • y.2.2.val)) :=
      hw.comp ((measurable_fst.comp measurable_fst).prodMk (by fun_prop :
        Measurable fun y : (Y × Vel) × (Vel × Direction) =>
          (1/2:ℝ) • (y.1.2 + y.2.1) - (1/2:ℝ) • (‖y.1.2 - y.2.1‖ • y.2.2.val)))
    have h₃ : Measurable fun y : (Y × Vel) × (Vel × Direction) => w y.1.1 y.1.2 :=
      hw.comp ((measurable_fst.comp measurable_fst).prodMk (measurable_snd.comp measurable_fst))
    have h₄ : Measurable fun y : (Y × Vel) × (Vel × Direction) => w y.1.1 y.2.1 :=
      hw.comp ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))
    exact hr.mul ((h₁.mul h₂).sub (h₃.mul h₄))
  exact (hh.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure Vel).prod sphereLaw)).measurable

end Kinetic.Kac.Hard
end
