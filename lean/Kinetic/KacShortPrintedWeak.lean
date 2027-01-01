module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacShortResult
public import Kinetic.KacCasesB

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Kinetic.Weak Kinetic.Outside
open scoped ENNReal Topology NNReal ComplexConjugate
namespace Kinetic.Short

/-! ### One particle and a collision as coordinates -/

/-- The velocity of one particle, the relative velocity and the direction. -/
def seen (p : Vel × (Vel × Direction)) : Collision := ((p.1 - (1/2:ℝ) • p.2.1,p.2.1),p.2.2)

theorem seen_preserving : MeasurePreserving seen ((volume : Measure Vel).prod ((volume : Measure Vel).prod sphereLaw)) collisionLaw := by
  have := sphere_prob
  have h₁ : MeasurePreserving (fun p : Vel × Vel => (p.1,p.2 - (1/2:ℝ) • p.1)) ((volume : Measure Vel).prod volume) ((volume : Measure Vel).prod volume) :=
    (MeasurePreserving.id (volume : Measure Vel)).skew_product (g := fun k v => v - (1/2:ℝ) • k) (by fun_prop)
      (ae_of_all _ fun k => (measurePreserving_sub_right (volume : Measure Vel) ((1/2:ℝ) • k)).map_eq)
  have h₂ : MeasurePreserving (fun p : Vel × Vel => (p.1 - (1/2:ℝ) • p.2,p.2)) ((volume : Measure Vel).prod volume) ((volume : Measure Vel).prod volume) :=
    (Measure.measurePreserving_swap.comp h₁).comp Measure.measurePreserving_swap
  have h₃ : MeasurePreserving (MeasurableEquiv.prodAssoc : (Vel × Vel) × Direction ≃ᵐ _).symm
      ((volume : Measure Vel).prod ((volume : Measure Vel).prod sphereLaw)) (((volume : Measure Vel).prod volume).prod sphereLaw) :=
    (measurePreserving_prodAssoc _ _ _).symm
  exact (h₂.prod (MeasurePreserving.id sphereLaw)).comp h₃

theorem seen_meas : Measurable seen := by unfold seen; fun_prop

theorem seen_emb : MeasurableEmbedding seen := by
  let e : (Vel × (Vel × Direction)) ≃ᵐ Collision :=
    { toFun := seen
      invFun := fun z => (z.1.1 + (1/2:ℝ) • z.1.2,(z.1.2,z.2))
      left_inv := fun p => by simp [seen]
      right_inv := fun z => by simp [seen]
      measurable_toFun := seen_meas
      measurable_invFun := (show Measurable fun z : Collision => (z.1.1 + (1/2:ℝ) • z.1.2,(z.1.2,z.2)) by fun_prop) }
  exact e.measurableEmbedding

/-- The velocity of the first particle. -/
def lead (z : Collision) : Vel := z.1.1 + (1/2:ℝ) • z.1.2

theorem lead_seen (p : Vel × (Vel × Direction)) : lead (seen p) = p.1 := by simp [lead,seen]

variable {G : Gas} {K W κ κ₁ : ℝ} {ρ φ : Density}

theorem incoming_seen (u : Density) (p : Vel × (Vel × Direction)) : incoming u (seen p) = u p.1 * u (p.1 + -p.2.1) := by
  change u _ * u _ = _
  congr 2 <;> simp only [seen] <;> module

/-! ### The weight that bounds all collision integrals -/

def heavy (G : Gas) (κ₁ κ : ℝ) (z : Collision) : ℝ := G.rate (z.1.2,z.2) * incoming G.M z * tilt κ₁ κ (z.1.2,z.2)

theorem heavy_nn (G : Gas) (κ₁ κ : ℝ) (z : Collision) : 0 ≤ heavy G κ₁ κ z :=
  mul_nonneg (mul_nonneg (G.rate_nn _) (mul_nonneg (G.M_pos _).le (G.M_pos _).le)) (tilt_nn _ _ _)

theorem gas_state (G : Gas) : Admissible G.M := gaussian_weighted (fun b hb => Tail.gauss_int hb) _ _ G.hm G.hθ

theorem heavy_int (hl : Load G W (tilt κ₁ κ)) : Integrable (heavy G κ₁ κ) collisionLaw := by
  have := sphere_prob
  rw [← seen_preserving.map_eq,seen_emb.integrable_map_iff]
  have e (p : Vel × (Vel × Direction)) : (heavy G κ₁ κ ∘ seen) p = G.M p.1 * (G.rate p.2 * G.M (p.1 + -p.2.1) * tilt κ₁ κ p.2) := by
    simp only [Function.comp_apply,heavy,incoming_seen]
    change G.rate p.2 * _ * tilt κ₁ κ p.2 = _
    ring
  have hM := (gas_state G).2.2.1
  have hm : Measurable (heavy G κ₁ κ ∘ seen) := by
    rw [show heavy G κ₁ κ ∘ seen = _ from funext e]
    exact (G.M_cont.measurable.comp measurable_fst).mul (((G.rate_meas.comp measurable_snd).mul
      (G.M_cont.measurable.comp (measurable_fst.add (measurable_fst.comp measurable_snd).neg))).mul ((tilt_meas _ _).comp measurable_snd))
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  constructor
  · refine ae_of_all _ fun v => ?_
    simp_rw [e]
    exact (hl.int v).const_mul _
  · refine (hM.mul_const W).mono' hm.norm.aestronglyMeasurable.integral_prod_right' (ae_of_all _ fun v => ?_)
    have h0 (q : Vel × Direction) : 0 ≤ (heavy G κ₁ κ ∘ seen) (v,q) := heavy_nn G κ₁ κ _
    rw [Real.norm_of_nonneg (integral_nonneg fun q => norm_nonneg _)]
    simp_rw [Real.norm_of_nonneg (h0 _),e]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hl.le v) (G.M_pos v).le

/-- The state that belongs to a logarithm. -/
def raise (G : Gas) (ρ : Density) : Density := fun v => G.M v * Real.exp (ρ v)

theorem round_jump (hR : Round K ρ) (h0 : 0 ≤ κ) (h1 : κ ≤ κ₁) (h2 : κ₁ ≤ 1) (z : Collision) :
    |jump ρ z| ≤ K * tilt κ₁ κ (z.1.2,z.2) ∧ |jump ρ z| ≤ 4*K := by
  constructor
  · have h := round_gap (f := fun z => (ρ (re z) : ℂ)) hR (fun x => by simp only [re_up]) h0 h1 h2 (lead z) (z.1.2,z.2)
    rw [real_gap (ρ := ρ) (f := fun z => (ρ (re z) : ℂ)) (fun x => by simp only [re_up]),Complex.norm_real,one_mul] at h
    have e : ((1/2:ℝ) • (lead z + (lead z - z.1.2)),z.1.2) = z.1 := Prod.ext (by simp only [lead]; module) rfl
    rw [e] at h
    exact h
  · unfold jump pairTest
    have a := abs_le.mp (hR.bdd (z.1.1 + (1/2:ℝ) • (‖z.1.2‖ • z.2.val)))
    have b := abs_le.mp (hR.bdd (z.1.1 - (1/2:ℝ) • (‖z.1.2‖ • z.2.val)))
    have c := abs_le.mp (hR.bdd (z.1.1 + (1/2:ℝ) • z.1.2))
    have d := abs_le.mp (hR.bdd (z.1.1 - (1/2:ℝ) • z.1.2))
    exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem raise_incoming (G : Gas) (ρ : Density) (z : Collision) :
    incoming (raise G ρ) z = incoming G.M z * Real.exp (pairTest ρ z.1.1 z.1.2) := by
  unfold incoming pairValue raise pairTest
  rw [Real.exp_add]; ring

theorem raise_outgoing (G : Gas) (ρ : Density) (z : Collision) :
    outgoing (raise G ρ) z = incoming (raise G ρ) z * Real.exp (jump ρ z) := by
  have hM : pairValue G.M z.1.1 (‖z.1.2‖ • z.2.val) = pairValue G.M z.1.1 z.1.2 :=
    Unique.maxwell_pair G.m G.θ G.u _ _ _ (norm_direction_scaled _ _)
  rw [raise_incoming,mul_assoc,← Real.exp_add]
  have e : pairTest ρ z.1.1 z.1.2 + jump ρ z = pairTest ρ z.1.1 (‖z.1.2‖ • z.2.val) := by unfold jump; ring
  rw [e]
  unfold outgoing incoming pairValue raise pairTest
  unfold pairValue at hM
  rw [Real.exp_add]
  linear_combination (Real.exp (ρ (z.1.1 + (1/2:ℝ) • (‖z.1.2‖ • z.2.val))) * Real.exp (ρ (z.1.1 - (1/2:ℝ) • (‖z.1.2‖ • z.2.val)))) * hM

theorem raise_incoming_le (hR : Round K ρ) (z : Collision) : incoming (raise G ρ) z ≤ incoming G.M z * Real.exp (2*K) := by
  rw [raise_incoming]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (mul_nonneg (G.M_pos _).le (G.M_pos _).le)
  unfold pairTest
  linarith [(abs_le.mp (hR.bdd (z.1.1 + (1/2:ℝ) • z.1.2))).2,(abs_le.mp (hR.bdd (z.1.1 - (1/2:ℝ) • z.1.2))).2]

theorem raise_incoming_nn (G : Gas) (ρ : Density) (z : Collision) : 0 ≤ incoming (raise G ρ) z :=
  mul_nonneg (mul_pos (G.M_pos _) (Real.exp_pos _)).le (mul_pos (G.M_pos _) (Real.exp_pos _)).le

theorem exp_gap {x R : ℝ} (hR : |x| ≤ R) : |Real.exp x - 1| ≤ |x| * Real.exp R := by
  have h := exp_step (x : ℂ) (R := R) (by rw [Complex.norm_real]; exact hR)
  rwa [← Complex.ofReal_exp,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Complex.norm_real] at h

/-- The flow of collisions is dominated by the weight. -/
theorem raise_flow (hR : Round K ρ) (h0 : 0 ≤ κ) (h1 : κ ≤ κ₁) (h2 : κ₁ ≤ 1) (z : Collision) :
    G.rate (z.1.2,z.2) * |outgoing (raise G ρ) z - incoming (raise G ρ) z| ≤ Real.exp (6*K)*K * heavy G κ₁ κ z := by
  obtain ⟨j₁,j₂⟩ := round_jump hR h0 h1 h2 z
  have hi := raise_incoming_nn G ρ z
  have hr := G.rate_nn (z.1.2,z.2)
  have hM : 0 ≤ incoming G.M z := mul_nonneg (G.M_pos _).le (G.M_pos _).le
  have hK := hR.nn
  have ht := tilt_nn κ₁ κ (z.1.2,z.2)
  rw [raise_outgoing,show incoming (raise G ρ) z * Real.exp (jump ρ z) - incoming (raise G ρ) z =
    incoming (raise G ρ) z * (Real.exp (jump ρ z) - 1) by ring,abs_mul,abs_of_nonneg hi]
  have a := (exp_gap j₂).trans (mul_le_mul_of_nonneg_right j₁ (Real.exp_pos _).le)
  have b := mul_le_mul (raise_incoming_le (G := G) hR z) a (abs_nonneg _) (by positivity)
  have c := mul_le_mul_of_nonneg_left b hr
  refine c.trans (le_of_eq ?_)
  rw [show 6*K = 2*K+4*K by ring,Real.exp_add]
  unfold heavy
  ring

/-! ### The weak form at one time -/

/-- The gain minus the loss of the first particle. -/
def gains (G : Gas) (ρ φ : Density) (z : Collision) : ℝ :=
  G.rate (z.1.2,z.2) * (outgoing (raise G ρ) z - incoming (raise G ρ) z) * φ (lead z)

theorem raise_meas (hc : Continuous ρ) : Measurable (raise G ρ) := G.M_cont.measurable.mul hc.measurable.exp

theorem rate_coll (G : Gas) : Measurable fun z : Collision => G.rate (z.1.2,z.2) :=
  G.rate_meas.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)

theorem lead_meas : Measurable lead := by unfold lead; fun_prop

theorem flow_mul (hR : Round K ρ) (hc : Continuous ρ) (h0 : 0 ≤ κ) (h1 : κ ≤ κ₁) (h2 : κ₁ ≤ 1) (hl : Load G W (tilt κ₁ κ))
    {F : Collision → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ z, |F z| ≤ C) :
    Integrable (fun z => G.rate (z.1.2,z.2) * (outgoing (raise G ρ) z - incoming (raise G ρ) z) * F z) collisionLaw ∧
    ∀ z, |G.rate (z.1.2,z.2) * (outgoing (raise G ρ) z - incoming (raise G ρ) z) * F z| ≤ Real.exp (6*K)*K*C * heavy G κ₁ κ z := by
  have hpt (z : Collision) : |G.rate (z.1.2,z.2) * (outgoing (raise G ρ) z - incoming (raise G ρ) z) * F z| ≤ Real.exp (6*K)*K*C * heavy G κ₁ κ z := by
    rw [abs_mul,abs_mul,abs_of_nonneg (G.rate_nn _)]
    have hh := heavy_nn G κ₁ κ z
    have hK := hR.nn
    have := mul_le_mul (raise_flow (G := G) hR h0 h1 h2 z) (hC z) (abs_nonneg _) (by positivity)
    linarith
  have hm := raise_meas (G := G) hc
  refine ⟨((heavy_int hl).const_mul _).mono' (((rate_coll G).mul ((outgoing_meas hm).sub (incoming_meas hm))).mul hF).aestronglyMeasurable
    (ae_of_all _ hpt),hpt⟩

theorem out_reverse (u : Density) (z : Collision) : outgoing u (reverseCollision z) = incoming u z := by
  unfold outgoing incoming reverseCollision
  simp only
  rw [norm_direction_scaled,restore_direction]

theorem swap_integral {F : Collision → ℝ} (hF : AEStronglyMeasurable F collisionLaw) {S : Collision → Collision}
    (hS : MeasurePreserving S collisionLaw collisionLaw) : (∫ z, F (S z) ∂collisionLaw) = ∫ z, F z ∂collisionLaw := by
  have := integral_map hS.measurable.aemeasurable (f := F) (by rw [hS.map_eq]; exact hF)
  rw [hS.map_eq] at this
  exact this.symm

/-- The two exchanges: the gain of the first particle gives the weak form of the collision operator. -/
theorem gains_pairing (hR : Round K ρ) (hc : Continuous ρ) (h0 : 0 ≤ κ) (h1 : κ ≤ κ₁) (h2 : κ₁ ≤ 1) (hl : Load G W (tilt κ₁ κ))
    (hφ : Measurable φ) {C : ℝ} (hC : ∀ v, |φ v| ≤ C) :
    (∫ z, gains G ρ φ z ∂collisionLaw) = pairingB G.γ G.b φ (raise G ρ) := by
  let u := raise G ρ
  let P (z : Collision) : ℝ := pairTest φ z.1.1 z.1.2
  have hPm : Measurable P := by
    change Measurable fun z : Collision => φ (z.1.1 + (1/2:ℝ) • z.1.2) + φ (z.1.1 - (1/2:ℝ) • z.1.2)
    exact (hφ.comp (by fun_prop)).add (hφ.comp (by fun_prop))
  have hPb (z) : |P z| ≤ 2*C := (abs_add_le _ _).trans (by linarith [hC (z.1.1 + (1/2:ℝ) • z.1.2),hC (z.1.1 - (1/2:ℝ) • z.1.2)])
  let A (z : Collision) : ℝ := G.rate (z.1.2,z.2) * (outgoing u z - incoming u z) * P z
  have iA : Integrable A collisionLaw := (flow_mul hR hc h0 h1 h2 hl hPm hPb).1
  have iS : Integrable (gains G ρ φ) collisionLaw := (flow_mul hR hc h0 h1 h2 hl (hφ.comp lead_meas) fun z => hC _).1
  have out_flip (z : Collision) : outgoing u (flip z) = outgoing u z := by
    change u (z.1.1 + (1/2:ℝ) • (‖-z.1.2‖ • (-z.2.val))) * u (z.1.1 - (1/2:ℝ) • (‖-z.1.2‖ • (-z.2.val))) =
      u (z.1.1 + (1/2:ℝ) • (‖z.1.2‖ • z.2.val)) * u (z.1.1 - (1/2:ℝ) • (‖z.1.2‖ • z.2.val))
    rw [norm_neg,smul_neg,smul_neg,sub_neg_eq_add,← sub_eq_add_neg]
    exact mul_comm _ _
  have rate_flip (z : Collision) : G.rate ((flip z).1.2,(flip z).2) = G.rate (z.1.2,z.2) := by
    change ‖-z.1.2‖ ^ G.γ * max 0 (G.b (impact (flip z))) = ‖z.1.2‖ ^ G.γ * max 0 (G.b (impact z))
    rw [norm_neg,flip_impact]
  have rate_rev (z : Collision) : G.rate ((reverseCollision z).1.2,(reverseCollision z).2) = G.rate (z.1.2,z.2) := by
    change ‖‖z.1.2‖ • z.2.val‖ ^ G.γ * max 0 (G.b (impact (reverseCollision z))) = ‖z.1.2‖ ^ G.γ * max 0 (G.b (impact z))
    rw [norm_direction_scaled,reverse_angle]
  -- the names of the particles
  have s₁ : 2 * ∫ z, gains G ρ φ z ∂collisionLaw = ∫ z, A z ∂collisionLaw := by
    have hfl := swap_integral iS.aestronglyMeasurable flip_preserving
    have ifl : Integrable (fun z => gains G ρ φ (flip z)) collisionLaw := flip_preserving.integrable_comp_of_integrable iS
    have e (z : Collision) : gains G ρ φ z + gains G ρ φ (flip z) = A z := by
      have hlead : lead (flip z) = z.1.1 - (1/2:ℝ) • z.1.2 := by
        change z.1.1 + (1/2:ℝ) • (-z.1.2) = _
        rw [smul_neg,← sub_eq_add_neg]
      unfold gains
      rw [out_flip,flip_incoming,rate_flip,hlead]
      simp only [A,P,pairTest,lead,u]
      ring
    calc 2 * ∫ z, gains G ρ φ z ∂collisionLaw = (∫ z, gains G ρ φ z ∂collisionLaw) + ∫ z, gains G ρ φ (flip z) ∂collisionLaw := by rw [hfl]; ring
      _ = ∫ z, (gains G ρ φ z + gains G ρ φ (flip z)) ∂collisionLaw := (integral_add iS ifl).symm
      _ = _ := integral_congr_ae (ae_of_all _ e)
  -- the exchange
  have s₂ : 2 * ∫ z, A z ∂collisionLaw = ∫ z, fluxDensity G.γ G.b φ u z ∂collisionLaw := by
    have hrv := swap_integral iA.aestronglyMeasurable reverse_preserving
    have irv : Integrable (fun z => A (reverseCollision z)) collisionLaw := reverse_preserving.integrable_comp_of_integrable iA
    have e (z : Collision) : A z + A (reverseCollision z) = fluxDensity G.γ G.b φ u z := by
      have hin : incoming u (reverseCollision z) = outgoing u z := rfl
      have hP : P (reverseCollision z) = pairTest φ z.1.1 (‖z.1.2‖ • z.2.val) := rfl
      simp only [A]
      rw [out_reverse,hin,rate_rev,hP]
      change _ = G.rate (z.1.2,z.2) * (incoming u z - outgoing u z) * (pairTest φ z.1.1 (‖z.1.2‖ • z.2.val) - pairTest φ z.1.1 z.1.2)
      simp only [P]
      ring
    calc 2 * ∫ z, A z ∂collisionLaw = (∫ z, A z ∂collisionLaw) + ∫ z, A (reverseCollision z) ∂collisionLaw := by rw [hrv]; ring
      _ = ∫ z, (A z + A (reverseCollision z)) ∂collisionLaw := (integral_add iA irv).symm
      _ = _ := integral_congr_ae (ae_of_all _ e)
  unfold pairingB
  change _ = (∫ z, fluxDensity G.γ G.b φ u z ∂collisionLaw) / 4
  linarith

/-- The same number in the coordinates of one particle. -/
theorem gains_seen (hR : Round K ρ) (hc : Continuous ρ) (h0 : 0 ≤ κ) (h1 : κ ≤ κ₁) (h2 : κ₁ ≤ 1) (hl : Load G W (tilt κ₁ κ))
    (hφ : Measurable φ) {C : ℝ} (hC : ∀ v, |φ v| ≤ C) {f : ComplexVel → ℂ} (hf : ∀ x : Vel, f (up x) = (ρ x : ℂ)) :
    (∫ z, gains G ρ φ z ∂collisionLaw) = ∫ v, φ v * (raise G ρ v * (G.N f (up v)).re) := by
  have := sphere_prob
  have iS : Integrable (gains G ρ φ) collisionLaw := (flow_mul hR hc h0 h1 h2 hl (hφ.comp lead_meas) fun z => hC _).1
  have i' : Integrable (fun p => gains G ρ φ (seen p)) ((volume : Measure Vel).prod ((volume : Measure Vel).prod sphereLaw)) :=
    seen_preserving.integrable_comp_of_integrable iS
  rw [← seen_preserving.integral_comp seen_emb,integral_prod _ i']
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  simp only
  have hpt (q : Vel × Direction) : ((gains G ρ φ (seen (v,q)) : ℝ) : ℂ) =
      ((φ v * raise G ρ v : ℝ) : ℂ) * ((G.rate q : ℂ) * G.bulk (up v + up (-q.1)) * net f (up v) q) := by
    have hj : gap f (up v) q = ((jump ρ (seen (v,q)) : ℝ) : ℂ) := by
      rw [real_gap hf]
      have e : ((1/2:ℝ) • (v + (v - q.1)),q.1) = (v - (1/2:ℝ) • q.1,q.1) := Prod.ext (by module) rfl
      rw [e]; rfl
    have hr : G.rate ((seen (v,q)).1.2,(seen (v,q)).2) = G.rate q := rfl
    unfold gains net
    rw [hj,raise_outgoing,incoming_seen,lead_seen,hr,← up_add,G.bulk_up,hf]
    simp only [raise]
    push_cast
    ring
  have h₁ : ((∫ q, gains G ρ φ (seen (v,q)) ∂((volume : Measure Vel).prod sphereLaw) : ℝ) : ℂ) = ((φ v * raise G ρ v : ℝ) : ℂ) * G.N f (up v) := by
    refine (integral_ofReal (𝕜 := ℂ)).symm.trans ?_
    unfold Gas.N
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ hpt)
  have h₂ := congrArg Complex.re h₁
  rw [Complex.ofReal_re,Complex.re_ofReal_mul] at h₂
  rw [h₂]
  ring

end Kinetic.Short
end
