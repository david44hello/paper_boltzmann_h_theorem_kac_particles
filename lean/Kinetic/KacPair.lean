module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacBase

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac
variable {n : ℕ}

theorem join_meas : Measurable (fun q : Pair × State n => join q.1 q.2) := by
  refine measurable_pi_iff.2 fun i => ?_
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
  · change Measurable (fun q : Pair × State n => q.1.1 + (1/2:ℝ) • q.1.2)
    fun_prop
  · change Measurable (fun q : Pair × State n => q.1.1 - (1/2:ℝ) • q.1.2)
    fun_prop
  · change Measurable (fun q : Pair × State n => q.2 i)
    fun_prop

theorem cons_preserving (m : ℕ) : MeasurePreserving
    (fun q : Vel × State m => (Matrix.vecCons q.1 q.2 : State (m+1)))
    ((volume : Measure Vel).prod volume) volume := by
  have h := (volume_preserving_piFinSuccAbove (fun _ : Fin (m+1) => Vel) 0).symm
  have e : ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => Vel) 0).symm : Vel × State m → State (m+1)) =
      fun q => (Matrix.vecCons q.1 q.2 : State (m+1)) := by
    funext q
    exact Fin.insertNth_zero' (β := Vel) q.1 q.2
  rw [← e]
  exact h

/-- The coordinates of the first pair preserve the volume. -/
theorem join_preserving : MeasurePreserving (fun q : Pair × State n => join q.1 q.2)
    ((volume : Measure Pair).prod volume) volume := by
  have h₁ : MeasurePreserving (fun q : Pair × State n => (velocityEquiv q.1, q.2))
      ((volume : Measure Pair).prod volume) ((volume : Measure Pair).prod volume) :=
    coordinate_volume.prod (MeasurePreserving.id _)
  have h₂ : MeasurePreserving (MeasurableEquiv.prodAssoc : (Vel × Vel) × State n ≃ᵐ _)
      (((volume : Measure Vel).prod volume).prod volume) ((volume : Measure Vel).prod (volume.prod volume)) :=
    measurePreserving_prodAssoc _ _ _
  have h₃ : MeasurePreserving (fun q : Vel × (Vel × State n) => (q.1, (Matrix.vecCons q.2.1 q.2.2 : State (n+1))))
      ((volume : Measure Vel).prod (volume.prod volume)) ((volume : Measure Vel).prod volume) :=
    (MeasurePreserving.id _).prod (cons_preserving n)
  exact (cons_preserving (n+1)).comp (h₃.comp (h₂.comp h₁))

theorem jump_join (p : Pair) (W : State n) (σ : Direction) :
    jumpState 0 1 (join p W) σ = join (p.1, ‖p.2‖ • σ.val) W := by
  have h0 : join p W 0 = p.1 + (1/2:ℝ) • p.2 := rfl
  have h1 : join p W 1 = p.1 - (1/2:ℝ) • p.2 := rfl
  have hc : (1/2:ℝ) • (join p W 0 + join p W 1) = p.1 := by rw [h0,h1]; module
  have hd : join p W 0 - join p W 1 = p.2 := by rw [h0,h1]; module
  unfold jumpState
  simp only [hc,hd]
  funext i
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
  · rw [Function.update_of_ne (by simp),Function.update_self]
    change _ = p.1 + (1/2:ℝ) • (‖p.2‖ • σ.val)
    rw [smul_smul]
    ring_nf
  · have h : (Fin.succ 0 : Fin (n+2)) = 1 := rfl
    rw [h,Function.update_self]
    change _ = p.1 - (1/2:ℝ) • (‖p.2‖ • σ.val)
    rw [smul_smul]
    ring_nf
  · rw [Function.update_of_ne (by simp [Fin.ext_iff]),Function.update_of_ne (by simp [Fin.ext_iff])]
    rfl

theorem full_sigma : SigmaFinite (fullLaw n) := by
  let := collision_sigma_finite
  unfold fullLaw
  infer_instance

/-- The exchange of the states before and after the collision. -/
theorem exchange_preserving : MeasurePreserving
    (fun q : Collision × State n => (reverseCollision q.1, q.2)) (fullLaw n) (fullLaw n) := by
  let := collision_sigma_finite
  exact reverse_preserving.prod (MeasurePreserving.id _)

theorem before_reverse (F : State (n+2) → ℝ) (q : Collision × State n) :
    before F (reverseCollision q.1, q.2) = after F q := rfl

/-- The reverse of the reverse is the collision itself, up to a null set. -/
theorem after_reverse (F : State (n+2) → ℝ) :
    ∀ᵐ q ∂fullLaw n, after F (reverseCollision q.1, q.2) = before F q := by
  refine ae_of_all _ fun q => ?_
  simp only [after,before,reverseCollision,norm_direction_scaled,restore_direction]

/-- The integral over the states does not change under a collision. -/
theorem before_lintegral {F : State (n+2) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ q : Collision × State n, F (join q.1.1 q.2) ∂fullLaw n) = ∫⁻ V, F V := by
  let := collision_sigma_finite
  let : IsProbabilityMeasure sphereLaw := ⟨sphere_univ⟩
  have hm : Measurable (fun q : Pair × State n => F (join q.1 q.2)) := hF.comp join_meas
  have hm' : Measurable (fun q : Collision × State n => F (join q.1.1 q.2)) :=
    hm.comp (by fun_prop : Measurable fun q : Collision × State n => (q.1.1,q.2))
  rw [← join_preserving.lintegral_comp hF,fullLaw,lintegral_prod _ hm'.aemeasurable,
    lintegral_prod _ hm.aemeasurable,collisionLaw,
    lintegral_prod _ (hm'.lintegral_prod_right').aemeasurable]
  refine lintegral_congr fun p => ?_
  change (∫⁻ _ : Direction, ∫⁻ W : State n, F (join p W) ∂volume ∂sphereLaw) = _
  rw [lintegral_const,measure_univ,mul_one]

/-- The production per particle in the pair coordinates. -/
theorem production_join {B : Kernel} (hB : Measurable (Function.uncurry B)) {P : Law (n+2)} (hP : Measurable P) :
    productionN B P = (∫⁻ q, diss (rateAt B q.1) (after P q) (before P q) ∂fullLaw n) / 4 := by
  let := collision_sigma_finite
  let : IsProbabilityMeasure sphereLaw := ⟨sphere_univ⟩
  have hr : Measurable (fun q : Collision × State n => rateAt B q.1) :=
    hB.comp (by fun_prop : Measurable fun q : Collision × State n => (q.1.1.2,q.1.2))
  have hb : Measurable (before P : Collision × State n → ℝ) :=
    (hP.comp join_meas).comp (by fun_prop : Measurable fun q : Collision × State n => (q.1.1,q.2))
  have ha : Measurable (after P : Collision × State n → ℝ) :=
    (hP.comp join_meas).comp (by fun_prop : Measurable fun q : Collision × State n =>
      ((q.1.1.1,‖q.1.1.2‖ • q.1.2.val),q.2))
  have hm : Measurable (fun q : Collision × State n => diss (rateAt B q.1) (after P q) (before P q)) :=
    measurable_diss hr ha hb
  have hG : Measurable (fun x : (Pair × State n) × Direction =>
      diss (B x.1.1.2 x.2) (P (join (x.1.1.1,‖x.1.1.2‖ • x.2.val) x.1.2)) (P (join x.1.1 x.1.2))) :=
    hm.comp (by fun_prop : Measurable fun x : (Pair × State n) × Direction => ((x.1.1,x.2),x.1.2))
  have hd (p : Pair) (W : State n) : join p W 0 - join p W 1 = p.2 := by
    change p.1 + (1/2:ℝ) • p.2 - (p.1 - (1/2:ℝ) • p.2) = p.2
    module
  unfold productionN
  rw [dif_pos (by omega : 2 ≤ n+2)]
  change (∫⁻ V : State (n+2), ∫⁻ σ, diss (B (V 0 - V 1) σ) (P (jumpState 0 1 V σ)) (P V) ∂sphereLaw) / 4 = _
  congr 1
  have hj : Measurable (fun x : State (n+2) × Direction => jumpState 0 1 x.1 x.2) := by
    unfold jumpState
    refine measurable_pi_iff.2 fun i => ?_
    by_cases h1 : i = 1
    · subst h1
      simp only [Function.update_self]
      fun_prop
    · by_cases h0 : i = 0
      · subst h0
        simp only [Function.update_of_ne h1,Function.update_self]
        fun_prop
      · simp only [Function.update_of_ne h1,Function.update_of_ne h0]
        fun_prop
  have hF : Measurable (fun V : State (n+2) =>
      ∫⁻ σ, diss (B (V 0 - V 1) σ) (P (jumpState 0 1 V σ)) (P V) ∂sphereLaw) := by
    have : Measurable (fun x : State (n+2) × Direction =>
        diss (B (x.1 0 - x.1 1) x.2) (P (jumpState 0 1 x.1 x.2)) (P x.1)) :=
      measurable_diss (hB.comp (by fun_prop : Measurable fun x : State (n+2) × Direction => (x.1 0 - x.1 1,x.2)))
        (hP.comp hj) (hP.comp measurable_fst)
    exact this.lintegral_prod_right'
  rw [← join_preserving.lintegral_comp hF]
  simp only [hd,jump_join]
  rw [lintegral_prod _ (hG.lintegral_prod_right').aemeasurable,fullLaw,lintegral_prod _ hm.aemeasurable,collisionLaw,
    lintegral_prod _ (hm.lintegral_prod_right').aemeasurable]
  refine lintegral_congr fun p => ?_
  exact lintegral_lintegral_swap (hG.comp
    (by fun_prop : Measurable fun x : State n × Direction => ((p,x.1),x.2))).aemeasurable

end Kinetic.Kac
end
