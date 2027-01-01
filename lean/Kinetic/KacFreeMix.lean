module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacFreeTwice
public import Kinetic.KacFreeStill

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac.Free
open Weak

variable {M : ℝ} {κ : ℕ → ℝ} {g : Density} {φ : Vel → ℝ}

/-- The measure of a density. -/
def gasLaw (g : Density) : Measure Vel := volume.withDensity (fun v => ENNReal.ofReal (g v))

theorem gas_int (hg : Measurable g) (h0 : ∀ v, 0 ≤ g v) (φ : Vel → ℝ) :
    ∫ v, φ v ∂gasLaw g = ∫ v, φ v * g v := by
  rw [gasLaw,integral_withDensity_eq_integral_toReal_smul hg.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (h0 _),smul_eq_mul,mul_comm]

theorem gas_prob (hg : Admissible g) (hm : mass g = 1) : IsProbabilityMeasure (gasLaw g) := by
  constructor
  rw [gasLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hg.2.2.1 (ae_of_all _ hg.2.1)]
  change ENNReal.ofReal (mass g) = 1
  rw [hm,ENNReal.ofReal_one]

theorem gas_ac (g : Density) : gasLaw g ≪ volume := withDensity_absolutelyContinuous _ _

theorem gas_pair (hg : Measurable g) (h0 : ∀ v, 0 ≤ g v) (Φ : Vel × Vel → ℝ) :
    ∫ x, Φ x ∂(gasLaw g).prod (gasLaw g) = ∫ x, Φ x * (g x.1 * g x.2) := by
  have hm : Measurable (fun x : Vel × Vel => ENNReal.ofReal (g x.1) * ENNReal.ofReal (g x.2)) :=
    (hg.comp measurable_fst).ennreal_ofReal.mul (hg.comp measurable_snd).ennreal_ofReal
  rw [gasLaw,prod_withDensity hg.ennreal_ofReal hg.ennreal_ofReal,
    integral_withDensity_eq_integral_toReal_smul hm
      (ae_of_all _ fun _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (h0 _),smul_eq_mul]
  ring

/-- Bounded measurable functions are integrable for a finite measure. -/
theorem flat_int {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {F : α → ℝ}
    (hF : Measurable F) {C : ℝ} (hC : ∀ x, |F x| ≤ C) : Integrable F μ :=
  Integrable.of_bound hF.aestronglyMeasurable C (ae_of_all _ hC)

theorem flat_bound {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ] {F : α → ℝ}
    {C : ℝ} (hC : ∀ x, |F x| ≤ C) : |∫ x, F x ∂μ| ≤ C := by
  have := norm_integral_le_of_norm_le_const (μ := μ) (f := F) (C := C) (ae_of_all _ hC)
  simpa using this

theorem collide_int (hg : Admissible g) {Φ : Collision → ℝ} (hΦ : Measurable Φ) {C : ℝ} (hC : ∀ z, |Φ z| ≤ C) :
    ∫ z, Φ z * incoming g z ∂collisionLaw =
      ∫ x, ∫ σ, Φ (velocityEquiv.symm x,σ) ∂sphereLaw ∂(gasLaw g).prod (gasLaw g) := by
  haveI := sphere_prob
  rw [gas_pair hg.1 hg.2.1,collisionLaw,integral_prod _ (incoming_int hg hΦ hC),
    ← binary_velocity (fun p => ∫ σ, Φ (p,σ) ∂sphereLaw) g]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  change (∫ σ, Φ (p,σ) * binaryDensity g p ∂sphereLaw) = _
  rw [integral_mul_const]

theorem hit_meas : Measurable (fun p : (Vel × Vel) × Direction => hit p.1.1 p.1.2 p.2) := by
  unfold hit
  fun_prop

theorem jolt_real (hg : Admissible g) :
    ∫ z, |incoming g z - outgoing g z| ∂collisionLaw = (jolt g).toReal := by
  have hm : Measurable (fun z => |incoming g z - outgoing g z|) :=
    ((incoming_meas hg.1).sub (outgoing_meas hg.1)).abs
  rw [jolt,integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => abs_nonneg _) hm.aestronglyMeasurable]

/-- One collision changes the averages by at most the change of the product. -/
theorem mix_once (hg : Admissible g) (hm : mass g = 1) (hφ : Measurable φ) (h1 : ∀ v, |φ v| ≤ 1) :
    |(∫ v, φ v ∂gasLaw g) - ∫ x, ∫ σ, φ (hit x.1 x.2 σ) ∂sphereLaw ∂(gasLaw g).prod (gasLaw g)| ≤
      (jolt g).toReal := by
  haveI := sphere_prob
  haveI := gas_prob hg hm
  let Φ (z : Collision) : ℝ := φ (z.1.1 + (1/2:ℝ) • z.1.2)
  let Ψ (z : Collision) : ℝ := φ (z.1.1 + (1/2:ℝ) • (‖z.1.2‖ • z.2.val))
  have hΦ : Measurable Φ := hφ.comp (by fun_prop)
  have hΨ : Measurable Ψ := hφ.comp (by fun_prop)
  have h₁ : ∫ z, Φ z * incoming g z ∂collisionLaw = ∫ v, φ v ∂gasLaw g := by
    rw [collide_int hg hΦ (fun _ => h1 _)]
    have (x : Vel × Vel) (σ : Direction) : Φ (velocityEquiv.symm x,σ) = φ x.1 := by
      change φ ((1/2:ℝ) • (x.1+x.2) + (1/2:ℝ) • (x.1-x.2)) = _
      congr 1
      module
    simp only [this,integral_const,probReal_univ,one_smul]
    rw [integral_fun_fst (f := φ)]
    simp
  have h₂ : ∫ z, Ψ z * incoming g z ∂collisionLaw =
      ∫ x, ∫ σ, φ (hit x.1 x.2 σ) ∂sphereLaw ∂(gasLaw g).prod (gasLaw g) :=
    collide_int hg hΨ (fun _ => h1 _)
  have h₃ : ∫ z, Ψ z * incoming g z ∂collisionLaw = ∫ z, Φ z * outgoing g z ∂collisionLaw := by
    have h := integral_map (μ := collisionLaw) reverse_preserving.measurable.aemeasurable (f := fun z => Φ z * outgoing g z)
      (hΦ.mul (outgoing_meas hg.1)).aestronglyMeasurable
    rw [reverse_preserving.map_eq] at h
    rw [h]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    have hr : outgoing g (reverseCollision z) = incoming g z := by
      simp only [outgoing,reverseCollision,norm_direction_scaled,restore_direction,incoming]
    simp only [hr]
    rfl
  rw [← h₁,← h₂,h₃,← integral_sub (incoming_int hg hΦ fun _ => h1 _) (outgoing_int hg hΦ fun _ => h1 _),
    ← jolt_real hg]
  have hi : Integrable (fun z => |incoming g z - outgoing g z|) collisionLaw := by
    have a₁ := incoming_int hg (Φ := fun _ => 1) measurable_const (C := 1) (by simp)
    have a₂ := outgoing_int hg (Φ := fun _ => 1) measurable_const (C := 1) (by simp)
    simp only [one_mul] at a₁ a₂
    exact (a₁.sub a₂).abs
  refine norm_integral_le_of_norm_le (f := fun z => Φ z * incoming g z - Φ z * outgoing g z) hi
    (ae_of_all _ fun z => ?_)
  rw [← mul_sub,norm_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (h1 _)

/-- The average after one collision with the gas. -/
def after (μ : Measure Vel) (φ : Vel → ℝ) (y : Vel) : ℝ := ∫ w, ∫ τ, φ (hit y w τ) ∂sphereLaw ∂μ

theorem after_meas (μ : Measure Vel) [IsProbabilityMeasure μ] (hφ : Measurable φ) : Measurable (after μ φ) := by
  haveI := sphere_prob
  have h₁ : Measurable (fun p : (Vel × Vel) × Direction => φ (hit p.1.1 p.1.2 p.2)) := hφ.comp hit_meas
  have h₂ : StronglyMeasurable (fun x : Vel × Vel => ∫ τ, φ (hit x.1 x.2 τ) ∂sphereLaw) :=
    h₁.stronglyMeasurable.integral_prod_right'
  exact h₂.integral_prod_right'.measurable

theorem after_abs (μ : Measure Vel) [IsProbabilityMeasure μ] (h1 : ∀ v, |φ v| ≤ 1) (y : Vel) : |after μ φ y| ≤ 1 := by
  haveI := sphere_prob
  exact flat_bound fun w => flat_bound fun τ => h1 _

/-- Three independent velocities. -/
def three (μ : Measure Vel) : Measure (Vel × Vel × Vel) := μ.prod (μ.prod μ)

/-- The exchange of the integrals, for an abstract integrand. -/
theorem five_swap (μ : Measure Vel) [IsProbabilityMeasure μ] {F : Vel → Vel → Vel → Direction → Direction → ℝ}
    (hF : Measurable (fun p : (Vel × Vel × Vel) × Direction × Direction => F p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2))
    (h1 : ∀ v w z σ τ, |F v w z σ τ| ≤ 1) :
    ∫ x, ∫ σ, ∫ w, ∫ τ, F x.1 w x.2 σ τ ∂sphereLaw ∂μ ∂sphereLaw ∂μ.prod μ =
      ∫ x, ∫ s, F x.1 x.2.1 x.2.2 s.1 s.2 ∂twoLaw ∂three μ := by
  haveI := sphere_prob
  haveI : IsProbabilityMeasure twoLaw := by unfold twoLaw; infer_instance
  have m₁ : Measurable (fun p : ((((Vel × Vel) × Direction) × Vel) × Direction) =>
      F p.1.1.1.1 p.1.2 p.1.1.1.2 p.1.1.2 p.2) := hF.comp
    (g := fun p : (Vel × Vel × Vel) × Direction × Direction => F p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2)
    (f := fun p : ((((Vel × Vel) × Direction) × Vel) × Direction) => ((p.1.1.1.1,p.1.2,p.1.1.1.2),(p.1.1.2,p.2)))
    (by fun_prop)
  have m₂ : StronglyMeasurable (fun p : (((Vel × Vel) × Direction) × Vel) =>
      ∫ τ, F p.1.1.1 p.2 p.1.1.2 p.1.2 τ ∂sphereLaw) := m₁.stronglyMeasurable.integral_prod_right'
  have m₃ : StronglyMeasurable (fun p : ((Vel × Vel) × Direction) =>
      ∫ w, ∫ τ, F p.1.1 w p.1.2 p.2 τ ∂sphereLaw ∂μ) := m₂.integral_prod_right'
  have m₄ : StronglyMeasurable (fun x : Vel × Vel =>
      ∫ σ, ∫ w, ∫ τ, F x.1 w x.2 σ τ ∂sphereLaw ∂μ ∂sphereLaw) := m₃.integral_prod_right'
  have m₅ : StronglyMeasurable (fun x : Vel × Vel × Vel => ∫ s, F x.1 x.2.1 x.2.2 s.1 s.2 ∂twoLaw) :=
    hF.stronglyMeasurable.integral_prod_right'
  have i₁ : Integrable (fun x : Vel × Vel => ∫ σ, ∫ w, ∫ τ, F x.1 w x.2 σ τ ∂sphereLaw ∂μ ∂sphereLaw) (μ.prod μ) :=
    flat_int m₄.measurable (fun x => flat_bound fun σ => flat_bound fun w => flat_bound fun τ => h1 _ _ _ _ _)
  have i₂ : Integrable (fun x : Vel × Vel × Vel => ∫ s, F x.1 x.2.1 x.2.2 s.1 s.2 ∂twoLaw) (μ.prod (μ.prod μ)) :=
    flat_int m₅.measurable (fun x => flat_bound fun s => h1 _ _ _ _ _)
  rw [integral_prod _ i₁,three,integral_prod _ i₂]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  have i₃ : Integrable (fun x : Vel × Vel => ∫ s, F v x.1 x.2 s.1 s.2 ∂twoLaw) (μ.prod μ) :=
    flat_int (m₅.measurable.comp measurable_prodMk_left) (fun x => flat_bound fun s => h1 _ _ _ _ _)
  refine Eq.trans ?_ (integral_prod_symm _ i₃).symm
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have m₆ : Measurable (fun p : Direction × Vel => ∫ τ, F v p.2 z p.1 τ ∂sphereLaw) :=
    m₂.measurable.comp (g := fun p : (((Vel × Vel) × Direction) × Vel) => ∫ τ, F p.1.1.1 p.2 p.1.1.2 p.1.2 τ ∂sphereLaw)
      (f := fun p : Direction × Vel => (((v,z),p.1),p.2)) (by fun_prop)
  refine (integral_integral_swap (f := fun σ w => ∫ τ, F v w z σ τ ∂sphereLaw)
    (flat_int m₆ (fun p => flat_bound fun τ => h1 _ _ _ _ _))).trans ?_
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  have m₇ : Measurable (fun s : Direction × Direction => F v w z s.1 s.2) :=
    hF.comp (g := fun p : (Vel × Vel × Vel) × Direction × Direction => F p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2)
      (f := fun s : Direction × Direction => ((v,w,z),s)) (by fun_prop)
  exact (integral_prod _ (flat_int m₇ fun s => h1 _ _ _ _ _)).symm

theorem after_twice (μ : Measure Vel) [IsProbabilityMeasure μ] (hφ : Measurable φ) (h1 : ∀ v, |φ v| ≤ 1) :
    ∫ x, ∫ σ, after μ φ (hit x.1 x.2 σ) ∂sphereLaw ∂μ.prod μ = ∫ x, ∫ s, φ (twice x s) ∂twoLaw ∂three μ :=
  five_swap μ (F := fun v w z σ τ => φ (hit (hit v z σ) w τ)) (hφ.comp twice_meas) (fun _ _ _ _ _ => h1 _)

/-- Two collisions. -/
theorem mix_twice (hg : Admissible g) (hm : mass g = 1) (hφ : Measurable φ) (h1 : ∀ v, |φ v| ≤ 1) :
    |(∫ v, φ v ∂gasLaw g) - ∫ x, ∫ s, φ (twice x s) ∂twoLaw ∂three (gasLaw g)| ≤ 2 * (jolt g).toReal := by
  haveI := sphere_prob
  haveI := gas_prob hg hm
  have h₁ := mix_once hg hm hφ h1
  have h₂ := mix_once hg hm (after_meas (gasLaw g) hφ) (after_abs (gasLaw g) h1)
  rw [after_twice _ hφ h1] at h₂
  have h₃ : ∫ x, ∫ σ, φ (hit x.1 x.2 σ) ∂sphereLaw ∂(gasLaw g).prod (gasLaw g) =
      ∫ v, after (gasLaw g) φ v ∂gasLaw g := by
    have hs : StronglyMeasurable (fun x : Vel × Vel => ∫ σ, φ (hit x.1 x.2 σ) ∂sphereLaw) :=
      (hφ.comp hit_meas).stronglyMeasurable.integral_prod_right'
    rw [integral_prod _ (flat_int hs.measurable fun x => flat_bound fun σ => h1 _)]
    rfl
  rw [h₃] at h₁
  calc _ ≤ _ := abs_sub_le _ (∫ v, after (gasLaw g) φ v ∂gasLaw g) _
    _ ≤ _ := by linarith

end Kinetic.Kac.Free
end
