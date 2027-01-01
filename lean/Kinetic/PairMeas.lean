module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model
public import Kinetic.Measurable

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem joint_inputs {γ : ℝ} {b : ℝ → ℝ} {f : Path} (hb : Measurable b)
    (hf : Measurable (Function.uncurry f)) :
    Measurable (fun p : ℝ × Collision => rateAt (power γ b) p.2) ∧
    Measurable (fun p : ℝ × Collision => incoming (f p.1) p.2) ∧
    Measurable (fun p : ℝ × Collision => outgoing (f p.1) p.2) := by
  have ht : Continuous (fun p : ℝ × Collision => p.1) := continuous_fst
  have hz : Continuous (fun p : ℝ × Collision => p.2) := continuous_snd
  have hc : Continuous (fun p : ℝ × Collision => p.2.1.1) := hz.fst.fst
  have hk : Continuous (fun p : ℝ × Collision => p.2.1.2) := hz.fst.snd
  have hσ : Continuous (fun p : ℝ × Collision => p.2.2.val) :=
    continuous_subtype_val.comp hz.snd
  have hi : Continuous (fun p : ℝ × Collision =>
      inner ℝ p.2.1.2 p.2.2.val) := by
    apply Continuous.inner
    · exact hk
    · exact hσ
  have ha : Measurable (fun p : ℝ × Collision => angle p.2.1.2 p.2.2) :=
    Real.continuous_arccos.measurable.comp
      (hi.measurable.div hk.norm.measurable)
  have hzero : Measurable (fun _ : ℝ × Collision => (0 : ℝ)) :=
    measurable_const
  have hr : Measurable (fun p : ℝ × Collision => rateAt (power γ b) p.2) :=
    (hk.norm.measurable.pow_const γ).mul (hzero.max (hb.comp ha))
  have hp (k : ℝ × Collision → Vel) (hk' : Continuous k) :
      Measurable (fun p : ℝ × Collision =>
        pairValue (f p.1) p.2.1.1 (k p)) := by
    have hd : Continuous (fun p => (1/2 : ℝ) • k p) :=
      hk'.const_smul (1/2 : ℝ)
    exact (hf.comp (ht.prodMk (hc.add hd)).measurable).mul
      (hf.comp (ht.prodMk (hc.sub hd)).measurable)
  have hin : Measurable (fun p : ℝ × Collision => incoming (f p.1) p.2) :=
    hp _ hk
  have hout : Measurable (fun p : ℝ × Collision => outgoing (f p.1) p.2) :=
    hp _ (hk.norm.smul hσ)
  exact ⟨hr, hin, hout⟩

theorem collision_sigma_finite : SigmaFinite collisionLaw := by
  let area : Measure Direction := (volume : Measure Vel).toSphere
  letI : IsFiniteMeasure sphereLaw := by
    refine ⟨?_⟩
    change ((area univ)⁻¹ • area) univ < ⊤
    rw [Measure.smul_apply, smul_eq_mul]
    by_cases hzero : area univ = 0
    · simp [hzero]
    by_cases htop : area univ = ⊤
    · simp [htop]
    rw [ENNReal.inv_mul_cancel hzero htop]
    exact ENNReal.one_lt_top
  let B (n : ℕ) : Set Vel := Metric.closedBall 0 (n : ℝ)
  let A (n : ℕ) : Set Collision := (B n ×ˢ B n) ×ˢ (univ : Set Direction)
  have hfin (n : ℕ) : collisionLaw (A n) < ⊤ := by
    have hB : (volume : Measure Vel) (B n) < ⊤ :=
      (isCompact_closedBall (0 : Vel) (n : ℝ)).measure_lt_top
    change (((volume : Measure Vel).prod (volume : Measure Vel)).prod sphereLaw)
      ((B n ×ˢ B n) ×ˢ (univ : Set Direction)) < ⊤
    rw [Measure.prod_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top hB hB)
      (measure_lt_top sphereLaw univ)
  have hcover : (⋃ n, A n) = univ := by
    apply Set.eq_univ_of_forall
    intro z
    obtain ⟨n, hn⟩ := exists_nat_gt (max (dist z.1.1 0) (dist z.1.2 0))
    refine Set.mem_iUnion.mpr ⟨n, ?_⟩
    have h₁ : z.1.1 ∈ B n :=
      Metric.mem_closedBall.mpr ((le_max_left _ _).trans hn.le)
    have h₂ : z.1.2 ∈ B n :=
      Metric.mem_closedBall.mpr ((le_max_right _ _).trans hn.le)
    exact ⟨⟨h₁, h₂⟩, Set.mem_univ _⟩
  exact ⟨⟨⟨A, fun n => Set.mem_univ (A n), hfin, hcover⟩⟩⟩

end Kinetic
end
