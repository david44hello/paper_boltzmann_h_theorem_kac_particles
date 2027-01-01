module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.AngularMoment
public import Kinetic.Model

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic


def deflectionAngle (p : ℝ) := Real.arccos (1 - 2 * p)

theorem deflectionAngle_meas : Measurable deflectionAngle := by
  unfold deflectionAngle
  fun_prop

theorem deflectionAngle_mem {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
    deflectionAngle p ∈ Ioo 0 Real.pi :=
  ⟨Real.arccos_pos.mpr (by linarith [hp.1]), Real.arccos_lt_pi.mpr (by linarith [hp.2])⟩

theorem deflectionAngle_mono : Monotone deflectionAngle :=
  fun _ _ h => Real.antitone_arccos (by linarith)

theorem deflectionAngle_sq {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
    4*p ≤ deflectionAngle p ^ 2 := by
  have h : 1 - Real.arccos (1 - 2*p)^2/2 ≤ Real.cos (Real.arccos (1 - 2*p)) :=
    Real.one_sub_sq_div_two_le_cos
  rw [Real.cos_arccos (by linarith [hp.2]) (by linarith [hp.1])] at h
  unfold deflectionAngle
  linarith

structure BaseAngular (b : ℝ → ℝ) : Prop where
  meas : Measurable b
  nonneg : ∀ θ, 0 ≤ b θ
  anti : AntitoneOn b (Ioo 0 Real.pi)
  moment : angularMoment b 2 < ⊤

theorem choose_base {b : ℝ → ℝ} (hb : ComparableAngular b) :
    ∃ b₀ : ℝ → ℝ, ∃ B : ℝ, BaseAngular b₀ ∧ 1 ≤ B ∧
      ∀ θ ∈ Ioo 0 Real.pi, b₀ θ / B ≤ b θ ∧ b θ ≤ B * b₀ θ := by
  obtain ⟨g,B,hB,hg,hg',hc⟩ := hb
  let I := Ioo (0:ℝ) Real.pi
  let f := I.indicator g
  have hf (θ) (hθ : θ ∈ I) : f θ = g θ := Set.indicator_of_mem hθ _
  have hm : Measurable f := by
    refine measurable_of_restrict_of_restrict_compl (s := I) measurableSet_Ioo ?_ ?_
    · have ha : Antitone (I.domRestrict f) := by
        intro x y h
        change f y ≤ f x
        rw [hf _ y.property,hf _ x.property]
        exact hg x.property y.property h
      exact ha.measurable
    · have he : Iᶜ.domRestrict f = fun _ => 0 := by
        funext x
        exact Set.indicator_of_notMem x.property _
      rw [he]
      exact measurable_const
  have hp (θ) : 0 ≤ f θ := by
    by_cases hθ : θ ∈ I
    · rw [hf _ hθ]
      exact (hc _ hθ).1
    · exact le_of_eq (Set.indicator_of_notMem hθ g).symm
  have ha : AntitoneOn f I := by
    intro x hx y hy h
    rw [hf _ hy,hf _ hx]
    exact hg hx hy h
  have he : angularMoment f 2 = angularMoment g 2 := by
    apply setLIntegral_congr_fun measurableSet_Ioo
    intro θ hθ
    simp only [hf _ hθ]
  refine ⟨f,B,⟨hm,hp,ha,he.trans_lt hg'⟩,hB,?_⟩
  intro θ hθ
  rw [hf _ hθ]
  exact (hc θ hθ).2

end Kinetic
end
