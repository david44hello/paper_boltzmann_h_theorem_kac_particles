module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacHardJacobi
public import Kinetic.GrazeSphere

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac.Hard
open Weak

/-- The directions that are neither grazing nor nearly opposite. -/
def mid (k : Vel) (σ : Direction) : Prop := |inner ℝ k σ.val| ≤ (1/2) * ‖k‖

theorem mid_angle {k : Vel} (hk : k ≠ 0) (σ : Direction) : mid k σ ↔ angle k σ ∈ Icc (Real.pi/3) (2*Real.pi/3) := by
  have hn : 0 < ‖k‖ := norm_pos_iff.mpr hk
  have hσ : ‖σ.val‖ = 1 := mem_sphere_zero_iff_norm.mp σ.property
  have hb : |inner ℝ k σ.val / ‖k‖| ≤ 1 := by
    rw [abs_div,abs_of_pos hn,div_le_one hn]
    have := abs_real_inner_le_norm k σ.val
    rwa [hσ,mul_one] at this
  have hb' := abs_le.mp hb
  have hc : Real.cos (angle k σ) = inner ℝ k σ.val / ‖k‖ := Real.cos_arccos hb'.1 hb'.2
  have h3 : Real.cos (2*Real.pi/3) = -(1/2) := by
    rw [show 2*Real.pi/3 = Real.pi - Real.pi/3 by ring,Real.cos_pi_sub,Real.cos_pi_div_three]
  have hp := Real.pi_pos
  have ha : angle k σ ∈ Icc 0 Real.pi := ⟨Real.arccos_nonneg _,Real.arccos_le_pi _⟩
  have hm : mid k σ ↔ |Real.cos (angle k σ)| ≤ 1/2 := by
    rw [hc,abs_div,abs_of_pos hn,div_le_iff₀ hn]
    rfl
  rw [hm,abs_le]
  constructor
  · rintro ⟨h₁,h₂⟩
    constructor
    · by_contra h
      have := Real.cos_lt_cos_of_nonneg_of_le_pi ha.1 (by linarith) (not_le.mp h)
      rw [Real.cos_pi_div_three] at this
      linarith
    · by_contra h
      have := Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) ha.2 (not_le.mp h)
      rw [h3] at this
      linarith
  · rintro ⟨h₁,h₂⟩
    constructor
    · have := Real.cos_le_cos_of_nonneg_of_le_pi ha.1 (by linarith) h₂
      rwa [h3] at this
    · have := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) ha.2 h₁
      rwa [Real.cos_pi_div_three] at this

theorem mid_meas : MeasurableSet {x : Vel × Direction | mid x.1 x.2} := by
  have h₁ : Measurable fun x : Vel × Direction => |inner ℝ x.1 x.2.val| := by fun_prop
  have h₂ : Measurable fun x : Vel × Direction => (1/2:ℝ) * ‖x.1‖ := by fun_prop
  exact measurableSet_le h₁ h₂

/-- They are half of all directions. -/
theorem mid_half {k : Vel} (hk : k ≠ 0) : sphereLaw {σ | mid k σ} = ENNReal.ofReal (1/2) := by
  let I := Icc (Real.pi/3) (2*Real.pi/3)
  have hp := Real.pi_pos
  have hIs : I ⊆ Ioo 0 Real.pi := fun θ hθ => ⟨by linarith [hθ.1],by linarith [hθ.2]⟩
  have h := Graze.sphere_angle (g := I.indicator fun _ => 1) (measurable_const.indicator measurableSet_Icc)
    (fun θ => indicator_nonneg (fun _ _ => zero_le_one) θ) hk
  have hms : MeasurableSet {σ | mid k σ} := mid_meas.preimage measurable_prodMk_left
  have h₁ : sphereLaw {σ | mid k σ} = ∫⁻ σ, ENNReal.ofReal (I.indicator (fun _ => (1:ℝ)) (angle k σ)) ∂sphereLaw := by
    rw [← lintegral_indicator_one hms]
    refine lintegral_congr fun σ => ?_
    by_cases hm : mid k σ
    · rw [indicator_of_mem (show σ ∈ {σ | mid k σ} from hm),indicator_of_mem ((mid_angle hk σ).mp hm)]
      simp
    · rw [indicator_of_notMem (show σ ∉ {σ | mid k σ} from hm),indicator_of_notMem (fun h' => hm ((mid_angle hk σ).mpr h'))]
      simp
  have h₂ : (∫⁻ θ in Ioo 0 Real.pi, ENNReal.ofReal (I.indicator (fun _ => (1:ℝ)) θ * Real.sin θ / 2)) = ENNReal.ofReal (1/2) := by
    have h₃ : (∫⁻ θ in Ioo 0 Real.pi, ENNReal.ofReal (I.indicator (fun _ => (1:ℝ)) θ * Real.sin θ / 2)) =
        ∫⁻ θ in I, ENNReal.ofReal (Real.sin θ / 2) := by
      rw [← lintegral_indicator measurableSet_Ioo,← lintegral_indicator measurableSet_Icc]
      refine lintegral_congr fun θ => ?_
      by_cases hθ : θ ∈ I
      · rw [indicator_of_mem (hIs hθ),indicator_of_mem hθ,indicator_of_mem (show θ ∈ Icc _ _ from hθ),one_mul]
      · rw [indicator_of_notMem (show θ ∉ Icc (Real.pi/3) (2*Real.pi/3) from hθ)]
        by_cases hθ' : θ ∈ Ioo 0 Real.pi
        · rw [indicator_of_mem hθ',indicator_of_notMem hθ]
          simp
        · rw [indicator_of_notMem hθ']
    have hi : IntegrableOn (fun θ => Real.sin θ / 2) I := (Real.continuous_sin.div_const 2).continuousOn.integrableOn_Icc
    rw [h₃,← ofReal_integral_eq_lintegral_ofReal hi ((ae_restrict_mem measurableSet_Icc).mono fun θ hθ => by
      have := Real.sin_nonneg_of_nonneg_of_le_pi (hIs hθ).1.le (hIs hθ).2.le
      simp only [Pi.zero_apply]
      positivity)]
    congr 1
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by linarith),intervalIntegral.integral_div,integral_sin,
      Real.cos_pi_div_three,show 2*Real.pi/3 = Real.pi - Real.pi/3 by ring,Real.cos_pi_sub,Real.cos_pi_div_three]
    norm_num
  rw [h₁,← h₂]
  exact h

theorem opposite_law : MeasurePreserving (dirMap (LinearIsometryEquiv.neg ℝ)) sphereLaw sphereLaw := direction_preserving _

/-- Few collisions of one particle lead into a small set. -/
theorem bad_small (v : Vel) {S : Set Vel} (hS : MeasurableSet S) :
    ((volume : Measure Vel).prod sphereLaw) {x | x.1 ≠ v ∧ mid (v-x.1) x.2 ∧
      (struck v x.2 x.1 ∈ S ∨ struck v (dirMap (LinearIsometryEquiv.neg ℝ) x.2) x.1 ∈ S)} ≤ 32 * volume S := by
  let := sphere_prob
  let B : Set (Vel × Direction) := {x | x.1 ≠ v ∧ mid (v-x.1) x.2 ∧
    (struck v x.2 x.1 ∈ S ∨ struck v (dirMap (LinearIsometryEquiv.neg ℝ) x.2) x.1 ∈ S)}
  have hs : Measurable fun x : Vel × Direction => struck v x.2 x.1 := by unfold struck; fun_prop
  have hs' : Measurable fun x : Vel × Direction => struck v (dirMap (LinearIsometryEquiv.neg ℝ) x.2) x.1 :=
    hs.comp (measurable_fst.prodMk ((dirMap_continuous _).measurable.comp measurable_snd))
  have hB : MeasurableSet B := by
    have h₁ : MeasurableSet {x : Vel × Direction | mid (v-x.1) x.2} :=
      mid_meas.preimage (by fun_prop : Measurable fun x : Vel × Direction => (v-x.1,x.2))
    have h₂ : MeasurableSet {x : Vel × Direction | x.1 ≠ v} := (measurableSet_singleton v).compl.preimage measurable_fst
    exact h₂.inter (h₁.inter ((hs hS).union (hs' hS)))
  change ((volume : Measure Vel).prod sphereLaw) B ≤ _
  rw [Measure.prod_apply_symm hB]
  calc _ ≤ ∫⁻ _, 32 * volume S ∂sphereLaw := by
        refine lintegral_mono fun σ => ?_
        have hsub : (fun w => (w,σ)) ⁻¹' B ⊆ (frank v σ ∩ struck v σ ⁻¹' S) ∪
            (frank v (dirMap (LinearIsometryEquiv.neg ℝ) σ) ∩ struck v (dirMap (LinearIsometryEquiv.neg ℝ) σ) ⁻¹' S) := by
          rintro w ⟨h₁,h₂,h₃⟩
          have h₄ := abs_le.mp h₂
          rcases h₃ with h₃|h₃
          · exact Or.inl ⟨⟨h₁,h₄.2⟩,h₃⟩
          · refine Or.inr ⟨⟨h₁,?_⟩,h₃⟩
            change inner ℝ (v-w) (-σ.val) ≤ _
            rw [inner_neg_right]
            linarith [h₄.1]
        refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add (struck_small v σ hS)
          (struck_small v _ hS)).trans (le_of_eq ?_)))
        rw [← add_mul]
        norm_num
    _ = _ := by simp

end Kinetic.Kac.Hard
end
