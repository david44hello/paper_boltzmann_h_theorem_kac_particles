module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.SuperCore

@[expose] public section
noncomputable section
open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal Topology NNReal
namespace Kinetic.Super.Flow

/-! ### One step of the chain -/

/-- If one law exceeds another one nowhere by more than `e`, then a part of it with at most the loss `e` lies below. -/
theorem accept {E : Type*} [MeasurableSpace E] {p q : Measure E} [IsFiniteMeasure p] [IsFiniteMeasure q] {e : ℝ≥0∞}
    (h : ∀ S, MeasurableSet S → p S ≤ q S + e) :
    ∃ a : E → ℝ≥0∞, Measurable a ∧ (∀ y, a y ≤ 1) ∧ (∀ S, MeasurableSet S → (∫⁻ y in S, a y ∂p) ≤ q S) ∧
      (∫⁻ y, (1 - a y) ∂p) ≤ e := by
  let d := q.rnDeriv p
  have hd : Measurable d := Measure.measurable_rnDeriv q p
  let a : E → ℝ≥0∞ := fun y => min 1 (d y)
  refine ⟨a,measurable_const.min hd,fun y => min_le_left _ _,fun S hS => ?_,?_⟩
  · refine (lintegral_mono fun y => min_le_right _ _).trans ?_
    exact Measure.setLIntegral_rnDeriv_le S
  · obtain ⟨N,hN,h₁,h₂⟩ := Measure.mutuallySingular_singularPart q p
    let S := {y | d y < 1} ∩ N
    have hS : MeasurableSet S := (measurableSet_lt hd measurable_const).inter hN
    have h₃ : (∫⁻ y, (1 - a y) ∂p) ≤ ∫⁻ y in S, (1 - d y) ∂p := by
      rw [← lintegral_indicator hS]
      refine lintegral_mono_ae ?_
      have : ∀ᵐ y ∂p, y ∈ N := by rw [ae_iff]; exact h₂
      filter_upwards [this] with y hy
      by_cases hc : d y < 1
      · rw [indicator_of_mem (show y ∈ S from ⟨hc,hy⟩)]
        simp only [a,min_eq_right hc.le,le_refl]
      · simp only [a,min_eq_left (not_lt.mp hc),tsub_self,zero_le]
    have h₄ : q S = ∫⁻ y in S, d y ∂p := by
      have h₅ := congrArg (fun μ : Measure E => μ S) (Measure.haveLebesgueDecomposition_add q p)
      simp only [Measure.add_apply,withDensity_apply _ hS] at h₅
      rw [h₅,measure_mono_null inter_subset_right h₁,zero_add]
    have h₆ : (∫⁻ y in S, d y ∂p) ≠ ⊤ := by rw [← h₄]; exact measure_ne_top _ _
    refine h₃.trans ?_
    rw [lintegral_sub hd h₆ ((ae_restrict_iff' hS).mpr (ae_of_all _ fun y hy => hy.1.le)),setLIntegral_one,← h₄]
    exact tsub_le_iff_left.mpr (h S hS)

/-- The uniform law on the unit interval. -/
def dice : Measure ℝ := volume.restrict (Icc 0 1)

instance : IsProbabilityMeasure dice := ⟨by simp [dice]⟩

theorem dice_win {x : ℝ≥0∞} (hx : x ≤ 1) : dice {r | ENNReal.ofReal r ≤ x} = x := by
  have hm : MeasurableSet {r : ℝ | ENNReal.ofReal r ≤ x} := measurableSet_le ENNReal.measurable_ofReal measurable_const
  have ht : x ≠ ⊤ := (hx.trans_lt ENNReal.one_lt_top).ne
  have h₁ : {r : ℝ | ENNReal.ofReal r ≤ x} ∩ Icc 0 1 = Icc 0 x.toReal := by
    ext r
    simp only [mem_inter_iff,mem_setOf_eq,mem_Icc]
    rw [ENNReal.ofReal_le_iff_le_toReal ht]
    have : x.toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hx)
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans this⟩⟩
  rw [dice,Measure.restrict_apply hm,h₁,Real.volume_Icc,sub_zero,ENNReal.ofReal_toReal ht]

theorem dice_lose {x : ℝ≥0∞} (hx : x ≤ 1) : dice {r | ¬ ENNReal.ofReal r ≤ x} = 1 - x := by
  have hm : MeasurableSet {r : ℝ | ENNReal.ofReal r ≤ x} := measurableSet_le ENNReal.measurable_ofReal measurable_const
  have := prob_compl_eq_one_sub (μ := dice) hm
  rw [dice_win hx] at this
  exact this

variable {m : ℕ}

/-- The next step: a velocity from the conditional law, and a smaller good set for the next position. -/
theorem step {J : Measure ((Fin m → ℝ) × (Fin m → ℝ))} [IsProbabilityMeasure J] {q : Measure (Fin m → ℝ)} [IsProbabilityMeasure q]
    {Δ : ℝ} {e : ℝ≥0∞} (h : ∀ S, MeasurableSet S → J.map (fun p => p.1 + Δ • p.2) S ≤ q S + e)
    {Ω : Type} [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ] {Y : Ω → Fin m → ℝ} (hY : Measurable Y)
    {B : Set Ω} (hB : MeasurableSet B) (hl : (ρ.restrict B).map Y ≤ J.fst) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (ρ' : Measure Ω') (π : Ω' → Ω) (v : Ω' → Fin m → ℝ) (B' : Set Ω'),
      IsProbabilityMeasure ρ' ∧ MeasurePreserving π ρ' ρ ∧ Measurable v ∧ MeasurableSet B' ∧
      (ρ'.restrict (π ⁻¹' B)).map (fun ω => (Y (π ω),v ω)) ≤ J ∧ (∀ ω, π ω ∉ B → v ω = 0) ∧
      (ρ'.restrict B').map (fun ω => Y (π ω) + Δ • v ω) ≤ q ∧ ρ' B'ᶜ ≤ ρ Bᶜ + e := by
  let E := Fin m → ℝ
  let f : E × E → E := fun p => p.1 + Δ • p.2
  have hf : Measurable f := measurable_fst.add (measurable_snd.const_smul Δ)
  have : IsProbabilityMeasure (J.map f) := inferInstance
  obtain ⟨a,ha,ha1,hq,he⟩ := accept h
  let κ : ProbabilityTheory.Kernel Ω (E × ℝ) := (J.condKernel.comap Y hY) ×ₖ ProbabilityTheory.Kernel.const Ω dice
  let ρ' : Measure (Ω × (E × ℝ)) := ρ ⊗ₘ κ
  have hint {H : Ω × (E × ℝ) → ℝ≥0∞} (hH : Measurable H) :
      (∫⁻ x, H x ∂ρ') = ∫⁻ ω, ∫⁻ v, ∫⁻ r, H (ω,(v,r)) ∂dice ∂(J.condKernel (Y ω)) ∂ρ := by
    simp only [ρ']
    rw [Measure.lintegral_compProd hH]
    refine lintegral_congr fun ω => ?_
    simp only [κ]
    rw [ProbabilityTheory.Kernel.prod_apply,ProbabilityTheory.Kernel.comap_apply,ProbabilityTheory.Kernel.const_apply]
    exact lintegral_prod _ (hH.comp measurable_prodMk_left).aemeasurable
  -- the law of position and velocity on the good set lies below the given law
  have hlow {H : E × E → ℝ≥0∞} (hH : Measurable H) :
      (∫⁻ ω in B, ∫⁻ v, H (Y ω,v) ∂(J.condKernel (Y ω)) ∂ρ) ≤ ∫⁻ p, H p ∂J := by
    have hK : Measurable fun y : E => ∫⁻ v, H (y,v) ∂(J.condKernel y) := hH.lintegral_kernel_prod_right'
    calc _ = ∫⁻ y, ∫⁻ v, H (y,v) ∂(J.condKernel y) ∂((ρ.restrict B).map Y) := (lintegral_map hK hY).symm
      _ ≤ ∫⁻ y, ∫⁻ v, H (y,v) ∂(J.condKernel y) ∂J.fst := lintegral_mono' hl le_rfl
      _ = ∫⁻ p, H p ∂(J.fst ⊗ₘ J.condKernel) := (Measure.lintegral_compProd hH).symm
      _ = _ := by rw [J.disintegrate J.condKernel]
  let π : Ω × (E × ℝ) → Ω := Prod.fst
  let u : Ω × (E × ℝ) → E := fun x => x.2.1
  let v : Ω × (E × ℝ) → E := (π ⁻¹' B).indicator u
  have hπ : Measurable π := measurable_fst
  have hu : Measurable u := measurable_fst.comp measurable_snd
  have hv : Measurable v := hu.indicator (hπ hB)
  let Y' : Ω × (E × ℝ) → E := fun x => Y (π x) + Δ • v x
  have hY' : Measurable Y' := (hY.comp hπ).add (hv.const_smul Δ)
  let W : Set (Ω × (E × ℝ)) := {x | ENNReal.ofReal x.2.2 ≤ a (Y' x)}
  have hW : MeasurableSet W :=
    measurableSet_le (ENNReal.measurable_ofReal.comp (measurable_snd.comp measurable_snd)) (ha.comp hY')
  have hvB {x} (hx : x ∈ π ⁻¹' B) : v x = x.2.1 := indicator_of_mem hx u
  -- integrals over the part of the good set
  have hgood {H : E × E → ℝ≥0∞} (hH : Measurable H) (w : E × E → Set ℝ)
      (hw : MeasurableSet {x : (E × E) × ℝ | x.2 ∈ w x.1}) :
      (∫⁻ x, (π ⁻¹' B).indicator (fun x => (w (Y x.1,x.2.1)).indicator (fun _ => H (Y x.1,x.2.1)) x.2.2) x ∂ρ') ≤
        ∫⁻ p, dice (w p) * H p ∂J := by
    have hws (p) : MeasurableSet (w p) := hw.preimage measurable_prodMk_left
    have hm₁ : Measurable fun x : (E × E) × ℝ => (w x.1).indicator (fun _ => H x.1) x.2 := by
      have : (fun x : (E × E) × ℝ => (w x.1).indicator (fun _ => H x.1) x.2) =
          {x : (E × E) × ℝ | x.2 ∈ w x.1}.indicator fun x => H x.1 := by
        funext x; rfl
      rw [this]
      exact (hH.comp measurable_fst).indicator hw
    have hm₂ : Measurable fun x : Ω × (E × ℝ) => (w (Y x.1,x.2.1)).indicator (fun _ => H (Y x.1,x.2.1)) x.2.2 :=
      hm₁.comp (((hY.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd))
    have hm₃ : Measurable fun p : E × E => dice (w p) * H p := (measurable_measure_prodMk_left hw).mul hH
    rw [hint (hm₂.indicator (hπ hB))]
    refine le_trans (le_of_eq ?_) (hlow hm₃)
    rw [← lintegral_indicator hB]
    refine lintegral_congr fun ω => ?_
    by_cases hω : ω ∈ B
    · rw [indicator_of_mem hω]
      refine lintegral_congr fun v' => ?_
      have : ∀ r, (π ⁻¹' B).indicator (fun x : Ω × (E × ℝ) => (w (Y x.1,x.2.1)).indicator (fun _ => H (Y x.1,x.2.1)) x.2.2) (ω,(v',r)) =
          (w (Y ω,v')).indicator (fun _ => H (Y ω,v')) r := fun r => indicator_of_mem (show (ω,(v',r)) ∈ π ⁻¹' B from hω) _
      simp_rw [this]
      rw [lintegral_indicator (hws _),setLIntegral_const,mul_comm]
    · rw [indicator_of_notMem hω]
      have : ∀ v' r, (π ⁻¹' B).indicator (fun x : Ω × (E × ℝ) => (w (Y x.1,x.2.1)).indicator (fun _ => H (Y x.1,x.2.1)) x.2.2) (ω,(v',r)) = 0 :=
        fun v' r => indicator_of_notMem (show (ω,(v',r)) ∉ π ⁻¹' B from hω) _
      simp_rw [this]
      simp
  have hwin : MeasurableSet {x : (E × E) × ℝ | x.2 ∈ {r | ENNReal.ofReal r ≤ a (f x.1)}} :=
    measurableSet_le (ENNReal.measurable_ofReal.comp measurable_snd) (ha.comp (hf.comp measurable_fst))
  refine ⟨Ω × (E × ℝ),inferInstance,ρ',π,v,π ⁻¹' B ∩ W,inferInstance,⟨hπ,?_⟩,hv,(hπ hB).inter hW,?_,fun ω hω =>
    indicator_of_notMem (s := π ⁻¹' B) hω u,?_,?_⟩
  · exact Measure.fst_compProd ρ κ
  · refine Measure.le_iff.mpr fun S hS => ?_
    have hg : Measurable fun x => (Y (π x),v x) := (hY.comp hπ).prodMk hv
    rw [Measure.map_apply hg hS,Measure.restrict_apply (hg hS)]
    have h₁ := hgood (H := S.indicator 1) (measurable_one.indicator hS) (fun _ => univ) (by simp)
    simp only [measure_univ,one_mul,lintegral_indicator_one hS] at h₁
    refine le_trans ?_ h₁
    rw [← lintegral_indicator_one ((hg hS).inter (hπ hB))]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ π ⁻¹' B
    · rw [indicator_of_mem hx,indicator_of_mem (mem_univ _)]
      by_cases hs : (Y (π x),v x) ∈ S
      · rw [hvB hx] at hs
        rw [indicator_of_mem (show (Y x.1,x.2.1) ∈ S from hs)]
        exact indicator_le (fun _ _ => le_rfl) _
      · rw [indicator_of_notMem (fun h' : x ∈ (fun x => (Y (π x),v x)) ⁻¹' S ∩ π ⁻¹' B => hs h'.1)]; exact bot_le
    · rw [indicator_of_notMem (fun h' : x ∈ (fun x => (Y (π x),v x)) ⁻¹' S ∩ π ⁻¹' B => hx h'.2)]; exact bot_le
  · refine Measure.le_iff.mpr fun S hS => ?_
    rw [Measure.map_apply hY' hS,Measure.restrict_apply (hY' hS)]
    have h₁ := hgood (H := (f ⁻¹' S).indicator 1) (measurable_one.indicator (hf hS)) (fun p => {r | ENNReal.ofReal r ≤ a (f p)}) hwin
    have h₂ : (∫⁻ p, dice {r | ENNReal.ofReal r ≤ a (f p)} * (f ⁻¹' S).indicator 1 p ∂J) = ∫⁻ y in S, a y ∂(J.map f) := by
      rw [setLIntegral_map hS ha hf,← lintegral_indicator (hf hS)]
      refine lintegral_congr fun p => ?_
      rw [dice_win (ha1 _)]
      by_cases hp : p ∈ f ⁻¹' S
      · simp [indicator_of_mem hp]
      · simp [indicator_of_notMem hp]
    rw [h₂] at h₁
    refine le_trans ?_ (h₁.trans (hq S hS))
    rw [← lintegral_indicator_one ((hY' hS).inter ((hπ hB).inter hW))]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ Y' ⁻¹' S ∩ (π ⁻¹' B ∩ W)
    · obtain ⟨x₁,x₂,x₃⟩ := hx
      have e₁ : Y' x = f (Y x.1,x.2.1) := by change Y (π x) + Δ • v x = _; rw [hvB x₂]
      rw [indicator_of_mem (show x ∈ Y' ⁻¹' S ∩ (π ⁻¹' B ∩ W) from ⟨x₁,x₂,x₃⟩),indicator_of_mem x₂,
        indicator_of_mem (show x.2.2 ∈ {r | ENNReal.ofReal r ≤ a (f (Y x.1,x.2.1))} by rw [← e₁]; exact x₃),
        indicator_of_mem (show (Y x.1,x.2.1) ∈ f ⁻¹' S by change f _ ∈ S; rw [← e₁]; exact x₁)]
      exact le_rfl
    · rw [indicator_of_notMem hx]; exact bot_le
  · have h₀ : (π ⁻¹' B ∩ W)ᶜ ⊆ π ⁻¹' Bᶜ ∪ (π ⁻¹' B ∩ Wᶜ) := by
      intro x hx
      by_cases hb : x ∈ π ⁻¹' B
      · exact Or.inr ⟨hb,fun h' => hx ⟨hb,h'⟩⟩
      · exact Or.inl hb
    refine (measure_mono h₀).trans ((measure_union_le _ _).trans (add_le_add ?_ ?_))
    · have : ρ'.map π = ρ := Measure.fst_compProd ρ κ
      rw [← this,Measure.map_apply hπ hB.compl]
    · have hlos : MeasurableSet {x : (E × E) × ℝ | x.2 ∈ {r | ¬ ENNReal.ofReal r ≤ a (f x.1)}} := hwin.compl
      have h₁ := hgood (H := 1) measurable_one (fun p => {r | ¬ ENNReal.ofReal r ≤ a (f p)}) hlos
      have h₂ : (∫⁻ p, dice {r | ¬ ENNReal.ofReal r ≤ a (f p)} * (1 : E × E → ℝ≥0∞) p ∂J) = ∫⁻ y, (1 - a y) ∂(J.map f) := by
        rw [lintegral_map (f := fun y => 1 - a y) (measurable_const.sub ha) hf]
        refine lintegral_congr fun p => ?_
        rw [dice_lose (ha1 _),Pi.one_apply,mul_one]
      rw [h₂] at h₁
      refine le_trans ?_ (h₁.trans he)
      rw [← lintegral_indicator_one ((hπ hB).inter hW.compl)]
      refine lintegral_mono fun x => ?_
      by_cases hx : x ∈ π ⁻¹' B ∩ Wᶜ
      · obtain ⟨x₂,x₃⟩ := hx
        have e₁ : Y' x = f (Y x.1,x.2.1) := by change Y (π x) + Δ • v x = _; rw [hvB x₂]
        rw [indicator_of_mem (show x ∈ π ⁻¹' B ∩ Wᶜ from ⟨x₂,x₃⟩),indicator_of_mem x₂,
          indicator_of_mem (show x.2.2 ∈ {r | ¬ ENNReal.ofReal r ≤ a (f (Y x.1,x.2.1))} by rw [← e₁]; exact x₃)]
        exact le_rfl
      · rw [indicator_of_notMem hx]; exact bot_le

end Kinetic.Super.Flow
end
