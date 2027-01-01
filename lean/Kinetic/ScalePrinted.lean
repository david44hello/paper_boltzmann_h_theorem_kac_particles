module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.ScaleBound
public import Kinetic.ChainPrinted

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Printed

/-! Proposition 6.5(a) with a constant that depends only on `γ` and on the constant `C_b` of the kernel. -/

/-- One rotation system serves all curves of a kernel, for the function `b` or for the one with the two outgoing
directions added. -/
theorem lift_with {a : ℝ} {b c : ℝ → ℝ} (ha : 0 < a) (hu : a ≤ 4) (hb : Angular b) (ha' : Angular c) (hc : c = b ∨ c = folded b) (A : AngleFactor c)
    {μ : Measure ℝ} (hm : AngularMixture A.base μ) {T : ℝ} {f : Path} {U : Flux} (h : CurveB (power (-a) b) f U T) :
    ∃ (V : Flux) (hv : Measurable (Function.uncurry V)),
      (A.system hm a hv).compares f U b T ∧ (A.system hm a hv).continuity f T := by
  have prep : ∃ V : Flux, Measurable (Function.uncurry V) ∧
      ∀ᵐ τ ∂volume.restrict (Ioc 0 T), preparedAt a b c f U V τ := by
    rcases hc with e | e
    · subst e
      exact ⟨U,h.2.1,ae_of_all _ fun τ => ⟨le_rfl,le_rfl,fun _ _ hi => ⟨hi,rfl⟩⟩⟩
    subst e
    refine ⟨mergeFlux U,merge_measurable h.2.1,?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    have hf := h.1.2.2.1 τ ⟨hτ.1.le,hτ.2⟩
    have hc' := slice_measurable (measurable_cost (γ := -a) hb h.1.2.1 h.2.1) τ
    have hh := slice_measurable (measurable_heat (γ := -a) hb h.1.2.1) τ
    refine ⟨?_,?_,?_⟩
    · exact (lintegral_mono_ae (impact_regular.mono fun _ hz =>
        folded_cost hb (-a) U hf hz)).trans_eq (lintegral_merge hc')
    · exact ((lintegral_congr_ae (impact_regular.mono fun _ hz =>
        folded_heat hb (-a) f τ hz)).trans (lintegral_merge hh)).le
    · intro J he hi
      rw [merge_pairing U τ he]
      exact integral_merge hi
  letI := hm.finite
  obtain ⟨V,hv,hp⟩ := prep
  let P := A.system hm a hv
  have hw := A.compares hm hv h.1 hp
  have hx : ∀ᵐ τ ∂volume.restrict (Ioc 0 T), P.preservesAt U τ := by
    filter_upwards [hp,action_finite_ae hb h] with τ hτ hi
    exact A.transfer hm hv ha' h.1.2.1 hτ hi
  exact ⟨V,hv,hw,P.continuity_of_transfer ha hu hb h hw rfl hx⟩

/-- The estimate at one width, with the constant of the rotation system. -/
theorem scale_of_lift {a : ℝ} {b c : ℝ → ℝ} (ha : 0 < a) (hu : a ≤ 4) (hb : Angular b) (hca : Angular c) (hcb : c = b ∨ c = folded b) (A : AngleFactor c)
    {μ : Measure ℝ} (hm : AngularMixture A.base μ) {T : ℝ} {f : Path} (h : HSolB (power (-a) b) f T) {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T) :
    |entropy (smooth δ (f t)) - entropy (smooth δ (f s))| ≤
      Real.sqrt (actionConstant A.bound * preservationConstant A.bound) * (∫⁻ τ in Ioc s t, productionB (power (-a) b) (f τ)).toReal := by
  letI := hm.finite
  have hB0 : 0 ≤ preservationConstant A.bound := by unfold preservationConstant; positivity
  have hC0 := mul_nonneg (actionConstant_nonneg A.bound) hB0
  obtain ⟨hr,hp⟩ := sqrt_budget h.2.2.1
  have hmn := natural_measurable (γ := -a) hb.1 h.1.2.1
  obtain ⟨curve,cross⟩ := cross_natural _ _ _ h hmn hr hp
  obtain ⟨V,hv,hw,hcont⟩ := lift_with ha hu hb hca hcb A hm curve
  let S := A.system hm a hv
  have hfix := (S.fixed_with_absolute_convergence ha hu hb curve hw hcont hd hd').1 s t hs hst ht
  have hA := S.active_of_curve hb curve hw hs ht
  have hc := S.dissipation_budget hb curve hw cross hs ht
  obtain ⟨h₁,h₂⟩ := S.measurable_costs h.1.2.1
  let ν := (volume.restrict (Ioc s t)).prod (spinLaw μ)
  have hbound : ∀ᵐ z ∂ν, ‖S.J f δ z‖ ≤ Real.sqrt (actionConstant A.bound * preservationConstant A.bound) *
      (crossRoot (S.A f z) (S.D f z)).toReal := by
    filter_upwards [mixed_root_cases h₁ h₂ hA hc,Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem measurableSet_Ioc)] with z hz hτ
    have hf' := h.1.2.2.1 z.1 ⟨hs.trans hτ.1.le,hτ.2.trans ht⟩
    have := (width_work_result (S.weight z.2) ha hu (binary_integrable hf'.2.2.1)
      (binary_measurable hf'.1) (binary_nonneg hf'.2.1) (binary_even _)
      (family_slice S.measU z) hz.1 hz.2 (d := fun n : ℕ => δ/((n:ℝ)+1)) (fun n => by positivity)
      (shrink_limit δ)).1 0
    simp only [Nat.cast_zero,zero_add,div_one] at this
    exact work_sqrt_control hC0 this
  have hroot := mixed_root_finite h₁ h₂ hc
  have hrm : Measurable (fun z => crossRoot (S.A f z) (S.D f z)) := (h₁.mul h₂).pow_const _
  have hgi : Integrable (fun z => (crossRoot (S.A f z) (S.D f z)).toReal) ν :=
    integrable_toReal_of_lintegral_ne_top hrm.aemeasurable hroot.ne
  have hJi : Integrable (S.J f δ) ν :=
    (hgi.const_mul _).mono' (S.measurable_J h.1.2.1 hd).aestronglyMeasurable hbound
  have hint : |∫ τ in Ioc s t, ∫ r, S.J f δ (τ,r) ∂spinLaw μ| ≤
      Real.sqrt (actionConstant A.bound * preservationConstant A.bound) *
        ∫ z, (crossRoot (S.A f z) (S.D f z)).toReal ∂ν := by
    rw [← integral_prod _ hJi,← integral_const_mul,← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le (hgi.const_mul _) hbound
  have hfin : (∫⁻ τ in Ioc s t, productionB (power (-a) b) (f τ)) < ⊤ :=
    (lintegral_mono_set (Ioc_subset_Ioc hs ht)).trans_lt h.2.2.1
  have hle : (∫⁻ z, crossRoot (S.A f z) (S.D f z) ∂ν) ≤
      4 * ∫⁻ τ in Ioc s t, productionB (power (-a) b) (f τ) := by
    rw [lintegral_prod _ hrm.aemeasurable,← lintegral_const_mul' _ _ (by norm_num)]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc hs ht) hw,
      ae_restrict_mem measurableSet_Ioc] with τ hx hτ
    refine (root_product_lintegral (h₁.comp measurable_prodMk_left) (h₂.comp measurable_prodMk_left)).trans ?_
    have hf' := h.1.2.2.1 τ ⟨hs.trans hτ.1.le,hτ.2.trans ht⟩
    have e₁ : (∫⁻ z, heat (power (-a) b) f τ z ∂collisionLaw) = 4 * productionB (power (-a) b) (f τ) := by
      unfold productionB
      rw [ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
      rfl
    have e₂ : (∫⁻ z, cost (power (-a) b) f (naturalFlux (power (-a) b) f) τ z ∂collisionLaw) =
        4 * productionB (power (-a) b) (f τ) := by
      rw [← action_naturalFlux _ f τ hf'.2.1]
      unfold actionB
      rw [ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
      rfl
    have hx' := hx
    rw [e₁,e₂] at hx'
    calc _ ≤ crossRoot (4 * productionB (power (-a) b) (f τ)) (4 * productionB (power (-a) b) (f τ)) :=
          ENNReal.rpow_le_rpow (mul_le_mul hx'.1 hx'.2 bot_le bot_le) (by norm_num : (0:ℝ) ≤ 1/2)
      _ = _ := root_square _
  have hreal : (∫ z, (crossRoot (S.A f z) (S.D f z)).toReal ∂ν) ≤
      4 * (∫⁻ τ in Ioc s t, productionB (power (-a) b) (f τ)).toReal := by
    rw [integral_toReal hrm.aemeasurable (ae_lt_top hrm hroot.ne)]
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) hfin.ne) hle
    rw [ENNReal.toReal_mul] at this
    exact this
  rw [hfix,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 4),div_le_iff₀ (by norm_num)]
  refine hint.trans ((mul_le_mul_of_nonneg_left hreal (Real.sqrt_nonneg _)).trans (le_of_eq ?_))
  ring

/-- Proposition 6.5(a). The constant depends only on `γ` and, for the Boltzmann equation, on the constant `C_b` of the kernel. -/
def propScales : Prop :=
  ∀ γ : ℝ, -4 ≤ γ → γ < 0 →
    (∀ B : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ b, Angular b → Compared B b → ∀ f, Global γ (.boltzmann b) f →
      ∀ δ, 0 < δ → δ ≤ 1 → ∀ s t, 0 ≤ s → s < t →
        |entropy (smooth δ (f t)) - entropy (smooth δ (f s))| ≤ C * (∫⁻ τ in Ioc s t, productionB (power γ b) (f τ)).toReal) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f, Global γ .landau f → ∀ δ, 0 < δ → δ ≤ 1 → ∀ s t, 0 ≤ s → s < t →
      |entropy (smooth δ (f t)) - entropy (smooth δ (f s))| ≤ C * (∫⁻ τ in Ioc s t, productionL γ (f τ)).toReal

theorem prop_scales : propScales := by
  intro γ hl hg
  have ha : 0 < -γ := neg_pos.mpr hg
  have hu : -γ ≤ 4 := by linarith
  constructor
  · intro B
    refine ⟨Real.sqrt (actionConstant B * preservationConstant B),Real.sqrt_nonneg _,fun b hb hB f hf δ hd hd' s t hs hst => ?_⟩
    obtain ⟨hB1,c,hcb,b₀,han,hmo,hc⟩ := hB
    have hcm : Measurable c := by
      rcases hcb with e|e <;> rw [e]
      · exact hb.1
      · exact folded_meas hb.1
    have hca : Angular c := by
      refine ⟨hcm,?_,Or.inl ⟨b₀,B,hB1,han,hmo,hc⟩⟩
      rcases hcb with e|e <;> rw [e]
      · exact hb.2.1
      · exact fun _ hθ => folded_nonneg hb hθ
    obtain ⟨A,hAB,-,-⟩ := factor_with hB1 hcm han hmo hc
    obtain ⟨μ,hm⟩ := A.good.mixture
    have hsol : HSolB (power (- -γ) b) f t := by rw [neg_neg]; exact hf t (hs.trans_lt hst)
    have key := scale_of_lift ha hu hb hca hcb A hm hsol hd hd' hs hst le_rfl
    rw [hAB,neg_neg] at key
    exact key
  · obtain ⟨C,hC,h⟩ := scale_landau ha hu
    simp only [neg_neg] at h
    exact ⟨C,hC,fun f hf δ hd hd' s t hs hst => h t f (hs.trans_lt hst) (hf t (hs.trans_lt hst)) δ hd hd' s t hs hst le_rfl⟩

end Kinetic.Printed
end
