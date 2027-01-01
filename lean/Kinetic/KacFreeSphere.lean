module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.GrazeSphere
public import Kinetic.KacLawCut

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac.Free

theorem unit_len (σ : Direction) : ‖σ.val‖ = 1 := mem_sphere_zero_iff_norm.mp σ.property

/-- The directions with a null set are those with a null cone. -/
theorem cone_null {E : Set Direction} (hE : MeasurableSet E) :
    sphereLaw E = 0 ↔ volume {v : Vel | v ≠ 0 ∧ unitDir v ∈ E} = 0 := by
  let area : Measure Direction := (volume : Measure Vel).toSphere
  have hS : sphereLaw E = (area univ)⁻¹ * area E := rfl
  have hprob : sphereLaw univ = 1 := sphere_univ
  have hS1 : (area univ)⁻¹ * area univ = 1 := hprob
  have ha0 : area univ ≠ 0 := fun h => by simp [h] at hS1
  have hat : area univ ≠ ⊤ := fun h => by simp [h] at hS1
  have h₁ : sphereLaw E = 0 ↔ area E = 0 := by
    rw [hS,mul_eq_zero]
    exact or_iff_right (ENNReal.inv_ne_zero.mpr hat)
  let cone : Set Vel := {v : Vel | v ≠ 0 ∧ unitDir v ∈ E}
  have hc : MeasurableSet cone := (measurableSet_singleton (0:Vel)).compl.inter (unitDir_meas hE)
  have h₂ : volume cone = (area.prod (Measure.volumeIoiPow 2)) (E ×ˢ univ) := by
    have h₃ := sphere_polar (cone.indicator 1) (measurable_one.indicator hc)
    rw [lintegral_indicator_one hc] at h₃
    rw [h₃,← lintegral_indicator_one (hE.prod MeasurableSet.univ)]
    refine lintegral_congr fun z => ?_
    have hr : 0 < z.2.val := z.2.property
    have hv : z.2.val • z.1.val ≠ 0 := smul_ne_zero hr.ne' (by
      intro h0
      have := unit_len z.1
      rw [h0,norm_zero] at this
      exact zero_ne_one this)
    have hu : unitDir (z.2.val • z.1.val) = z.1 := by
      apply Subtype.ext
      change unitVel (z.2.val • z.1.val) = z.1.val
      rw [unitVel,if_neg hv,norm_smul,unit_len,mul_one,Real.norm_of_nonneg hr.le,smul_smul,
        inv_mul_cancel₀ hr.ne',one_smul]
    by_cases hz : z.1 ∈ E
    · rw [indicator_of_mem (show z.2.val • z.1.val ∈ cone from ⟨hv,by rw [hu]; exact hz⟩),
        indicator_of_mem (show z ∈ E ×ˢ univ from ⟨hz,mem_univ _⟩)]
      rfl
    · rw [indicator_of_notMem (fun h : z.2.val • z.1.val ∈ cone => hz (by rw [← hu]; exact h.2)),
        indicator_of_notMem (fun h : z ∈ E ×ˢ univ => hz h.1)]
  have hpos : (Measure.volumeIoiPow 2) univ ≠ 0 := by
    intro h0
    have h₃ := sphere_polar (fun _ => 1) measurable_const
    rw [lintegral_const,lintegral_const,← univ_prod_univ,Measure.prod_prod,h0,mul_zero,mul_zero,one_mul] at h₃
    exact (Measure.measure_univ_ne_zero.mpr (NeZero.ne (volume : Measure Vel))) h₃
  rw [h₁]
  change _ ↔ volume cone = 0
  rw [h₂,Measure.prod_prod,mul_eq_zero]
  exact (or_iff_left hpos).symm

/-- On almost every ray almost every point avoids a null set. -/
theorem ray_null {N : Set Vel} (hN : MeasurableSet N) (h : volume N = 0) :
    ∀ᵐ e ∂sphereLaw, volume {ρ : ℝ | 0 < ρ ∧ ρ • e.val ∈ N} = 0 := by
  let area : Measure Direction := (volume : Measure Vel).toSphere
  have h₁ := sphere_polar (N.indicator 1) (measurable_one.indicator hN)
  rw [lintegral_indicator_one hN,h] at h₁
  have hm : Measurable (fun z : Direction × Ioi (0:ℝ) => N.indicator (1 : Vel → ℝ≥0∞) (z.2.val • z.1.val)) :=
    (measurable_one.indicator hN).comp (by fun_prop)
  rw [eq_comm,lintegral_eq_zero_iff hm] at h₁
  have h₂ := Measure.ae_ae_of_ae_prod h₁
  have h₃ : ∀ᵐ e ∂area, volume {ρ : ℝ | 0 < ρ ∧ ρ • e.val ∈ N} = 0 := by
    filter_upwards [h₂] with e he
    let Z : Set (Ioi (0:ℝ)) := {ρ | ρ.val • e.val ∈ N}
    have hZm : MeasurableSet Z := by
      have : Measurable fun ρ : Ioi (0:ℝ) => ρ.val • e.val := by fun_prop
      exact this hN
    have hZ : (Measure.volumeIoiPow 2) Z = 0 := by
      refine measure_mono_null (fun ρ hρ => ?_) (ae_iff.mp he)
      change ¬ (N.indicator (1 : Vel → ℝ≥0∞) (ρ.val • e.val) = 0)
      rw [indicator_of_mem (show ρ.val • e.val ∈ N from hρ)]
      exact one_ne_zero
    have hac : (Measure.comap Subtype.val (volume : Measure ℝ) : Measure (Ioi (0:ℝ))) ≪ Measure.volumeIoiPow 2 := by
      unfold Measure.volumeIoiPow
      refine withDensity_absolutelyContinuous' (by fun_prop) (ae_of_all _ fun ρ => ?_)
      have : (0:ℝ) < ρ.val := ρ.property
      exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    have h₄ := hac hZ
    rw [Measure.comap_apply _ Subtype.val_injective (fun s hs => (MeasurableEmbedding.subtype_coe
      measurableSet_Ioi).measurableSet_image.mpr hs) _ hZm] at h₄
    refine measure_mono_null (fun ρ hρ => ?_) h₄
    exact ⟨⟨ρ,hρ.1⟩,hρ.2,rfl⟩
  exact Measure.ae_smul_measure h₃ _

/-- Archimedes: the height of a direction avoids null sets. -/
theorem height_null (e : Direction) {Z : Set ℝ} (hZ : MeasurableSet Z) (h : volume Z = 0) :
    sphereLaw {σ | inner ℝ e.val σ.val ∈ Z} = 0 := by
  have he0 : e.val ≠ 0 := fun h0 => by
    have := unit_len e
    rw [h0,norm_zero] at this
    exact zero_ne_one this
  let gg : ℝ → ℝ := fun θ => (Real.cos ⁻¹' Z).indicator (fun _ => 1) θ
  have hcm : MeasurableSet (Real.cos ⁻¹' Z) := Real.measurable_cos hZ
  have h₁ := Graze.sphere_angle (g := gg) (measurable_const.indicator hcm)
    (fun θ => indicator_nonneg (fun _ _ => zero_le_one) θ) he0
  have hcos (σ : Direction) : Real.cos (angle e.val σ) = inner ℝ e.val σ.val := by
    have hb := abs_le.mp (abs_real_inner_le_norm e.val σ.val)
    rw [unit_len,unit_len,mul_one] at hb
    rw [angle,unit_len,div_one,Real.cos_arccos hb.1 hb.2]
  have hS : MeasurableSet {σ : Direction | inner ℝ e.val σ.val ∈ Z} := by
    have : Measurable fun σ : Direction => inner ℝ e.val σ.val := by fun_prop
    exact this hZ
  have h₂ : (∫⁻ σ, ENNReal.ofReal (gg (angle e.val σ)) ∂sphereLaw) = sphereLaw {σ | inner ℝ e.val σ.val ∈ Z} := by
    rw [← lintegral_indicator_one hS]
    refine lintegral_congr fun σ => ?_
    by_cases hσ : inner ℝ e.val σ.val ∈ Z
    · rw [indicator_of_mem (show σ ∈ {σ : Direction | inner ℝ e.val σ.val ∈ Z} from hσ)]
      simp only [gg]
      rw [indicator_of_mem (show angle e.val σ ∈ Real.cos ⁻¹' Z by rw [mem_preimage,hcos]; exact hσ)]
      simp
    · rw [indicator_of_notMem (show σ ∉ {σ : Direction | inner ℝ e.val σ.val ∈ Z} from hσ)]
      simp only [gg]
      rw [indicator_of_notMem (show angle e.val σ ∉ Real.cos ⁻¹' Z by rw [mem_preimage,hcos]; exact hσ)]
      simp
  rw [← h₂,h₁]
  have h₃ := lintegral_image_eq_lintegral_abs_deriv_mul (s := Ioo (0:ℝ) Real.pi) (f := Real.cos)
    (f' := fun θ => -Real.sin θ) measurableSet_Ioo (fun θ _ => (Real.hasDerivAt_cos θ).hasDerivWithinAt)
    (Real.injOn_cos.mono Ioo_subset_Icc_self) (Z.indicator 1)
  have h₄ : (∫⁻ x in Real.cos '' Ioo (0:ℝ) Real.pi, Z.indicator (1 : ℝ → ℝ≥0∞) x) = 0 := by
    refine le_antisymm ((setLIntegral_le_lintegral _ _).trans ?_) bot_le
    rw [lintegral_indicator_one hZ,h]
  rw [h₄] at h₃
  refine le_antisymm (le_trans (setLIntegral_mono' measurableSet_Ioo fun θ hθ => ?_) h₃.symm.le) bot_le
  have hs : 0 < Real.sin θ := Real.sin_pos_of_mem_Ioo hθ
  simp only [gg]
  by_cases hz : Real.cos θ ∈ Z
  · rw [indicator_of_mem (show θ ∈ Real.cos ⁻¹' Z from hz),indicator_of_mem hz,abs_neg,abs_of_pos hs]
    simp only [Pi.one_apply,mul_one,one_mul]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · rw [indicator_of_notMem (show θ ∉ Real.cos ⁻¹' Z from hz)]
    simp

/-- One direction is a null set. -/
theorem point_null (e : Direction) (c : ℝ) : sphereLaw {σ | inner ℝ e.val σ.val = c} = 0 :=
  height_null e (measurableSet_singleton c) (by simp)

/-- The point on the sphere with the diameter from zero to `d`. -/
def thales (d : Vel) (σ : Direction) : Vel := (1/2:ℝ) • (d + ‖d‖ • σ.val)

/-- The half-angle map: if the chords avoid a set in almost every direction, then almost every point of the
sphere does. -/
theorem thales_null {d : Vel} (hd : d ≠ 0) {N : Set Vel} (hN : MeasurableSet N)
    (h : sphereLaw {e | 0 < inner ℝ e.val d ∧ (inner ℝ e.val d : ℝ) • e.val ∈ N} = 0) :
    sphereLaw {σ | thales d σ ∈ N} = 0 := by
  let E : Set Direction := {e | 0 < inner ℝ e.val d ∧ (inner ℝ e.val d : ℝ) • e.val ∈ N}
  have hEm : MeasurableSet E := by
    have h₁ : Measurable fun e : Direction => (inner ℝ e.val d : ℝ) := by fun_prop
    have h₂ : Measurable fun e : Direction => (inner ℝ e.val d : ℝ) • e.val := h₁.smul measurable_subtype_coe
    exact (measurableSet_lt measurable_const h₁).inter (h₂ hN)
  let S : Set Direction := {σ | thales d σ ∈ N}
  have hthm : Measurable (thales d) := by unfold thales; fun_prop
  have hSm : MeasurableSet S := hthm hN
  let dd := unitDir d
  have hn : 0 < ‖d‖ := norm_pos_iff.mpr hd
  have hdd : d = ‖d‖ • dd.val := by
    change d = ‖d‖ • unitVel d
    rw [unitVel,if_neg hd,smul_smul,mul_inv_cancel₀ hn.ne',one_smul]
  let T (x : Vel) : Vel := (2 * inner ℝ x dd.val : ℝ) • x - (‖x‖^2) • dd.val
  have hT : Differentiable ℝ T := by
    unfold T
    exact ((((differentiable_id.inner ℝ (differentiable_const _)).const_mul 2).smul differentiable_id)).sub
      ((differentiable_id.norm_sq ℝ).smul_const _)
  have hcone := (cone_null hEm).mp h
  have himg := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero (volume : Measure Vel)
    (s := {v : Vel | v ≠ 0 ∧ unitDir v ∈ E}) hT.differentiableOn hcone
  let S' : Set Direction := S ∩ {σ | inner ℝ dd.val σ.val ≠ -1}
  have hS'm : MeasurableSet S' := by
    have h₁ : Measurable fun σ : Direction => (inner ℝ dd.val σ.val : ℝ) := by fun_prop
    exact hSm.inter (h₁ (measurableSet_singleton (-1:ℝ))).compl
  have hS' : sphereLaw S' = 0 := by
    rw [cone_null hS'm]
    refine measure_mono_null (fun v hv => ?_) himg
    obtain ⟨hv0,hvS,hvm⟩ := hv
    let σ := unitDir v
    have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    have hvσ : v = ‖v‖ • σ.val := by
      change v = ‖v‖ • unitVel v
      rw [unitVel,if_neg hv0,smul_smul,mul_inv_cancel₀ hvn.ne',one_smul]
    let c : ℝ := inner ℝ dd.val σ.val
    have hc1 : -1 < c := by
      have := (abs_le.mp (abs_real_inner_le_norm dd.val σ.val)).1
      rw [unit_len,unit_len,mul_one] at this
      exact lt_of_le_of_ne this (Ne.symm hvm)
    let s : Vel := dd.val + σ.val
    have hs2 : ‖s‖^2 = 2*(1+c) := by
      simp only [s,norm_add_sq_real,unit_len]
      ring
    have hs0 : 0 < ‖s‖ := by
      rcases (norm_nonneg s).eq_or_lt with h0|h0
      · rw [← h0] at hs2
        norm_num at hs2
        linarith
      · exact h0
    have hs : s ≠ 0 := norm_pos_iff.mp hs0
    have hsd : inner ℝ s dd.val = 1+c := by
      simp only [s,inner_add_left,real_inner_self_eq_norm_sq,unit_len]
      rw [real_inner_comm]
      ring
    let e := unitDir s
    have hev : e.val = ‖s‖⁻¹ • s := by
      change unitVel s = _
      rw [unitVel,if_neg hs]
    have hed : (inner ℝ e.val d : ℝ) = ‖d‖ * (‖s‖⁻¹ * (1+c)) := by
      rw [hev]
      nth_rewrite 1 [hdd]
      rw [inner_smul_left,inner_smul_right,hsd]
      simp only [conj_trivial]
      ring
    have hchord : (inner ℝ e.val d : ℝ) • e.val = thales d σ := by
      rw [hed,hev,smul_smul,thales]
      have h₁ : ‖d‖ * (‖s‖⁻¹ * (1+c)) * ‖s‖⁻¹ = ‖d‖/2 := by
        have : (1+c) = ‖s‖^2/2 := by linarith
        rw [this]
        field_simp
      have h₂ : d + ‖d‖ • σ.val = ‖d‖ • s := by
        simp only [s]
        rw [smul_add,← hdd]
      rw [h₁,h₂,smul_smul]
      congr 1
      ring
    have heE : e ∈ E := by
      refine ⟨?_,?_⟩
      · rw [hed]
        have : 0 < 1+c := by linarith
        positivity
      · rw [hchord]
        exact hvS
    -- the preimage under the quadratic map
    refine ⟨Real.sqrt ‖v‖ • e.val,⟨?_,?_⟩,?_⟩
    · have he : e.val ≠ 0 := fun h0 => by
        have := unit_len e
        rw [h0,norm_zero] at this
        exact zero_ne_one this
      exact smul_ne_zero (Real.sqrt_pos.mpr hvn).ne' he
    · have hq : 0 < Real.sqrt ‖v‖ := Real.sqrt_pos.mpr hvn
      have : unitDir (Real.sqrt ‖v‖ • e.val) = e := by
        apply Subtype.ext
        change unitVel (Real.sqrt ‖v‖ • e.val) = e.val
        have he : e.val ≠ 0 := fun h0 => by
          have := unit_len e
          rw [h0,norm_zero] at this
          exact zero_ne_one this
        rw [unitVel,if_neg (smul_ne_zero hq.ne' he),norm_smul,unit_len,mul_one,Real.norm_of_nonneg hq.le,smul_smul,
          inv_mul_cancel₀ hq.ne',one_smul]
      change unitDir (Real.sqrt ‖v‖ • e.val) ∈ E
      rw [this]
      exact heE
    · have hq2 : Real.sqrt ‖v‖ * Real.sqrt ‖v‖ = ‖v‖ := Real.mul_self_sqrt hvn.le
      have h₁ : T (Real.sqrt ‖v‖ • e.val) = ‖v‖ • ((2 * inner ℝ e.val dd.val : ℝ) • e.val - dd.val) := by
        simp only [T,norm_smul,unit_len,mul_one,Real.norm_of_nonneg (Real.sqrt_nonneg ‖v‖),
          Real.sq_sqrt hvn.le,inner_smul_left,conj_trivial,smul_sub,smul_smul]
        congr 2
        calc 2 * (Real.sqrt ‖v‖ * inner ℝ e.val dd.val) * Real.sqrt ‖v‖ =
              (Real.sqrt ‖v‖ * Real.sqrt ‖v‖) * (2 * inner ℝ e.val dd.val) := by ring
          _ = _ := by rw [hq2]
      have h₂ : (2 * inner ℝ e.val dd.val : ℝ) • e.val - dd.val = σ.val := by
        have h₃ : (inner ℝ e.val dd.val : ℝ) = ‖s‖⁻¹ * (1+c) := by
          rw [hev,inner_smul_left,hsd]
          simp
        rw [h₃,hev,smul_smul]
        have h₄ : 2 * (‖s‖⁻¹ * (1+c)) * ‖s‖⁻¹ = 1 := by
          have : (1+c) = ‖s‖^2/2 := by linarith
          rw [this]
          field_simp
        rw [h₄,one_smul]
        simp only [s]
        abel
      change T (Real.sqrt ‖v‖ • e.val) = v
      rw [h₁,h₂]
      exact hvσ.symm
  refine measure_mono_null (fun σ hσ => ?_) (measure_union_null hS' (point_null dd (-1)))
  by_cases hm : inner ℝ dd.val σ.val = -1
  · exact Or.inr hm
  · exact Or.inl ⟨hσ,hm⟩

end Kinetic.Kac.Free
end
