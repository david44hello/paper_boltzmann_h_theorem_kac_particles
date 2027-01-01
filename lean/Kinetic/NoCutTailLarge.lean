module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacHardHeavy
public import Kinetic.NoCutCore
public import Kinetic.StabilityResult

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.NoCut
open Weak Kinetic.Kac Kinetic.Kac.Hard

variable {γ : ℝ} {b : ℝ → ℝ}

/-! ### Large values of a density and the production, for all kernels of the class -/

/-- A band of angles. -/
def band (α : ℝ) (k : Vel) (σ : Direction) : Prop := angle k σ ∈ Icc (α/2) α

theorem band_meas (α : ℝ) {X : Type*} [MeasurableSpace X] {p : X → Vel} {q : X → Direction} (hp : Measurable p) (hq : Measurable q) :
    MeasurableSet {x | band α (p x) (q x)} := by
  have h₀ := Kinetic.angle_meas.comp (hp.prodMk hq)
  have h : Measurable fun x => angle (p x) (q x) := h₀
  exact h measurableSet_Icc

theorem band_law {α : ℝ} (hα : 0 < α) (hα' : α ≤ Real.pi/2) : ∃ q : ℝ, 0 < q ∧ q ≤ 1 ∧
    ∀ k : Vel, k ≠ 0 → sphereLaw {σ | band α k σ} = ENNReal.ofReal q := by
  let := sphere_prob
  have hp := Real.pi_pos
  let I := Icc (α/2) α
  let Q := ∫⁻ θ in Ioo 0 Real.pi, ENNReal.ofReal (I.indicator (fun _ => (1:ℝ)) θ * Real.sin θ / 2)
  have hall (k : Vel) (hk : k ≠ 0) : sphereLaw {σ | band α k σ} = Q := by
    have h := Graze.sphere_angle (g := I.indicator fun _ => 1) (measurable_const.indicator measurableSet_Icc)
      (fun θ => indicator_nonneg (fun _ _ => zero_le_one) θ) hk
    have hms : MeasurableSet {σ | band α k σ} := band_meas α (p := fun _ => k) (q := fun σ => σ) measurable_const measurable_id
    refine Eq.trans ?_ h
    rw [← lintegral_indicator_one hms]
    refine lintegral_congr fun σ => ?_
    by_cases hm : band α k σ
    · rw [indicator_of_mem (show σ ∈ {σ | band α k σ} from hm),indicator_of_mem (show angle k σ ∈ I from hm)]
      simp
    · rw [indicator_of_notMem (show σ ∉ {σ | band α k σ} from hm),indicator_of_notMem (show angle k σ ∉ I from hm)]
      simp
  obtain ⟨k₀,hk₀⟩ := exists_ne (0:Vel)
  have hQ1 : Q ≤ 1 := by rw [← hall k₀ hk₀]; exact prob_le_one
  have hQ0 : 0 < Q := by
    have hsub : Ioo (α/2) α ⊆ Ioo 0 Real.pi := fun θ hθ => ⟨by linarith [hθ.1],by linarith [hθ.2]⟩
    refine lt_of_lt_of_le ?_ (lintegral_mono_set hsub)
    have hms : Measurable fun θ => ENNReal.ofReal (I.indicator (fun _ => (1:ℝ)) θ * Real.sin θ / 2) :=
      (((measurable_const.indicator measurableSet_Icc).mul Real.measurable_sin).div_const 2).ennreal_ofReal
    rw [setLIntegral_pos_iff hms]
    have hs : Ioo (α/2) α ⊆ Function.support (fun θ => ENNReal.ofReal (I.indicator (fun _ => (1:ℝ)) θ * Real.sin θ / 2)) ∩ Ioo (α/2) α := by
      refine fun θ hθ => ⟨?_,hθ⟩
      have h₁ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi (hsub hθ).1 (hsub hθ).2
      rw [Function.mem_support,indicator_of_mem (show θ ∈ I from ⟨hθ.1.le,hθ.2.le⟩)]
      exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    refine lt_of_lt_of_le ?_ (measure_mono hs)
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (by linarith)
  have hQt : Q ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hQ1
  refine ⟨Q.toReal,ENNReal.toReal_pos hQ0.ne' hQt,?_,fun k hk => by rw [hall k hk,ENNReal.ofReal_toReal hQt]⟩
  have := ENNReal.toReal_mono ENNReal.one_ne_top hQ1
  rwa [ENNReal.toReal_one] at this

/-- The cosine on the band stays away from one. -/
theorem band_cos {α : ℝ} (hα : 0 < α) (hα' : α ≤ Real.pi/2) : ∃ κ : ℝ, 0 ≤ κ ∧ κ < 1 ∧ ∀ (k : Vel) (σ : Direction),
    band α k σ → |inner ℝ k σ.val| ≤ κ * ‖k‖ := by
  have hp := Real.pi_pos
  refine ⟨Real.cos (α/2),Real.cos_nonneg_of_mem_Icc ⟨by linarith,by linarith⟩,?_,fun k σ h => ?_⟩
  · rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) (by linarith)
  · by_cases hk : k = 0
    · simp [hk]
    have hn : 0 < ‖k‖ := norm_pos_iff.mpr hk
    have hσ : ‖σ.val‖ = 1 := mem_sphere_zero_iff_norm.mp σ.property
    have hb : |inner ℝ k σ.val / ‖k‖| ≤ 1 := by
      rw [abs_div,abs_of_pos hn,div_le_one hn]
      have := abs_real_inner_le_norm k σ.val
      rwa [hσ,mul_one] at this
    have hb' := abs_le.mp hb
    have hc : Real.cos (angle k σ) = inner ℝ k σ.val / ‖k‖ := Real.cos_arccos hb'.1 hb'.2
    have h₁ : Real.cos (angle k σ) ≤ Real.cos (α/2) := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [h.2]) h.1
    have h₂ : 0 ≤ Real.cos (angle k σ) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [h.1],by linarith [h.2]⟩
    rw [hc] at h₁ h₂
    rw [abs_of_nonneg (by rwa [le_div_iff₀ hn,zero_mul] at h₂)]
    rwa [div_le_iff₀ hn] at h₁

/-- The partners for which the collision is not grazing in the direction `σ`. -/
def frankAt (κ : ℝ) (v : Vel) (σ : Direction) : Set Vel := {w | w ≠ v ∧ inner ℝ (v-w) σ.val ≤ κ * ‖v-w‖}

theorem frankAt_meas (κ : ℝ) (v : Vel) (σ : Direction) : MeasurableSet (frankAt κ v σ) := by
  have h₁ : Measurable fun w : Vel => inner ℝ (v-w) σ.val := by fun_prop
  have h₂ : Measurable fun w : Vel => κ * ‖v-w‖ := by fun_prop
  exact (measurableSet_singleton v).compl.inter (measurableSet_le h₁ h₂)

theorem struck_injAt {κ : ℝ} (hκ : κ < 1) (v : Vel) (σ : Direction) : InjOn (struck v σ) (frankAt κ v σ) := by
  have hσ : ‖σ.val‖ = 1 := mem_sphere_zero_iff_norm.mp σ.property
  have key (w : Vel) (hw : w ∈ frankAt κ v σ) :
      ‖v-w‖ = ‖(2:ℝ) • (struck v σ w - v)‖^2 / (2 * inner ℝ ((2:ℝ) • (struck v σ w - v)) σ.val) ∧
      v - w = ‖v-w‖ • σ.val - (2:ℝ) • (struck v σ w - v) := by
    have hk : 0 < ‖v-w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw.1.symm)
    have e : (2:ℝ) • (struck v σ w - v) = ‖v-w‖ • σ.val - (v-w) := by simp only [struck]; module
    have h₁ : inner ℝ ((2:ℝ) • (struck v σ w - v)) σ.val = ‖v-w‖ - inner ℝ (v-w) σ.val := by
      rw [e,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hσ]
      ring
    have h₂ : ‖(2:ℝ) • (struck v σ w - v)‖^2 = 2 * ‖v-w‖ * (‖v-w‖ - inner ℝ (v-w) σ.val) := by
      rw [e,norm_sub_sq_real,norm_smul,Real.norm_of_nonneg hk.le,hσ,real_inner_smul_left,real_inner_comm]
      ring
    have h₃ : 0 < ‖v-w‖ - inner ℝ (v-w) σ.val := by nlinarith [hw.2]
    refine ⟨?_,by rw [e]; module⟩
    rw [h₁,h₂]
    field_simp
  intro w hw w' hw' he
  obtain ⟨a₂,a₃⟩ := key w hw
  obtain ⟨b₂,b₃⟩ := key w' hw'
  rw [he] at a₂ a₃
  have hn : ‖v-w‖ = ‖v-w'‖ := a₂.trans b₂.symm
  rw [hn] at a₃
  have : v - w = v - w' := a₃.trans b₃.symm
  exact sub_right_injective this

/-- Few partners lead into a small set. -/
theorem struck_smallAt {κ : ℝ} (hκ : κ < 1) (v : Vel) (σ : Direction) {S : Set Vel} (hS : MeasurableSet S) :
    volume (frankAt κ v σ ∩ struck v σ ⁻¹' S) ≤ ENNReal.ofReal (8/(1-κ)) * volume S := by
  have h1 : 0 < 1-κ := by linarith
  let c := (1-κ)/8
  have hc : 0 < c := by positivity
  let L (w : Vel) : Vel →L[ℝ] Vel :=
    (1/2:ℝ) • (ContinuousLinearMap.id ℝ Vel - (innerSL ℝ (‖v-w‖⁻¹ • (v-w))).smulRight σ.val)
  have hL (w : Vel) (hw : w ∈ frankAt κ v σ) : ENNReal.ofReal c ≤ ENNReal.ofReal |(L w).det| := by
    refine ENNReal.ofReal_le_ofReal ?_
    have hk : 0 < ‖v-w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw.1.symm)
    have h₁ : (L w).det = (1/8) * (1 - inner ℝ (‖v-w‖⁻¹ • (v-w)) σ.val) := by
      have h₂ := det_rank_one (‖v-w‖⁻¹ • (v-w)) σ.val
      change LinearMap.det ((1/2:ℝ) • ((ContinuousLinearMap.id ℝ Vel -
        (innerSL ℝ (‖v-w‖⁻¹ • (v-w))).smulRight σ.val : Vel →L[ℝ] Vel) : Vel →ₗ[ℝ] Vel)) = _
      rw [LinearMap.det_smul]
      change (1/2:ℝ)^(Module.finrank ℝ Vel) * (ContinuousLinearMap.id ℝ Vel -
        (innerSL ℝ (‖v-w‖⁻¹ • (v-w))).smulRight σ.val).det = _
      rw [h₂,show Module.finrank ℝ Vel = 3 by simp]
      norm_num
    have h₃ : inner ℝ (‖v-w‖⁻¹ • (v-w)) σ.val ≤ κ := by
      rw [real_inner_smul_left,inv_mul_le_iff₀ hk]
      linarith [hw.2]
    rw [h₁,abs_of_nonneg (by linarith)]
    simp only [c]
    linarith
  have hm : Measurable (struck v σ) := by unfold struck; fun_prop
  have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (frankAt_meas κ v σ)
    (fun w hw => (struck_deriv hw.1 σ).hasFDerivWithinAt) (struck_injAt hκ v σ) (S.indicator fun _ => 1)
  have h₁ : (∫⁻ w in struck v σ '' frankAt κ v σ, S.indicator (fun _ => 1) w) ≤ volume S := by
    refine (setLIntegral_le_lintegral _ _).trans (le_of_eq ?_)
    rw [lintegral_indicator hS]
    simp
  have h₂ : ENNReal.ofReal c * volume (frankAt κ v σ ∩ struck v σ ⁻¹' S) ≤
      ∫⁻ w in frankAt κ v σ, ENNReal.ofReal |(L w).det| * S.indicator (fun _ => 1) (struck v σ w) := by
    have h₃ : volume (frankAt κ v σ ∩ struck v σ ⁻¹' S) = ∫⁻ w in frankAt κ v σ, S.indicator (fun _ => 1) (struck v σ w) := by
      have e : (fun w => S.indicator (fun _ => (1:ℝ≥0∞)) (struck v σ w)) = (struck v σ ⁻¹' S).indicator fun _ => 1 := rfl
      rw [e,lintegral_indicator (hm hS),lintegral_one,Measure.restrict_apply_univ,
        Measure.restrict_apply (hm hS),inter_comm]
    rw [h₃,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact setLIntegral_mono' (frankAt_meas κ v σ) fun w hw => mul_le_mul_of_nonneg_right (hL w hw) (by positivity)
  have h₄ := h₂.trans (h.symm.trans_le h₁)
  have h₅ : ENNReal.ofReal (8/(1-κ)) * ENNReal.ofReal c = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity),show 8/(1-κ) * c = 1 by simp only [c]; field_simp,ENNReal.ofReal_one]
  calc _ = ENNReal.ofReal (8/(1-κ)) * (ENNReal.ofReal c * volume (frankAt κ v σ ∩ struck v σ ⁻¹' S)) := by rw [← mul_assoc,h₅,one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left h₄ (by positivity)

/-- Few collisions of one particle lead into a small set. -/
theorem bad_band (α : ℝ) {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ < 1)
    (hκb : ∀ (k : Vel) (σ : Direction), band α k σ → |inner ℝ k σ.val| ≤ κ * ‖k‖) (v : Vel) {S : Set Vel} (hS : MeasurableSet S) :
    ((volume : Measure Vel).prod sphereLaw) {x | x.1 ≠ v ∧ band α (v-x.1) x.2 ∧
      (struck v x.2 x.1 ∈ S ∨ struck v (dirMap (LinearIsometryEquiv.neg ℝ) x.2) x.1 ∈ S)} ≤ ENNReal.ofReal (16/(1-κ)) * volume S := by
  let := sphere_prob
  have h1 : 0 < 1-κ := by linarith
  let B : Set (Vel × Direction) := {x | x.1 ≠ v ∧ band α (v-x.1) x.2 ∧
    (struck v x.2 x.1 ∈ S ∨ struck v (dirMap (LinearIsometryEquiv.neg ℝ) x.2) x.1 ∈ S)}
  have hs : Measurable fun x : Vel × Direction => struck v x.2 x.1 := by unfold struck; fun_prop
  have hs' : Measurable fun x : Vel × Direction => struck v (dirMap (LinearIsometryEquiv.neg ℝ) x.2) x.1 :=
    hs.comp (measurable_fst.prodMk ((dirMap_continuous _).measurable.comp measurable_snd))
  have hB : MeasurableSet B := by
    have h₁ : MeasurableSet {x : Vel × Direction | band α (v-x.1) x.2} :=
      band_meas α (p := fun x : Vel × Direction => v-x.1) (q := fun x => x.2) (by fun_prop) measurable_snd
    have h₂ : MeasurableSet {x : Vel × Direction | x.1 ≠ v} := (measurableSet_singleton v).compl.preimage measurable_fst
    exact h₂.inter (h₁.inter ((hs hS).union (hs' hS)))
  change ((volume : Measure Vel).prod sphereLaw) B ≤ _
  rw [Measure.prod_apply_symm hB]
  calc _ ≤ ∫⁻ _, ENNReal.ofReal (16/(1-κ)) * volume S ∂sphereLaw := by
        refine lintegral_mono fun σ => ?_
        have hsub : (fun w => (w,σ)) ⁻¹' B ⊆ (frankAt κ v σ ∩ struck v σ ⁻¹' S) ∪
            (frankAt κ v (dirMap (LinearIsometryEquiv.neg ℝ) σ) ∩ struck v (dirMap (LinearIsometryEquiv.neg ℝ) σ) ⁻¹' S) := by
          rintro w ⟨h₁,h₂,h₃⟩
          have h₄ := abs_le.mp (hκb _ _ h₂)
          rcases h₃ with h₃|h₃
          · exact Or.inl ⟨⟨h₁,h₄.2⟩,h₃⟩
          · refine Or.inr ⟨⟨h₁,?_⟩,h₃⟩
            change inner ℝ (v-w) (-σ.val) ≤ _
            rw [inner_neg_right]
            linarith [h₄.1]
        refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add (struck_smallAt hκ1 v σ hS)
          (struck_smallAt hκ1 v _ hS)).trans (le_of_eq ?_)))
        rw [← add_mul,← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 2
        ring
    _ = _ := by simp

/-- Lemma 13.4 for a kernel that is bounded from below on a band of angles. -/
theorem large_values_band (hγ : 0 ≤ γ) (hbm : Measurable b) {α cb : ℝ} (hα : 0 < α) (hα' : α ≤ Real.pi/2) (hcb : 0 < cb)
    (hbb : ∀ θ ∈ Icc (α/2) α, cb ≤ b θ) (M H : ℝ) : ∃ K, 1 ≤ K ∧ ∃ C, 0 < C ∧ ∀ f, Admissible f →
    mass f = 1 → mass f + energy f ≤ M → EntropyFinite f → entropy f ≤ H →
    (∫⁻ v in {v | K < f v}, ENNReal.ofReal (f v * Real.log (f v))) ≤ ENNReal.ofReal C * productionB (power γ b) f := by
  let := sphere_prob
  obtain ⟨q,hq0,hq1,hqb⟩ := band_law hα hα'
  obtain ⟨κ,hκ0,hκ1,hκb⟩ := band_cos hα hα'
  obtain ⟨k,hk⟩ := (((entropyLevel_limit M H).eventually (gt_mem_nhds (show (0:ℝ) < 1/8 by norm_num))).and
    (eventually_ge_atTop 1)).exists
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk.2
  let K₀ : ℝ := 2*k
  have hK₀ : 0 < K₀ := by positivity
  let R : ℝ := 2 * Real.sqrt (max M 1)
  have hR : 0 < R := by positivity
  have hR2 : 4*M ≤ R^2 := by
    simp only [R,mul_pow,Real.sq_sqrt (zero_le_one.trans (le_max_right M 1))]
    linarith [le_max_left M 1]
  let β := (volume (Metric.closedBall (0:Vel) R)).toReal
  have hβf : volume (Metric.closedBall (0:Vel) R) ≠ ⊤ := measure_closedBall_lt_top.ne
  have hβ0 : 0 ≤ β := ENNReal.toReal_nonneg
  let m₀ : ℝ := 1/(4*(β+1))
  have hm₀ : 0 < m₀ := by positivity
  let η : ℝ := 1/(4*K₀)
  have hη : 0 < η := by positivity
  let β₁ := (volume (Metric.ball (0:Vel) 1)).toReal
  have hβ₁0 : 0 ≤ β₁ := ENNReal.toReal_nonneg
  let r : ℝ := min 1 (η/(4*(β₁+1)))
  have hr : 0 < r := lt_min one_pos (by positivity)
  have hr1 : r ≤ 1 := min_le_left _ _
  have hball (v : Vel) : volume (Metric.ball v r) ≤ ENNReal.ofReal (η/4) := by
    rw [Measure.addHaar_ball _ _ hr.le,show Module.finrank ℝ Vel = 3 by simp,
      ← ENNReal.ofReal_toReal (measure_ball_lt_top (x := (0:Vel)) (r := 1)).ne,← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h₁ : r^3 ≤ r := by nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hr1),sq_nonneg r]
    have h₂ : r ≤ η/(4*(β₁+1)) := min_le_right _ _
    calc r^3 * β₁ ≤ (η/(4*(β₁+1))) * (β₁+1) := mul_le_mul (h₁.trans h₂) (by linarith) hβ₁0 (by positivity)
      _ = η/4 := by field_simp
  let K₁ : ℝ := 64/((1-κ)*q*η)
  have h1κ : 0 < 1-κ := by linarith
  have hK₁ : 0 < K₁ := by positivity
  let K : ℝ := max 1 (max (2*K₁^2/m₀) ((K₁^2/m₀)^2))
  let ρ : ℝ := cb * r^γ
  have hρ : 0 < ρ := mul_pos hcb (Real.rpow_pos_of_pos hr γ)
  let C : ℝ := 4 * (ρ * (m₀/4) * (q*η/2))⁻¹
  have hC : 0 < C := by positivity
  refine ⟨K,le_max_left _ _,C,hC,fun f hf hf1 hfM hfe hfH => ?_⟩
  have hfT := tame_of_entropy hf hfM hfe hfH
  have hfi := hf.2.2.1
  have hfm := hf.1
  -- most partners are ordinary
  let W : Set Vel := {w | ‖w‖ ≤ R ∧ m₀ ≤ f w ∧ f w ≤ K₀}
  have hWm : MeasurableSet W := (measurableSet_le measurable_norm measurable_const).inter
    ((measurableSet_le measurable_const hfm).inter (measurableSet_le hfm measurable_const))
  have hWη : ENNReal.ofReal η ≤ volume W := by
    have hWfin : volume W ≠ ⊤ := ne_top_of_le_ne_top hβf (measure_mono fun w hw => mem_closedBall_zero_iff.mpr hw.1)
    have hpt (w : Vel) : f w ≤ W.indicator f w + ‖w‖^2 * f w / R^2 + 2 * excess k f w +
        (Metric.closedBall (0:Vel) R).indicator (fun _ => m₀) w := by
      have h₀ := hf.2.1 w
      have h₁ : 0 ≤ ‖w‖^2 * f w / R^2 := by positivity
      have h₂ := excess_nn (k:ℝ) f w
      have h₃ : 0 ≤ (Metric.closedBall (0:Vel) R).indicator (fun _ => m₀) w := indicator_nonneg (fun _ _ => hm₀.le) w
      have h₄ : 0 ≤ W.indicator f w := indicator_nonneg (fun w _ => hf.2.1 w) w
      by_cases a₁ : ‖w‖ ≤ R
      swap
      · have : f w ≤ ‖w‖^2 * f w / R^2 := by
          rw [le_div_iff₀ (by positivity)]
          have : R^2 ≤ ‖w‖^2 := pow_le_pow_left₀ hR.le (not_le.mp a₁).le 2
          nlinarith
        linarith
      by_cases a₂ : m₀ ≤ f w
      swap
      · rw [indicator_of_mem (mem_closedBall_zero_iff.mpr a₁)] at h₃ ⊢
        linarith [not_le.mp a₂]
      by_cases a₃ : f w ≤ K₀
      swap
      · have h₅ : f w - k ≤ excess k f w := le_max_left _ _
        have : K₀ < f w := not_le.mp a₃
        simp only [K₀] at this
        linarith
      · rw [indicator_of_mem (show w ∈ W from ⟨a₁,a₂,a₃⟩)] at h₄ ⊢
        linarith
    have i₁ : Integrable (W.indicator f) := hfi.indicator hWm
    have i₂ : Integrable (fun w => ‖w‖^2 * f w / R^2) := hf.2.2.2.div_const _
    have i₃ : Integrable (fun w => 2 * excess k f w) := (excess_int hf (Nat.cast_nonneg k)).const_mul 2
    have i₄ : Integrable ((Metric.closedBall (0:Vel) R).indicator fun _ => m₀) :=
      (integrableOn_const hβf : IntegrableOn (fun _ : Vel => m₀) (Metric.closedBall (0:Vel) R)).integrable_indicator
        measurableSet_closedBall
    have i₁₂ : Integrable (fun w => W.indicator f w + ‖w‖^2 * f w / R^2) := i₁.add i₂
    have i₁₃ : Integrable (fun w => W.indicator f w + ‖w‖^2 * f w / R^2 + 2 * excess k f w) := i₁₂.add i₃
    have hint := integral_mono hfi (i₁₃.add i₄) hpt
    have e : (∫ w, (W.indicator f w + ‖w‖^2 * f w / R^2 + 2 * excess k f w +
        (Metric.closedBall (0:Vel) R).indicator (fun _ => m₀) w)) =
        (∫ w in W, f w) + energy f / R^2 + 2 * (∫ w, excess k f w) + β * m₀ := by
      rw [integral_add i₁₃ i₄,integral_add i₁₂ i₃,integral_add i₁ i₂,integral_indicator hWm,integral_div,integral_const_mul,
        integral_indicator measurableSet_closedBall,setIntegral_const]
      rfl
    change (∫ v, f v) ≤ ∫ w, (W.indicator f w + ‖w‖^2 * f w / R^2 + 2 * excess k f w +
        (Metric.closedBall (0:Vel) R).indicator (fun _ => m₀) w) at hint
    rw [e] at hint
    have b₁ : energy f / R^2 ≤ 1/4 := by
      rw [div_le_iff₀ (by positivity)]
      have := mass_nn hf
      linarith
    have b₂ : (∫ w, excess k f w) ≤ 1/8 := (hfT.high k).trans hk.1.le
    have b₃ : β * m₀ ≤ 1/4 := by
      simp only [m₀]
      rw [mul_one_div,div_le_iff₀ (by positivity)]
      linarith
    have b₄ : (∫ w in W, f w) ≤ K₀ * (volume W).toReal := by
      have := setIntegral_mono_on hfi.integrableOn (integrableOn_const hWfin) hWm (fun w (hw : w ∈ W) => hw.2.2)
      rwa [setIntegral_const,smul_eq_mul,mul_comm] at this
    have b₅ : (1:ℝ) ≤ (∫ w in W, f w) + energy f / R^2 + 2 * (∫ w, excess k f w) + β * m₀ := hf1 ▸ hint
    rw [ENNReal.ofReal_le_iff_le_toReal hWfin]
    simp only [η]
    rw [div_le_iff₀ (by positivity)]
    linarith
  -- few values are large
  let S : Set Vel := {v | K₁ < f v}
  have hSm : MeasurableSet S := measurableSet_lt measurable_const hfm
  have hSv : volume S ≤ ENNReal.ofReal (1/K₁) := by
    have h₁ := mul_meas_ge_le_lintegral (μ := (volume : Measure Vel)) hfm.ennreal_ofReal (ENNReal.ofReal K₁)
    rw [← ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ hf.2.1),show (∫ v, f v) = 1 from hf1,ENNReal.ofReal_one] at h₁
    rw [ENNReal.ofReal_div_of_pos hK₁,ENNReal.ofReal_one,ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hK₁).ne')
      (Or.inl ENNReal.ofReal_ne_top),mul_comm]
    have h₂ : S ⊆ {v | ENNReal.ofReal K₁ ≤ ENNReal.ofReal (f v)} := fun v hv => ENNReal.ofReal_le_ofReal (le_of_lt hv)
    exact (mul_le_mul_of_nonneg_left (measure_mono h₂) (by positivity)).trans h₁
  -- the good collisions of one particle
  let N (σ : Direction) := dirMap (LinearIsometryEquiv.neg ℝ) σ
  have hs : Measurable fun x : Vel × (Vel × Direction) => struck x.1 x.2.2 x.2.1 := by unfold struck; fun_prop
  have hs' : Measurable fun x : Vel × (Vel × Direction) => struck x.1 (N x.2.2) x.2.1 := by
    have : Measurable fun x : Vel × (Vel × Direction) => (x.1,(x.2.1,N x.2.2)) :=
      measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk ((dirMap_continuous _).measurable.comp (measurable_snd.comp measurable_snd)))
    exact hs.comp this
  let G : Set (Vel × (Vel × Direction)) := {x | K < f x.1 ∧ (x.2.1 ∈ W ∧ r ≤ ‖x.1 - x.2.1‖ ∧ band α (x.1-x.2.1) x.2.2) ∧
    f (struck x.1 x.2.2 x.2.1) ≤ K₁ ∧ f (struck x.1 (N x.2.2) x.2.1) ≤ K₁}
  have hGm : MeasurableSet G := by
    have m₁ : MeasurableSet {x : Vel × (Vel × Direction) | K < f x.1} := measurableSet_lt measurable_const (hfm.comp measurable_fst)
    have m₂ : MeasurableSet {x : Vel × (Vel × Direction) | x.2.1 ∈ W} := hWm.preimage (measurable_fst.comp measurable_snd)
    have m₃ : MeasurableSet {x : Vel × (Vel × Direction) | r ≤ ‖x.1 - x.2.1‖} :=
      measurableSet_le measurable_const (by fun_prop : Measurable fun x : Vel × (Vel × Direction) => ‖x.1 - x.2.1‖)
    have m₄ : MeasurableSet {x : Vel × (Vel × Direction) | band α (x.1-x.2.1) x.2.2} :=
      band_meas α (p := fun x : Vel × (Vel × Direction) => x.1-x.2.1) (q := fun x => x.2.2) (by fun_prop) (by fun_prop)
    have m₅ : MeasurableSet {x : Vel × (Vel × Direction) | f (struck x.1 x.2.2 x.2.1) ≤ K₁} := measurableSet_le (hfm.comp hs) measurable_const
    have m₆ : MeasurableSet {x : Vel × (Vel × Direction) | f (struck x.1 (N x.2.2) x.2.1) ≤ K₁} := measurableSet_le (hfm.comp hs') measurable_const
    exact m₁.inter ((m₂.inter (m₃.inter m₄)).inter (m₅.inter m₆))
  have hslice (v : Vel) (hv : K < f v) : ENNReal.ofReal (q*η/2) ≤ ((volume : Measure Vel).prod sphereLaw) (Prod.mk v ⁻¹' G) := by
    let P : Set (Vel × Direction) := {x | x.1 ∈ W ∧ r ≤ ‖v - x.1‖ ∧ band α (v-x.1) x.2}
    let B : Set (Vel × Direction) := {x | x.1 ≠ v ∧ band α (v-x.1) x.2 ∧ (struck v x.2 x.1 ∈ S ∨ struck v (N x.2) x.1 ∈ S)}
    have hsub : P ⊆ (Prod.mk v ⁻¹' G) ∪ B := by
      rintro ⟨w,σ⟩ ⟨p₁,p₂,p₃⟩
      by_cases q₁ : struck v σ w ∈ S ∨ struck v (N σ) w ∈ S
      · refine Or.inr ⟨fun h' => ?_,p₃,q₁⟩
        have h' : w = v := h'
        rw [show ((w,σ) : Vel × Direction).1 = v from h',sub_self,norm_zero] at p₂
        linarith
      · push Not at q₁
        exact Or.inl ⟨hv,⟨p₁,p₂,p₃⟩,not_lt.mp q₁.1,not_lt.mp q₁.2⟩
    have hPm : MeasurableSet P := by
      have m₂ : MeasurableSet {x : Vel × Direction | x.1 ∈ W} := hWm.preimage measurable_fst
      have m₃ : MeasurableSet {x : Vel × Direction | r ≤ ‖v - x.1‖} :=
        measurableSet_le measurable_const (by fun_prop : Measurable fun x : Vel × Direction => ‖v - x.1‖)
      have m₄ : MeasurableSet {x : Vel × Direction | band α (v-x.1) x.2} :=
        band_meas α (p := fun x : Vel × Direction => v-x.1) (q := fun x => x.2) (by fun_prop) measurable_snd
      exact m₂.inter (m₃.inter m₄)
    have hPl : ENNReal.ofReal (3*q*η/4) ≤ ((volume : Measure Vel).prod sphereLaw) P := by
      have h₁ : ENNReal.ofReal (3*η/4) ≤ volume (W \ Metric.ball v r) := by
        have h₂ := le_measure_diff (μ := (volume : Measure Vel)) (s₁ := W) (s₂ := Metric.ball v r)
        refine le_trans ?_ h₂
        refine le_trans (le_of_eq ?_) (tsub_le_tsub hWη (hball v))
        rw [← ENNReal.ofReal_sub _ (by positivity)]
        congr 1
        ring
      rw [Measure.prod_apply hPm]
      calc ENNReal.ofReal (3*q*η/4) = ENNReal.ofReal q * ENNReal.ofReal (3*η/4) := by
            rw [← ENNReal.ofReal_mul hq0.le]
            congr 1
            ring
        _ ≤ ENNReal.ofReal q * volume (W \ Metric.ball v r) := mul_le_mul_of_nonneg_left h₁ (by positivity)
        _ = ∫⁻ _ in W \ Metric.ball v r, ENNReal.ofReal q := by rw [setLIntegral_const]
        _ ≤ ∫⁻ w in W \ Metric.ball v r, sphereLaw (Prod.mk w ⁻¹' P) := by
            refine setLIntegral_mono' (hWm.diff measurableSet_ball) fun w hw => ?_
            have hd : r ≤ ‖v-w‖ := by
              have h₂ : ¬ dist w v < r := hw.2
              rwa [not_lt,dist_comm,dist_eq_norm] at h₂
            have hk : v - w ≠ 0 := norm_pos_iff.mp (hr.trans_le hd)
            rw [← hqb _ hk]
            exact measure_mono fun σ hσ => ⟨hw.1,hd,hσ⟩
        _ ≤ _ := setLIntegral_le_lintegral _ _
    have hBl : ((volume : Measure Vel).prod sphereLaw) B ≤ ENNReal.ofReal (q*η/4) := by
      refine (bad_band α hκ0 hκ1 hκb v hSm).trans ((mul_le_mul_of_nonneg_left hSv (by positivity)).trans (le_of_eq ?_))
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      simp only [K₁]
      field_simp
      norm_num
    have h₁ := hPl.trans ((measure_mono hsub).trans (measure_union_le _ _))
    have h₂ : ENNReal.ofReal (3*q*η/4) ≤ ((volume : Measure Vel).prod sphereLaw) (Prod.mk v ⁻¹' G) + ENNReal.ofReal (q*η/4) :=
      h₁.trans (add_le_add le_rfl hBl)
    have h₃ := tsub_le_iff_right.mpr h₂
    refine le_trans ?_ h₃
    rw [← ENNReal.ofReal_sub _ (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  -- the production of these collisions
  let Dm (z : Collision) := diss (rateAt (power γ b) z) (incoming f z) (outgoing f z)
  have hDm : Measurable Dm := measurable_diss (rate_meas hbm) (incoming_meas hfm) (outgoing_meas hfm)
  have hpoint : ∀ x ∈ G, ENNReal.ofReal (ρ * (m₀/4 * (f x.1 * Real.log (f x.1)))) ≤ Dm (meet x) := by
    rintro ⟨v,w,σ⟩ ⟨g₁,⟨g₂,g₃,g₄⟩,g₅,g₆⟩
    have hF1 : 1 ≤ f v := (le_max_left _ _).trans g₁.le
    have hk0 : v - w ≠ 0 := norm_pos_iff.mp (hr.trans_le g₃)
    have hang : angle (v-w) σ ∈ Icc (α/2) α := g₄
    have hpi := Real.pi_pos
    have hrate : ρ ≤ rateAt (power γ b) (meet (v,(w,σ))) := by
      change cb * r^γ ≤ ‖v-w‖^γ * max 0 (b (angle (v-w) σ))
      rw [mul_comm]
      exact mul_le_mul (Real.rpow_le_rpow hr.le g₃ hγ) ((hbb _ hang).trans (le_max_right _ _))
        hcb.le (Real.rpow_nonneg (norm_nonneg _) _)
    have e₁ : incoming f (meet (v,(w,σ))) = f v * f w := by
      change f ((1/2:ℝ) • (v+w) + (1/2:ℝ) • (v-w)) * f ((1/2:ℝ) • (v+w) - (1/2:ℝ) • (v-w)) = _
      rw [show (1/2:ℝ) • (v+w) + (1/2:ℝ) • (v-w) = v by module,show (1/2:ℝ) • (v+w) - (1/2:ℝ) • (v-w) = w by module]
    have e₂ : outgoing f (meet (v,(w,σ))) = f (struck v σ w) * f (struck v (N σ) w) := by
      change f ((1/2:ℝ) • (v+w) + (1/2:ℝ) • (‖v-w‖ • σ.val)) * f ((1/2:ℝ) • (v+w) - (1/2:ℝ) • (‖v-w‖ • σ.val)) =
        f ((1/2:ℝ) • (v+w) + (1/2:ℝ) • (‖v-w‖ • σ.val)) * f ((1/2:ℝ) • (v+w) + (1/2:ℝ) • (‖v-w‖ • (-σ.val)))
      rw [smul_neg,smul_neg,← sub_eq_add_neg]
    have hrpos : 0 < rateAt (power γ b) (meet (v,(w,σ))) := hρ.trans_le hrate
    have hlog : 0 ≤ m₀/4 * (f v * Real.log (f v)) := by
      have := Real.log_nonneg hF1
      positivity
    refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hrate hlog)).trans ?_
    change _ ≤ diss _ (incoming f (meet (v,(w,σ)))) (outgoing f (meet (v,(w,σ))))
    rw [e₁,e₂]
    refine heavy_point hrpos hm₀ hK₁ hF1 ?_ (mul_nonneg (hf.2.1 _) (hf.2.1 _)) ?_ ?_ ?_
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_left g₂.2.1 (hf.2.1 v)
    · rw [sq]
      exact mul_le_mul g₅ g₆ (hf.2.1 _) hK₁.le
    · have := ((le_max_left _ _).trans (le_max_right _ _)).trans g₁.le
      rwa [div_le_iff₀ hm₀,mul_comm (f v)] at this
    · exact ((le_max_right _ _).trans (le_max_right _ _)).trans g₁.le
  have hEm : Measurable fun v => ENNReal.ofReal (ρ * (m₀/4 * (f v * Real.log (f v)))) :=
    (measurable_const.mul (measurable_const.mul (hfm.mul hfm.log))).ennreal_ofReal
  have hmain : ENNReal.ofReal (q*η/2) * (∫⁻ v in {v | K < f v}, ENNReal.ofReal (ρ * (m₀/4 * (f v * Real.log (f v))))) ≤
      ∫⁻ z, Dm z ∂collisionLaw := by
    have hKm : MeasurableSet {v | K < f v} := measurableSet_lt measurable_const hfm
    calc _ = ∫⁻ v in {v | K < f v}, ENNReal.ofReal (q*η/2) * ENNReal.ofReal (ρ * (m₀/4 * (f v * Real.log (f v)))) :=
          (lintegral_const_mul _ hEm).symm
      _ ≤ ∫⁻ v in {v | K < f v}, ∫⁻ y, G.indicator (fun x => ENNReal.ofReal (ρ * (m₀/4 * (f x.1 * Real.log (f x.1))))) (v,y)
            ∂(volume : Measure Vel).prod sphereLaw := by
          refine setLIntegral_mono' hKm fun v hv => ?_
          have e : (fun y => G.indicator (fun x => ENNReal.ofReal (ρ * (m₀/4 * (f x.1 * Real.log (f x.1))))) (v,y)) =
              (Prod.mk v ⁻¹' G).indicator fun _ => ENNReal.ofReal (ρ * (m₀/4 * (f v * Real.log (f v)))) := rfl
          rw [e,lintegral_indicator (hGm.preimage measurable_prodMk_left),setLIntegral_const,mul_comm]
          exact mul_le_mul_of_nonneg_left (hslice v hv) (by positivity)
      _ ≤ ∫⁻ v, ∫⁻ y, G.indicator (fun x => ENNReal.ofReal (ρ * (m₀/4 * (f x.1 * Real.log (f x.1))))) (v,y)
            ∂(volume : Measure Vel).prod sphereLaw := setLIntegral_le_lintegral _ _
      _ = ∫⁻ x, G.indicator (fun x => ENNReal.ofReal (ρ * (m₀/4 * (f x.1 * Real.log (f x.1))))) x
            ∂(volume : Measure Vel).prod ((volume : Measure Vel).prod sphereLaw) :=
          (lintegral_prod _ ((hEm.comp measurable_fst).indicator hGm).aemeasurable).symm
      _ ≤ ∫⁻ x, Dm (meet x) ∂(volume : Measure Vel).prod ((volume : Measure Vel).prod sphereLaw) := by
          refine lintegral_mono fun x => ?_
          by_cases hx : x ∈ G
          · rw [indicator_of_mem hx]
            exact hpoint x hx
          · rw [indicator_of_notMem hx]
            positivity
      _ = _ := meet_preserving.lintegral_comp hDm
  have hqq : 0 < ρ * (m₀/4) * (q*η/2) := by positivity
  have hsplit (v : Vel) : ENNReal.ofReal (ρ * (m₀/4 * (f v * Real.log (f v)))) =
      ENNReal.ofReal (ρ * (m₀/4)) * ENNReal.ofReal (f v * Real.log (f v)) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  simp_rw [hsplit] at hmain
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← mul_assoc,← ENNReal.ofReal_mul (by positivity),mul_comm (q*η/2)] at hmain
  have h4 : (∫⁻ z, Dm z ∂collisionLaw) = 4 * productionB (power γ b) f := by
    unfold productionB
    rw [ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
  rw [h4] at hmain
  let I := ∫⁻ v in {v | K < f v}, ENNReal.ofReal (f v * Real.log (f v))
  calc I = ENNReal.ofReal (ρ * (m₀/4) * (q*η/2))⁻¹ * (ENNReal.ofReal (ρ * (m₀/4) * (q*η/2)) * I) := by
        rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity),inv_mul_cancel₀ hqq.ne',ENNReal.ofReal_one,one_mul]
    _ ≤ ENNReal.ofReal (ρ * (m₀/4) * (q*η/2))⁻¹ * (4 * productionB (power γ b) f) := mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = _ := by
        rw [← mul_assoc,show (4:ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,← ENNReal.ofReal_mul (by positivity)]
        congr 2
        simp only [C]
        ring


/-- A kernel of the class whose production is the same and which is bounded from below at small angles. -/
theorem band_floor (hb : Angular b) (h : 0 < angularMoment b 2) : ∃ c : ℝ → ℝ, Measurable c ∧
    (∀ γ g, Admissible g → productionB (power γ c) g = productionB (power γ b) g) ∧
    ∃ α, 0 < α ∧ α ≤ Real.pi/2 ∧ ∃ β, 0 < β ∧ ∀ θ ∈ Icc (α/2) α, β ≤ c θ := by
  have hp := Real.pi_pos
  have key {c : ℝ → ℝ} (hc : ComparableAngular c) {s : ℝ} (hs : s ∈ Ioo 0 Real.pi) (hpos : 0 < c s) :
      ∃ α, 0 < α ∧ α ≤ Real.pi/2 ∧ ∃ β, 0 < β ∧ ∀ θ ∈ Icc (α/2) α, β ≤ c θ := by
    obtain ⟨a,C,hC,hm,_,hh⟩ := hc
    have hC' := zero_lt_one.trans_le hC
    have ha : 0 < a s := pos_of_mul_pos_right (hpos.trans_le (hh s hs).2.2) hC'.le
    refine ⟨min s (Real.pi/2),lt_min hs.1 (by positivity),min_le_right _ _,a s/C,div_pos ha hC',fun θ hθ => ?_⟩
    have h0 : 0 < min s (Real.pi/2) := lt_min hs.1 (by positivity)
    have hθ' : θ ∈ Ioo 0 Real.pi := ⟨by linarith [hθ.1],by linarith [hθ.2.trans (min_le_right _ _)]⟩
    refine le_trans ?_ (hh θ hθ').2.1
    exact div_le_div_of_nonneg_right (hm hθ' hs (hθ.2.trans (min_le_left _ _))) hC'.le
  obtain ⟨θ,ht,hpos⟩ := Rest.positive_angle hb h
  rcases hb.2.2 with hc|hc
  · exact ⟨b,hb.1,fun _ _ _ => rfl,key hc ht hpos⟩
  refine ⟨folded b,folded_meas hb.1,fun γ g hg => folded_production hb hg.1,?_⟩
  have hk : Real.pi-θ ∈ Ioo 0 Real.pi := ⟨by linarith [ht.2],by linarith [ht.1]⟩
  by_cases hu : θ ≤ Real.pi/2
  · exact key hc ht (by rw [folded,if_pos hu]; exact add_pos_of_pos_of_nonneg hpos (hb.2.1 _ hk))
  · refine key hc hk ?_
    rw [folded,if_pos (by linarith : Real.pi-θ ≤ Real.pi/2),sub_sub_cancel]
    exact add_pos_of_nonneg_of_pos (hb.2.1 _ hk) hpos

/-- Lemma 13.4. The production sees the large values of a density, for each kernel of the class. -/
theorem large_values_all (hγ : 0 ≤ γ) (hb : Angular b) (h : 0 < angularMoment b 2) (M H : ℝ) : ∃ K, 1 ≤ K ∧ ∃ C, 0 < C ∧ ∀ f, Admissible f →
    mass f = 1 → mass f + energy f ≤ M → EntropyFinite f → entropy f ≤ H →
    (∫⁻ v in {v | K < f v}, ENNReal.ofReal (f v * Real.log (f v))) ≤ ENNReal.ofReal C * productionB (power γ b) f := by
  obtain ⟨c,hcm,hc,α,hα,hα',β,hβ,hcb⟩ := band_floor hb h
  obtain ⟨K,hK,C,hC,hh⟩ := large_values_band hγ hcm hα hα' hβ hcb M H
  exact ⟨K,hK,C,hC,fun f h₁ h₂ h₃ h₄ h₅ => by rw [← hc γ f h₁]; exact hh f h₁ h₂ h₃ h₄ h₅⟩

end Kinetic.NoCut
end
