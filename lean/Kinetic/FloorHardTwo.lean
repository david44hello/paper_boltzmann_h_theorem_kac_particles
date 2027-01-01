module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.FloorHardGain
public import Kinetic.KacHardJacobi
public import Kinetic.KacFreeRound

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac.Floor
open Weak Kac.Hard Kac.Free

variable {γ A β : ℝ} {b : ℝ → ℝ}

/-- A unit vector orthogonal to a given one. -/
theorem side_vector (a : Vel) : ∃ e : Vel, ‖e‖ = 1 ∧ inner ℝ e a = 0 := by
  have hne : (Submodule.span ℝ ({a} : Set Vel))ᗮ ≠ ⊥ := by
    intro h
    have h₁ := Submodule.orthogonal_eq_bot_iff.mp h
    have h₂ : Module.finrank ℝ (Submodule.span ℝ ({a} : Set Vel)) ≤ 1 := by
      simpa using finrank_span_le_card (R := ℝ) ({a} : Set Vel)
    rw [h₁,finrank_top] at h₂
    simp at h₂
  obtain ⟨x,hx,hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  refine ⟨‖x‖⁻¹ • x,by rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ hn.ne'],?_⟩
  have h₁ : inner ℝ a x = 0 := (Submodule.mem_orthogonal _ _).mp hx a (Submodule.mem_span_singleton_self a)
  rw [real_inner_smul_left,real_inner_comm,h₁,mul_zero]

/-- The opposite direction. -/
def flip (σ : Direction) : Direction := dirMap (LinearIsometryEquiv.neg ℝ) σ

theorem flip_val (σ : Direction) : (flip σ).val = -σ.val := rfl

/-- The collision of one velocity, in terms of the two velocities after it. -/
theorem back_struck (γ : ℝ) (b : ℝ → ℝ) (g : Density) (v w : Vel) (σ : Direction) :
    back γ b g (meet (v,(w,σ))) = ‖v-w‖^γ * max 0 (b (angle (v-w) σ)) * (g (struck v σ w) * g (struck v (flip σ) w)) := by
  have h₁ : struck v (flip σ) w = (1/2:ℝ) • (v+w) - (1/2:ℝ) • (‖v-w‖ • σ.val) := by
    simp only [struck,flip_val]
    module
  rw [h₁]
  rfl

/-- The geometry of collisions at a right angle. -/
theorem right_angle {p q e v w : Vel} {σ₀ σ : Direction} {δ s : ℝ} (hδ : 0 < δ) (hd : 100*δ ≤ ‖p-q‖)
    (hσ₀ : ‖p-q‖ • σ₀.val = p-q) (he : ‖e‖ = 1) (heσ : inner ℝ e σ₀.val = 0)
    (hv : ‖v - ((1/2:ℝ) • (p+q) + (‖p-q‖/2) • e)‖ ≤ δ/8) (hw : ‖w - ((1/2:ℝ) • (p+q) - (‖p-q‖/2) • e)‖ ≤ δ/8)
    (hσ : ‖σ.val - σ₀.val‖ ≤ s) (hs : ‖p-q‖*s ≤ δ/2) :
    w ∈ frank v σ ∧ struck v σ w ∈ Metric.closedBall p δ ∧ ‖p-q‖/2 ≤ ‖v-w‖ := by
  let d := ‖p-q‖
  have hd0 : 0 < d := by have : 0 < 100*δ := by positivity
                         exact this.trans_le hd
  let x := v - ((1/2:ℝ) • (p+q) + (d/2) • e)
  let y := w - ((1/2:ℝ) • (p+q) - (d/2) • e)
  have hk : v - w = d • e + (x - y) := by simp only [x,y]; module
  have hxy : ‖x-y‖ ≤ δ/4 := (norm_sub_le _ _).trans (by linarith [hv,hw])
  have hde : ‖d • e‖ = d := by rw [norm_smul,he,mul_one,Real.norm_of_nonneg hd0.le]
  have hkl : |‖v-w‖ - d| ≤ δ/4 := by
    have := abs_norm_sub_norm_le (v-w) (d • e)
    rw [hde] at this
    refine this.trans ?_
    rw [hk,add_sub_cancel_left]
    exact hxy
  have hkl' := abs_le.mp hkl
  have hσn : ‖σ.val‖ = 1 := mem_sphere_zero_iff_norm.mp σ.property
  have hdd : d = ‖p-q‖ := rfl
  have hk0 : 0 < ‖v-w‖ := by linarith
  refine ⟨⟨fun h => ?_,?_⟩,?_,by linarith⟩
  · rw [h,sub_self,norm_zero] at hk0
    exact lt_irrefl _ hk0
  · have h₁ : inner ℝ (v-w) σ.val = d * inner ℝ e (σ.val - σ₀.val) + inner ℝ (x-y) σ.val := by
      rw [hk,inner_add_left,real_inner_smul_left,inner_sub_right,heσ,sub_zero]
    have h₂ : inner ℝ e (σ.val - σ₀.val) ≤ s := (real_inner_le_norm _ _).trans (by rw [he,one_mul]; exact hσ)
    have h₃ : inner ℝ (x-y) σ.val ≤ δ/4 := (real_inner_le_norm _ _).trans (by rw [hσn,mul_one]; exact hxy)
    have h₄ : d * inner ℝ e (σ.val - σ₀.val) ≤ δ/2 := (mul_le_mul_of_nonneg_left h₂ hd0.le).trans hs
    rw [h₁]
    linarith
  · rw [mem_closedBall_iff_norm]
    have e₁ : struck v σ w - p = (1/2:ℝ) • (x+y) + (1/2:ℝ) • ((‖v-w‖ - d) • σ.val + d • (σ.val - σ₀.val)) := by
      have h₁ : p = (1/2:ℝ) • (p+q) + (1/2:ℝ) • (d • σ₀.val) := by
        rw [hσ₀]
        module
      calc struck v σ w - p = struck v σ w - ((1/2:ℝ) • (p+q) + (1/2:ℝ) • (d • σ₀.val)) := by rw [← h₁]
        _ = _ := by simp only [struck,x,y]; module
    rw [e₁]
    have h₂ : ‖(1/2:ℝ) • (x+y)‖ ≤ δ/8 := by
      rw [norm_smul,Real.norm_of_nonneg (by norm_num)]
      have := norm_add_le x y
      linarith [hv,hw]
    have h₃ : ‖(1/2:ℝ) • ((‖v-w‖ - d) • σ.val + d • (σ.val - σ₀.val))‖ ≤ (δ/4+δ/2)/2 := by
      rw [norm_smul,Real.norm_of_nonneg (by norm_num)]
      have h₄ : ‖(‖v-w‖ - d) • σ.val‖ ≤ δ/4 := by rw [norm_smul,hσn,mul_one]; exact hkl
      have h₅ : ‖d • (σ.val - σ₀.val)‖ ≤ δ/2 := by
        rw [norm_smul,Real.norm_of_nonneg hd0.le]
        exact (mul_le_mul_of_nonneg_left hσ hd0.le).trans hs
      have := norm_add_le ((‖v-w‖ - d) • σ.val) (d • (σ.val - σ₀.val))
      linarith
    exact (norm_add_le _ _).trans (by linarith)

/-- The part of a ball in which a density is small. -/
def sparse (g : Density) (κ : ℝ) (p : Vel) (δ : ℝ) : ℝ≥0∞ := volume (Metric.closedBall p δ \ {x | κ ≤ g x})

/-- Two balls in which a density is mostly large give a ball with a large gain. -/
theorem two_balls (h : Cap γ b A) (hβ : 0 < β) (hb : ∀ θ ∈ Icc 0 Real.pi, β ≤ b θ) {m : ℝ} (hm : 1 ≤ m) :
    ∃ η > (0:ℝ), ∀ (p q : Vel) (δ : ℝ), ‖p-q‖ ≤ 2*m → 1/m ≤ δ → 100*δ ≤ ‖p-q‖ →
      ∃ v₀ : Vel, ‖v₀ - (1/2:ℝ) • (p+q)‖ ≤ m ∧ ∀ g : Density, Measurable g → (∀ v, 0 ≤ g v) → ∀ κ : ℝ, 0 < κ →
      sparse g κ p δ ≤ volume (Metric.closedBall (0:Vel) (δ/8)) / 64 →
      sparse g κ q δ ≤ volume (Metric.closedBall (0:Vel) (δ/8)) / 64 →
      ∀ v, ‖v-v₀‖ ≤ 1/(8*m) → ENNReal.ofReal (η*κ^2) ≤ gain γ b g v := by
  let := sphere_prob
  have hm0 : 0 < m := zero_lt_one.trans_le hm
  let s := 1/(4*m^2)
  have hs : 0 < s := by positivity
  let V := volume (Metric.closedBall (0:Vel) (1/(8*m)))
  have hV0 : V ≠ 0 := (Metric.measure_closedBall_pos volume _ (by positivity)).ne'
  have hVt : V ≠ ⊤ := measure_closedBall_lt_top.ne
  let N := V/2 * capSize s
  have hcf : capSize s ≠ ⊤ := ((cap_le ⟨EuclideanSpace.single 0 1,by simp⟩ s).trans_lt (measure_lt_top _ _)).ne
  have hN0 : N ≠ 0 := mul_ne_zero (ENNReal.div_ne_zero.mpr ⟨hV0,by norm_num⟩) (cap_pos hs).ne'
  have hNt : N ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.div_ne_top hVt (by norm_num)) hcf
  have hN : 0 < N.toReal := ENNReal.toReal_pos hN0 hNt
  refine ⟨β/m*N.toReal,by positivity,fun p q δ hd hmδ hδd => ?_⟩
  have hδ : 0 < δ := lt_of_lt_of_le (by positivity) hmδ
  let d := ‖p-q‖
  have hd0 : 0 < d := lt_of_lt_of_le (by positivity) hδd
  let σ₀ : Direction := ⟨d⁻¹ • (p-q),by rw [mem_sphere_zero_iff_norm,norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ hd0.ne']⟩
  have hσ₀ : d • σ₀.val = p-q := by
    change d • (d⁻¹ • (p-q)) = _
    rw [smul_smul,mul_inv_cancel₀ hd0.ne',one_smul]
  obtain ⟨e,he,heσ⟩ := side_vector σ₀.val
  have hds : d*s ≤ δ/2 := by
    have h₁ : d*s ≤ 2*m*(1/(4*m^2)) := mul_le_mul_of_nonneg_right hd hs.le
    have h₂ : 2*m*(1/(4*m^2)) = (1/m)/2 := by field_simp; norm_num
    linarith
  refine ⟨(1/2:ℝ) • (p+q) + (d/2) • e,?_,fun g hg hg0 κ hκ hp hq v hv => ?_⟩
  · rw [add_sub_cancel_left,norm_smul,he,mul_one,Real.norm_of_nonneg (by positivity)]
    linarith
  have hv' : ‖v - ((1/2:ℝ) • (p+q) + (d/2) • e)‖ ≤ δ/8 := hv.trans (by
    have : 1/(8*m) = (1/m)/8 := by field_simp
    linarith)
  let w₀ := (1/2:ℝ) • (p+q) - (d/2) • e
  let W : Set Vel := Metric.closedBall w₀ (δ/8)
  let Cp : Set Direction := {σ | ‖σ.val - σ₀.val‖ < s}
  let G : Set Vel := {x | κ ≤ g x}
  have hGm : MeasurableSet G := measurableSet_le measurable_const hg
  let Z : Set (Vel × Direction) := {x | x.1 ∈ W ∧ x.2 ∈ Cp ∧ struck v x.2 x.1 ∈ G ∧ struck v (flip x.2) x.1 ∈ G}
  have hst : Measurable fun x : Vel × Direction => struck v x.2 x.1 := by unfold struck; fun_prop
  have hst' : Measurable fun x : Vel × Direction => struck v (flip x.2) x.1 := by
    have : (fun x : Vel × Direction => struck v (flip x.2) x.1) = fun x => (1/2:ℝ) • (v+x.1) + (1/2:ℝ) • (‖v-x.1‖ • (-x.2.val)) := rfl
    rw [this]
    fun_prop
  have hCp : MeasurableSet Cp := measurableSet_lt (by fun_prop) measurable_const
  have hZ : MeasurableSet Z := (measurable_fst measurableSet_closedBall).inter ((measurable_snd hCp).inter ((hst hGm).inter (hst' hGm)))
  -- the geometry for both velocities after the collision
  have hσ₀' : ‖q-p‖ • (flip σ₀).val = q-p := by
    rw [flip_val,norm_sub_rev,smul_neg]
    change -(d • σ₀.val) = _
    rw [hσ₀]
    abel
  have hgeo {σ : Direction} (hσ : σ ∈ Cp) {w : Vel} (hw : w ∈ W) :=
    right_angle (p := p) (q := q) (e := e) (v := v) (w := w) (σ₀ := σ₀) (σ := σ) (s := s) hδ hδd hσ₀ he heσ hv'
      (mem_closedBall_iff_norm.mp hw) (le_of_lt hσ) hds
  have hgeo' {σ : Direction} (hσ : σ ∈ Cp) {w : Vel} (hw : w ∈ W) :=
    right_angle (p := q) (q := p) (e := e) (v := v) (w := w) (σ₀ := flip σ₀) (σ := flip σ) (s := s) hδ (by rw [norm_sub_rev]; exact hδd)
      hσ₀' he (by rw [flip_val,inner_neg_right,heσ,neg_zero]) (by rw [norm_sub_rev q p,add_comm q p]; exact hv')
      (by rw [norm_sub_rev q p,add_comm q p]; exact mem_closedBall_iff_norm.mp hw)
      (by rw [flip_val,flip_val,← norm_neg]; simpa [sub_eq_add_neg,add_comm] using le_of_lt hσ) (by rw [norm_sub_rev]; exact hds)
  have hWv : volume W = volume (Metric.closedBall (0:Vel) (δ/8)) := by
    simp only [W]
    rw [Measure.addHaar_closedBall_center]
  have hWt : volume W ≠ ⊤ := measure_closedBall_lt_top.ne
  have hVW : V ≤ volume W := by
    rw [hWv]
    refine measure_mono (Metric.closedBall_subset_closedBall ?_)
    have : 1/(8*m) = (1/m)/8 := by field_simp
    linarith
  have hslice (σ : Direction) (hσ : σ ∈ Cp) : V/2 ≤ volume ((fun w => (w,σ)) ⁻¹' Z) := by
    let B₁ := frank v σ ∩ struck v σ ⁻¹' (Metric.closedBall p δ \ G)
    let B₂ := frank v (flip σ) ∩ struck v (flip σ) ⁻¹' (Metric.closedBall q δ \ G)
    have hsub : W ⊆ ((fun w => (w,σ)) ⁻¹' Z) ∪ (B₁ ∪ B₂) := by
      intro w hw
      obtain ⟨a₁,a₂,_⟩ := hgeo hσ hw
      obtain ⟨b₁,b₂,_⟩ := hgeo' hσ hw
      by_cases h₁ : struck v σ w ∈ G
      · by_cases h₂ : struck v (flip σ) w ∈ G
        · exact Or.inl ⟨hw,hσ,h₁,h₂⟩
        · exact Or.inr (Or.inr ⟨b₁,b₂,h₂⟩)
      · exact Or.inr (Or.inl ⟨a₁,a₂,h₁⟩)
    have h₁ : volume B₁ ≤ 16*(volume W/64) := (struck_small v σ (measurableSet_closedBall.diff hGm)).trans (by rw [hWv]; exact mul_le_mul_right hp _)
    have h₂ : volume B₂ ≤ 16*(volume W/64) := (struck_small v (flip σ) (measurableSet_closedBall.diff hGm)).trans (by rw [hWv]; exact mul_le_mul_right hq _)
    have h₃ : volume W ≤ volume ((fun w => (w,σ)) ⁻¹' Z) + volume W/2 := by
      refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add le_rfl ((measure_union_le _ _).trans ((add_le_add h₁ h₂).trans (le_of_eq ?_)))))
      rw [← two_mul,← mul_assoc,ENNReal.div_eq_inv_mul,ENNReal.div_eq_inv_mul,← mul_assoc]
      congr 1
      rw [show (2:ℝ≥0∞)*16 = 32 by norm_num,show (64:ℝ≥0∞) = 32*2 by norm_num,ENNReal.mul_inv (by norm_num) (by norm_num),← mul_assoc,
        ENNReal.mul_inv_cancel (by norm_num) (by norm_num),one_mul]
    have h₄ : volume W/2 ≤ volume ((fun w => (w,σ)) ⁻¹' Z) := by
      have h₅ : volume W/2 + volume W/2 ≤ volume ((fun w => (w,σ)) ⁻¹' Z) + volume W/2 := by rw [ENNReal.add_halves]; exact h₃
      exact (ENNReal.add_le_add_iff_right (ENNReal.div_ne_top hWt (by norm_num))).mp h₅
    exact (ENNReal.div_le_div_right hVW 2).trans h₄
  have hZm : N ≤ ((volume : Measure Vel).prod sphereLaw) Z := by
    rw [Measure.prod_apply_symm hZ]
    calc N ≤ V/2 * sphereLaw Cp := mul_le_mul_right (cap_le σ₀ s) _
      _ = ∫⁻ _ in Cp, V/2 ∂sphereLaw := by rw [setLIntegral_const]
      _ ≤ ∫⁻ σ in Cp, volume ((fun w => (w,σ)) ⁻¹' Z) ∂sphereLaw := setLIntegral_mono' hCp hslice
      _ ≤ _ := setLIntegral_le_lintegral _ _
  have hpt (x : Vel × Direction) (hx : x ∈ Z) : ENNReal.ofReal (β/m*κ^2) ≤ ENNReal.ofReal (back γ b g (meet (v,x))) := by
    obtain ⟨w,σ⟩ := x
    obtain ⟨hw,hσ,h₁,h₂⟩ := hx
    refine ENNReal.ofReal_le_ofReal ?_
    rw [back_struck]
    have h₃ := (hgeo hσ hw).2.2
    have h₄ : 1/m ≤ ‖v-w‖^γ := by
      have h₅ : 1/m ≤ ‖v-w‖ := by linarith
      have h₆ : 1/m ≤ 1 := by rw [div_le_one hm0]; exact hm
      rcases le_total 1 ‖v-w‖ with h'|h'
      · exact h₆.trans (Real.one_le_rpow h' h.lo)
      · refine h₅.trans ?_
        have := Real.rpow_le_rpow_of_exponent_ge (lt_of_lt_of_le (by positivity) h₅) h' h.hi
        rwa [Real.rpow_one] at this
    have h₅ : β ≤ max 0 (b (angle (v-w) σ)) := (hb _ ⟨Real.arccos_nonneg _,Real.arccos_le_pi _⟩).trans (le_max_right _ _)
    have h₆ : κ^2 ≤ g (struck v σ w) * g (struck v (flip σ) w) := by
      rw [sq]
      exact mul_le_mul h₁ h₂ hκ.le (hκ.le.trans h₁)
    calc β/m*κ^2 = (1/m*β)*κ^2 := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul h₄ h₅ hβ.le (by positivity)) h₆ (by positivity) (by positivity)
  calc ENNReal.ofReal (β/m*N.toReal*κ^2) = ENNReal.ofReal (β/m*κ^2) * N := by
        rw [show β/m*N.toReal*κ^2 = β/m*κ^2*N.toReal by ring,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_toReal hNt]
    _ ≤ ENNReal.ofReal (β/m*κ^2) * ((volume : Measure Vel).prod sphereLaw) Z := mul_le_mul_right hZm _
    _ = ∫⁻ _ in Z, ENNReal.ofReal (β/m*κ^2) ∂((volume : Measure Vel).prod sphereLaw) := by rw [setLIntegral_const]
    _ ≤ ∫⁻ x in Z, ENNReal.ofReal (back γ b g (meet (v,x))) ∂((volume : Measure Vel).prod sphereLaw) := setLIntegral_mono' hZ hpt
    _ ≤ _ := setLIntegral_le_lintegral _ _

end Kinetic.Kac.Floor
end
