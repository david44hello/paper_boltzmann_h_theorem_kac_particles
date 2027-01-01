module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacCasesB

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Outside
open Unique Weak Graze Tail

variable {γ ν L B : ℝ} {b : ℝ → ℝ} {u φ : Density}

/-- The angular function in the normalization of the source. -/
def turned (b : ℝ → ℝ) (θ : ℝ) : ℝ := Real.sin θ * half b θ / (4*Real.pi)

theorem turned_half (b : ℝ → ℝ) (θ : ℝ) : 4 * Real.pi * turned b θ / Real.sin θ = half b θ := by
  by_cases h : 0 < θ ∧ θ < Real.pi/2
  · have hs : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi h.1 (by linarith [Real.pi_pos])).ne'
    have hp := Real.pi_ne_zero
    unfold turned
    field_simp
  · have : half b θ = 0 := if_neg h
    simp [turned,this]

/-- The collision integral as a mean over the two velocities. -/
theorem mean_form (hl : -1 < γ) (hu : γ < 0) (hh : Mildly (half b)) (ha : Admissible u) (hm : Measurable φ)
    (hL : ∀ v w, |φ v - φ w| ≤ L * ‖v-w‖) (hL0 : 0 ≤ L) :
    (∫ z, ‖z.1.2‖ ^ γ * half b (impact z) * step φ z * incoming u z ∂collisionLaw) =
      ∫ v, ∫ w, collisionMean γ (turned b) φ v w ∂densityLaw u ∂densityLaw u := by
  have h := direct_int hh hl hu ha (step_meas hm) hL0 (step_bound hL hL0)
  let := sphere_prob
  let M (p : Pair) : ℝ := ∫ σ, ‖p.2‖ ^ γ * half b (angle p.2 σ) * step φ (p,σ) ∂sphereLaw
  have hM (v w : Vel) : M (velocityEquiv.symm (v,w)) = collisionMean γ (turned b) φ v w := by
    have e : (velocityEquiv.symm (v,w) : Pair) = ((1/2:ℝ) • (v+w),v-w) := rfl
    rw [e]
    simp only [M,collisionMean,turned_half,step]
    refine integral_congr_ae (ae_of_all _ fun σ => ?_)
    have e₁ : (1/2:ℝ) • (v+w) + (1/2:ℝ) • (v-w) = v := by module
    have e₂ : (1/2:ℝ) • (‖v-w‖ • σ.val) = (‖v-w‖/2) • σ.val := by rw [smul_smul]; ring_nf
    simp only [e₁,e₂]
  have hi : Integrable (fun p : Pair => M p * binaryDensity u p) := by
    have hi₁ := h.1
    let hsf := collision_sigma_finite
    have hi₂ : Integrable (fun p : Pair => ∫ σ, ‖p.2‖ ^ γ * half b (angle p.2 σ) * step φ (p,σ) * incoming u (p,σ) ∂sphereLaw) :=
      Integrable.integral_prod_left (μ := (volume : Measure Pair)) (ν := sphereLaw) hi₁
    refine hi₂.congr (ae_of_all _ fun p => ?_)
    simp only [M]
    rw [← integral_mul_const]
    rfl
  have hi' : Integrable (fun x : Vel × Vel => collisionMean γ (turned b) φ x.1 x.2 * (u x.1 * u x.2)) := by
    have hs := coordinate_volume.symm
    have := hs.integrable_comp_of_integrable hi
    refine this.congr (ae_of_all _ fun x => ?_)
    change M (velocityEquiv.symm x) * binaryDensity u (velocityEquiv.symm x) = _
    rw [show velocityEquiv.symm x = velocityEquiv.symm (x.1,x.2) from rfl,hM]
    congr 1
    change u _ * u _ = _
    have e₁ : (1/2:ℝ) • (x.1+x.2) + (1/2:ℝ) • (x.1-x.2) = x.1 := by module
    have e₂ : (1/2:ℝ) • (x.1+x.2) - (1/2:ℝ) • (x.1-x.2) = x.2 := by module
    exact congrArg₂ (· * ·) (congrArg u e₁) (congrArg u e₂)
  rw [h.2]
  change (∫ p, M p * binaryDensity u p) = _
  rw [binary_velocity]
  have e : (∫ z : Pair, M (velocityEquiv.symm z) * (u z.1 * u z.2)) =
      ∫ x : Vel × Vel, collisionMean γ (turned b) φ x.1 x.2 * (u x.1 * u x.2) :=
    integral_congr_ae (ae_of_all _ fun x => by
      simp only
      rw [show velocityEquiv.symm x = velocityEquiv.symm (x.1,x.2) from rfl,hM])
  rw [e]
  refine (integral_prod _ hi').trans ?_
  rw [Kac.densityLaw_integral ha.1 ha.2.1]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  simp only
  rw [Kac.densityLaw_integral ha.1 ha.2.1,← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  ring

/-- The angular conditions of the source. -/
theorem order_angles (hb : Measurable b) (ho : OrderAtOrigin b ν) (h0 : 0 < ν) (h1 : ν < 1) :
    Mildly (fun θ => max 0 (b θ)) ∧ Mildly (half b) ∧ ModerateAngle ν (turned b) := by
  obtain ⟨c,hc,C,hC,h⟩ := ho
  have hπ := Real.pi_pos
  have hmain : (∫⁻ θ in Ioo (0:ℝ) Real.pi, ENNReal.ofReal (2*C*θ ^ (-ν))) < ⊤ := by
    have hi : IntegrableOn (fun θ : ℝ => 2*C*θ ^ (-ν)) (Ioo 0 Real.pi) := by
      have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := Real.pi) (by linarith : -1 < -ν)).const_mul (2*C)
      exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hπ.le).mp this)
    exact hi.lintegral_lt_top
  have small (θ : ℝ) (hθ : θ ∈ Ioo 0 Real.pi) (y : ℝ) (hy0 : 0 ≤ y) (hy : y ≤ 2*C*θ ^ (-2-ν)) :
      y * |θ| * Real.sin θ / 2 ≤ 2*C*θ ^ (-ν) := by
    have hs : Real.sin θ ≤ θ := Real.sin_le hθ.1.le
    have hs0 : 0 ≤ Real.sin θ := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le
    have e : θ ^ (-2-ν) * θ * θ = θ ^ (-ν) := by
      have h₁ : θ ^ (-2-ν) * θ * θ = θ ^ (-2-ν) * θ ^ (2:ℝ) := by rw [Real.rpow_two]; ring
      rw [h₁,← Real.rpow_add hθ.1]
      congr 1
      ring
    rw [abs_of_pos hθ.1]
    have h₁ : y * θ * Real.sin θ ≤ 2*C*θ ^ (-2-ν) * θ * θ :=
      mul_le_mul (mul_le_mul_of_nonneg_right hy hθ.1.le) hs hs0
        (mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hθ.1.le _)) hθ.1.le)
    have h₂ : 2*C*θ ^ (-2-ν) * θ * θ = 2*C*θ ^ (-ν) := by rw [← e]; ring
    have h₃ : 0 ≤ y * θ * Real.sin θ := mul_nonneg (mul_nonneg hy0 hθ.1.le) hs0
    linarith
  have hbig (θ : ℝ) (hθ : θ ∈ Ioo 0 (Real.pi/2)) : half b θ ≤ 2*C*θ ^ (-2-ν) ∧ c*θ ^ (-2-ν) ≤ half b θ := by
    have hθ' : θ ∈ Ioo 0 Real.pi := ⟨hθ.1,by linarith [hθ.2]⟩
    have hr : Real.pi-θ ∈ Ioo 0 Real.pi := ⟨by linarith [hθ.2],by linarith [hθ.1]⟩
    have h₁ := h θ hθ'
    have h₂ := h _ hr
    have h₃ : (Real.pi-θ) ^ (-2-ν) ≤ θ ^ (-2-ν) :=
      Real.rpow_le_rpow_of_nonpos hθ.1 (by linarith [hθ.2]) (by linarith)
    have h₄ : 0 ≤ θ ^ (-2-ν) := (Real.rpow_pos_of_pos hθ.1 _).le
    have h₅ : 0 ≤ (Real.pi-θ) ^ (-2-ν) := (Real.rpow_pos_of_pos hr.1 _).le
    have b₁ : 0 ≤ b θ := (mul_nonneg hc.le h₄).trans h₁.1
    have b₂ : 0 ≤ b (Real.pi-θ) := (mul_nonneg hc.le h₅).trans h₂.1
    unfold half
    rw [if_pos (⟨hθ.1,hθ.2⟩ : 0 < θ ∧ θ < Real.pi/2),max_eq_right b₁,max_eq_right b₂]
    have h₆ := mul_le_mul_of_nonneg_left h₃ hC.le
    constructor <;> linarith [h₁.1,h₁.2,h₂.2]
  refine ⟨⟨measurable_const.max hb,fun θ => le_max_left _ _,?_⟩,⟨half_meas hb,half_nn b,?_⟩,?_,?_,?_⟩
  · refine (setLIntegral_mono' measurableSet_Ioo fun θ hθ => ENNReal.ofReal_le_ofReal (small θ hθ _ (le_max_left _ _) ?_)).trans_lt hmain
    have h₄ : 0 ≤ θ ^ (-2-ν) := (Real.rpow_pos_of_pos hθ.1 _).le
    refine max_le (mul_nonneg (by positivity) h₄) ((h θ hθ).2.trans ?_)
    have := mul_nonneg hC.le h₄
    linarith
  · refine (setLIntegral_mono' measurableSet_Ioo fun θ hθ => ENNReal.ofReal_le_ofReal (small θ hθ _ (half_nn b θ) ?_)).trans_lt hmain
    by_cases hh : θ < Real.pi/2
    · exact (hbig θ ⟨hθ.1,hh⟩).1
    · have h₄ : 0 ≤ θ ^ (-2-ν) := (Real.rpow_pos_of_pos hθ.1 _).le
      have : half b θ = 0 := if_neg fun h' => hh h'.2
      rw [this]
      exact mul_nonneg (by positivity) h₄
  · exact (Real.measurable_sin.mul (half_meas hb)).div_const _
  · refine ⟨c/(2*Real.pi^2),by positivity,C/(2*Real.pi) + c/(2*Real.pi^2),by
      have : 0 < C/(2*Real.pi) := by positivity
      linarith,fun θ hθ => ?_⟩
    obtain ⟨h₁,h₂⟩ := hbig θ hθ
    have hs₁ : 2/Real.pi*θ ≤ Real.sin θ := Real.mul_le_sin hθ.1.le hθ.2.le
    have hs₂ : Real.sin θ ≤ θ := Real.sin_le hθ.1.le
    have hx : 0 < θ ^ (-1-ν) := Real.rpow_pos_of_pos hθ.1 _
    have e : θ * θ ^ (-2-ν) = θ ^ (-1-ν) := by
      have h₃ : θ * θ ^ (-2-ν) = θ ^ (1:ℝ) * θ ^ (-2-ν) := by rw [Real.rpow_one]
      rw [h₃,← Real.rpow_add hθ.1]
      congr 1
      ring
    have hs0 : 0 ≤ Real.sin θ := (mul_nonneg (by positivity) hθ.1.le).trans hs₁
    have hp4 : 0 < 4*Real.pi := by positivity
    unfold turned
    rw [le_div_iff₀ hp4,div_le_iff₀ hp4]
    constructor
    · have h₃ : 2/Real.pi*θ*(c*θ ^ (-2-ν)) ≤ Real.sin θ * half b θ :=
        mul_le_mul hs₁ h₂ (mul_nonneg hc.le (Real.rpow_pos_of_pos hθ.1 _).le) hs0
      refine le_trans (le_of_eq ?_) h₃
      rw [← e]
      field_simp
      ring
    · have h₃ : Real.sin θ * half b θ ≤ θ*(2*C*θ ^ (-2-ν)) := mul_le_mul hs₂ h₁ (half_nn b θ) hθ.1.le
      have h₄ : θ*(2*C*θ ^ (-2-ν)) = 2*C*θ ^ (-1-ν) := by rw [← e]; ring
      have h₅ : (C/(2*Real.pi) + c/(2*Real.pi^2)) * θ ^ (-1-ν) * (4*Real.pi) = 2*C*θ ^ (-1-ν) + 2*c/Real.pi*θ ^ (-1-ν) := by
        field_simp
        ring
      rw [h₅]
      have : 0 ≤ 2*c/Real.pi*θ ^ (-1-ν) := mul_nonneg (by positivity) hx.le
      linarith
  · intro θ hθ
    have : half b θ = 0 := if_neg fun h' => absurd h'.2 (not_lt.mpr hθ.1)
    simp [turned,this]

/-- The laws of an H-solution form a measurable family of probability measures. -/
theorem flow_of_path {f : Path} (hm : Measurable (Function.uncurry f)) (ha : ∀ t ≥ 0, Admissible (f t))
    (h1 : ∀ t ≥ 0, mass (f t) = 1) : MeasureFlow fun t => densityLaw (f t) := by
  refine ⟨fun t ht => Kac.densityLaw_prob (ha t ht) (h1 t ht),fun A hA => ?_⟩
  have e (t : ℝ) : densityLaw (f t) A = ∫⁻ v in A, ENNReal.ofReal (f t v) := by
    unfold densityLaw
    exact withDensity_apply _ hA
  simp_rw [e]
  exact (hm.ennreal_ofReal).lintegral_prod_right'

theorem law_square {f : Density} (ha : Admissible f) :
    Integrable (fun v => ‖v‖^2) (densityLaw f) ∧ (∫ v, ‖v‖^2 ∂densityLaw f) = energy f ∧ (∫ v, v ∂densityLaw f) = momentum f := by
  refine ⟨?_,Kac.densityLaw_integral ha.1 ha.2.1 _,?_⟩
  · unfold densityLaw
    rw [integrable_withDensity_iff_integrable_smul' ha.1.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine ha.2.2.2.congr (ae_of_all _ fun v => ?_)
    simp only [ENNReal.toReal_ofReal (ha.2.1 v),smul_eq_mul]
    ring
  · unfold densityLaw momentum
    rw [integral_withDensity_eq_integral_toReal_smul ha.1.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    simp only [ENNReal.toReal_ofReal (ha.2.1 v)]

/-- The first bridge: an H-solution of the Boltzmann equation is a weak solution in the sense of the source. -/
theorem boltzmann_bridge (hl : -1 < γ) (hu : γ < 0) (hb : Angular b) (h0 : 0 < ν) (h1 : ν < 1) (ho : OrderAtOrigin b ν)
    {g : Density} (hg : ProbState g) {f : Path} (hf : globalB (power γ b) g f) :
    BoltzmannMeasureSolution γ (turned b) fun t => densityLaw (f t) := by
  have hl4 : -4 ≤ γ := by linarith
  obtain ⟨hq,hh,-⟩ := order_angles hb.1 ho h0 h1
  have hE (T : ℝ) (hT : 0 < T) := (hf.2 T hT).1
  have ha (t : ℝ) (ht : t ≥ 0) : Admissible (f t) := (hE (t+1) (by linarith)).2.2.1 t ⟨ht,by linarith⟩
  have hsame (t : ℝ) (ht : t ≥ 0) : SameMoments (f t) (f 0) :=
    conserves_admitted hl4 hu (by linarith : 0 < t+1) (K := .boltzmann b) hb f (hf.2 _ (by linarith)) t ⟨ht,by linarith⟩
  have hm0 : mass (f 0) = 1 := (integral_congr_ae hf.1).trans hg.2.1
  have hm (t : ℝ) (ht : t ≥ 0) : mass (f t) = 1 := (hsame t ht).1.trans hm0
  refine ⟨flow_of_path (hE 1 one_pos).2.1 ha hm,fun t ht => ?_,?_⟩
  · obtain ⟨a₁,a₂,a₃⟩ := law_square (ha t ht)
    obtain ⟨-,b₂,b₃⟩ := law_square (ha 0 le_rfl)
    exact ⟨a₁,by rw [a₃,b₃]; exact (hsame t ht).2.1,by rw [a₂,b₂]; exact (hsame t ht).2.2⟩
  rintro φ ⟨C,hC⟩ ⟨L,hL⟩ t ht
  have hφL (v w : Vel) : |φ v - φ w| ≤ (L:ℝ) * ‖v-w‖ := by
    have := hL.dist_le_mul v w
    rwa [Real.dist_eq,dist_eq_norm] at this
  have hφc : Continuous φ := hL.continuous
  rcases (show 0 ≤ t from ht).eq_or_lt with rfl | ht0
  · simp
  have hsol := hf.2 t ht0
  have hcourse := course_of_sol hl4 hu ht0 (K := .boltzmann b) hb hsol
  have hwide := wide_admits hl4 hu (K := .boltzmann b) hb
  let ψ (n : ℕ) : Density := mol n φ
  have hψ (n) : ψ n = soften n φ := soften_mol n φ
  have hψb (n v) : |ψ n v| ≤ C := by rw [hψ]; exact soften_bound n (g := φ) hC v
  have hψL (n) (v w : Vel) : |ψ n v - ψ n w| ≤ (L:ℝ) * ‖v-w‖ := by rw [hψ]; exact soften_sub n hφc hC hφL v w
  have hψl (v) : Tendsto (fun n => ψ n v) atTop (𝓝 (φ v)) := by
    simp only [hψ]
    exact soften_limit hφc hC v
  have hψm (n) : Measurable (ψ n) := (mol_smooth n hφc.locallyIntegrable).continuous.measurable
  -- the equation for the mollified tests
  have heq (n : ℕ) := (soften_mild n hC L.coe_nonneg hφL).elim fun B hB => wide_mild hwide hcourse hB (hψb n) le_rfl ht0 le_rfl
  let H (n : ℕ) (r : ℝ) := ∫ z, ‖z.1.2‖ ^ γ * half b (impact z) * step (ψ n) z * incoming (f r) z ∂collisionLaw
  let H₀ (r : ℝ) := ∫ z, ‖z.1.2‖ ^ γ * half b (impact z) * step φ z * incoming (f r) z ∂collisionLaw
  have hpair (n : ℕ) (r : ℝ) (hr : 0 ≤ r) : pairing γ (.boltzmann b) (ψ n) (f r) = H n r := by
    obtain ⟨B,hB⟩ := soften_mild n hC L.coe_nonneg hφL
    exact pairing_direct hl hu hb.1 hq hh (ha r hr) hB
  -- the majorant
  let J₀ (z : Collision) : ℝ := (L:ℝ) * (impact z * ‖z.1.2‖)
  have hJ₀m : Measurable J₀ := measurable_const.mul (impact_meas.mul (by fun_prop))
  have hJ₀0 (z) : 0 ≤ J₀ z := mul_nonneg L.coe_nonneg (mul_nonneg (impact_nn z) (norm_nonneg _))
  have hmaj (r : ℝ) (hr : 0 ≤ r) := direct_int hh hl hu (ha r hr) hJ₀m L.coe_nonneg (fun z => (abs_of_nonneg (hJ₀0 z)).le)
  have hle (χ : Density) (hχ : ∀ v w, |χ v - χ w| ≤ (L:ℝ) * ‖v-w‖) (r : ℝ) (hr : 0 ≤ r) (z : Collision) :
      ‖‖z.1.2‖ ^ γ * half b (impact z) * step χ z * incoming (f r) z‖ ≤
        ‖z.1.2‖ ^ γ * half b (impact z) * J₀ z * incoming (f r) z := by
    have h₁ : 0 ≤ ‖z.1.2‖ ^ γ * half b (impact z) := mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (half_nn _ _)
    rw [norm_mul,norm_mul,Real.norm_of_nonneg h₁,Real.norm_of_nonneg (incoming_nn (ha r hr) z),Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (step_bound hχ L.coe_nonneg z) h₁) (incoming_nn (ha r hr) z)
  -- a bound that does not depend on the time
  obtain ⟨M,hM⟩ := (hE t ht0).2.2.2
  let D := (L:ℝ) * rateMass (fun θ => half b θ * |θ|) * (M^2 + 5*M^2)
  have hbd (χ : Density) (hχm : Measurable χ) (hχ : ∀ v w, |χ v - χ w| ≤ (L:ℝ) * ‖v-w‖) (r : ℝ) (hr : r ∈ Icc 0 t) :
      |∫ z, ‖z.1.2‖ ^ γ * half b (impact z) * step χ z * incoming (f r) z ∂collisionLaw| ≤ D := by
    have hr0 := hr.1
    have hadm := ha r hr0
    refine (abs_integral_le_integral_abs.trans (integral_mono (direct_int hh hl hu hadm (step_meas hχm) L.coe_nonneg
      (step_bound hχ L.coe_nonneg)).1.abs (hmaj r hr0).1 fun z => hle χ hχ r hr0 z)).trans ?_
    rw [(hmaj r hr0).2]
    have hR0 : 0 ≤ rateMass (fun θ => half b θ * |θ|) := ENNReal.toReal_nonneg
    have hpt : ∀ᵐ p : Pair, (∫ σ, ‖p.2‖ ^ γ * half b (angle p.2 σ) * J₀ (p,σ) ∂sphereLaw) * binaryDensity (f r) p ≤
        (L:ℝ) * rateMass (fun θ => half b θ * |θ|) * (binaryDensity (f r) p + ‖p.2‖^2 * binaryDensity (f r) p) := by
      filter_upwards [pair_norm_pos] with p hp
      have hk : p.2 ≠ 0 := norm_pos_iff.mp hp
      have e : (∫ σ, ‖p.2‖ ^ γ * half b (angle p.2 σ) * J₀ (p,σ) ∂sphereLaw) =
          ‖p.2‖ ^ (1+γ) * ((L:ℝ) * rateMass (fun θ => half b θ * |θ|)) := by
        rw [← rate_total hh.rate hk,← integral_const_mul,← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun σ => ?_)
        have e₁ : |angle p.2 σ| = angle p.2 σ := abs_of_nonneg (Real.arccos_nonneg _)
        simp only [J₀,impact,e₁]
        rw [Real.rpow_add hp,Real.rpow_one]
        ring
      rw [e]
      have h₁ := mul_le_mul_of_nonneg_right (soft_weight hl hu p.2) (binary_nn hadm p)
      have h₂ := mul_le_mul_of_nonneg_left h₁ (mul_nonneg L.coe_nonneg hR0)
      calc _ = (L:ℝ) * rateMass (fun θ => half b θ * |θ|) * (‖p.2‖ ^ (1+γ) * binaryDensity (f r) p) := by ring
        _ ≤ _ := h₂
        _ = _ := by ring
    have i₁ := binary_integrable hadm.2.2.1
    have i₂ := (binary_moment hadm).1
    have ht' := tame_trivial hadm (hM r hr)
    refine (integral_mono_of_nonneg (ae_of_all _ fun p => mul_nonneg (integral_nonneg fun σ => mul_nonneg
      (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (half_nn _ _)) (hJ₀0 _)) (binary_nn hadm p))
      ((i₁.add i₂).const_mul _) hpt).trans ?_
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg L.coe_nonneg hR0)
    have e : (∫ p : Pair, (binaryDensity (f r) + fun p => ‖p.2‖^2 * binaryDensity (f r) p) p) =
        (∫ p, binaryDensity (f r) p) + ∫ p : Pair, ‖p.2‖^2 * binaryDensity (f r) p := integral_add i₁ i₂
    change (∫ p : Pair, (binaryDensity (f r) + fun p => ‖p.2‖^2 * binaryDensity (f r) p) p) ≤ _
    rw [e]
    exact add_le_add (mass_square ht') (moment_le ht')
  have hlimH (r : ℝ) (hr : 0 ≤ r) : Tendsto (fun n => H n r) atTop (𝓝 (H₀ r)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n => (direct_int hh hl hu (ha r hr) (step_meas (hψm n)) L.coe_nonneg
      (step_bound (hψL n) L.coe_nonneg)).1.aestronglyMeasurable) (hmaj r hr).1 (fun n => ae_of_all _ (hle _ (hψL n) r hr))
      (ae_of_all _ fun z => ?_)
    exact (((hψl _).sub (hψl _)).const_mul _).mul_const _
  have hlimT : Tendsto (fun n => ∫ r in Ioc 0 t, H n r) atTop (𝓝 (∫ r in Ioc 0 t, H₀ r)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => D) (fun n => ?_) (integrable_const D) (fun n => ?_) ?_
    · refine (heq n).1.aestronglyMeasurable.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact hpair n r hr.1.le
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact hbd _ (hψm n) (hψL n) r ⟨hr.1.le,hr.2⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact hlimH r hr.1.le
  have hlimS (r : ℝ) (hr : 0 ≤ r) : Tendsto (fun n => ∫ v, ψ n v * f r v) atTop (𝓝 (∫ v, φ v * f r v)) := by
    have hadm := ha r hr
    refine tendsto_integral_of_dominated_convergence (fun v => C * f r v) (fun n => ((hψm n).mul hadm.1).aestronglyMeasurable)
      (hadm.2.2.1.const_mul C) (fun n => ae_of_all _ fun v => ?_) (ae_of_all _ fun v => (hψl v).mul_const _)
    rw [norm_mul,Real.norm_of_nonneg (hadm.2.1 v)]
    exact mul_le_mul_of_nonneg_right (hψb n v) (hadm.2.1 v)
  have hfin : (∫ v, φ v * f t v) - (∫ v, φ v * f 0 v) = ∫ r in Ioc 0 t, H₀ r := by
    refine tendsto_nhds_unique ((hlimS t ht).sub (hlimS 0 le_rfl)) (hlimT.congr fun n => ?_)
    rw [(heq n).2]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact (hpair n r hr.1.le).symm
  rw [Kac.densityLaw_integral (ha t ht).1 (ha t ht).2.1,Kac.densityLaw_integral (ha 0 le_rfl).1 (ha 0 le_rfl).2.1]
  have hform : (∫ r in Ioc 0 t, H₀ r) = ∫ s in Ioc 0 t, ∫ v, ∫ w, collisionMean γ (turned b) φ v w ∂densityLaw (f s) ∂densityLaw (f s) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact mean_form hl hu hh (ha r hr.1.le) hφc.measurable hφL L.coe_nonneg
  rw [← hform]
  linarith

end Kinetic.Outside
end
