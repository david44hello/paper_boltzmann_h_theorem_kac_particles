module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.GrazeDual
public import Kinetic.WeakLandau

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic

namespace Weak

variable {M C : ℝ} {κ : ℕ → ℝ}

/-- Weak convergence of the pair densities, tested by functions that converge almost everywhere. -/
theorem moving_limit (hκ : Tendsto κ atTop (𝓝 0)) {g : ℕ → Density} {h : Density}
    (hg : ∀ n, Tame M κ (g n)) (hh : Tame M κ h) (hw : WeakL1 g h) {Φ : ℕ → Pair → ℝ} {Φ₀ : Pair → ℝ}
    (hm : ∀ n, Measurable (Φ n)) (hm₀ : Measurable Φ₀) (hb : ∀ n z, |Φ n z| ≤ C) (hb₀ : ∀ z, |Φ₀ z| ≤ C)
    (ht : ∀ᵐ z : Pair, Tendsto (fun n => Φ n z) atTop (𝓝 (Φ₀ z))) :
    Tendsto (fun n => ∫ z : Pair, Φ n z * binaryDensity (g n) z) atTop
      (𝓝 (∫ z : Pair, Φ₀ z * binaryDensity h z)) := by
  have h₁ := pair_vanish hκ hg (Ψ := fun n z => Φ n z - Φ₀ z) (C := C+C) (fun n => (hm n).sub hm₀)
    (fun n z => (abs_sub _ _).trans (add_le_add (hb n z) (hb₀ z)))
    (ht.mono fun z hz => by simpa using hz.sub_const (Φ₀ z))
  have h₂ := h₁.add (binary_limit hκ hg hh hw hm₀ hb₀)
  rw [zero_add] at h₂
  refine h₂.congr fun n => ?_
  have hi := binary_integrable (hg n).adm.2.2.1
  have i₁ : Integrable (fun z => (Φ n z - Φ₀ z) * binaryDensity (g n) z) :=
    pair_bounded_int hi ((hm n).sub hm₀) (C := C+C) fun z =>
      (abs_sub _ _).trans (add_le_add (hb n z) (hb₀ z))
  rw [← integral_add i₁ (pair_bounded_int hi hm₀ hb₀)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only
  ring

end Weak

namespace Graze

open Weak

variable {β : ℕ → ℝ → ℝ} {u : Density} {Φ : Collision → ℝ} {C : ℝ} {Ψ : Fin 3 → Pair → ℝ}

/-- Fubini for a finite rate. -/
theorem Rate.int {β : ℝ → ℝ} (h : Rate β) (hm : Measurable Φ) (hb : ∀ z, |Φ z| ≤ C)
    (hu : Admissible u) :
    Integrable (fun z => β (impact z) * Φ z * incoming u z) collisionLaw ∧
    (∫ z, β (impact z) * Φ z * incoming u z ∂collisionLaw) =
      ∫ p : Pair, (∫ σ, β (angle p.2 σ) * Φ (p,σ) ∂sphereLaw) * binaryDensity u p := by
  let := sphere_prob
  have hr : Measurable (fun z : Collision => β (impact z)) := h.meas.comp impact_meas
  have hx := incoming_meas hu.1
  have hF := binary_measurable hu.1
  have hC : 0 ≤ C := (abs_nonneg _).trans (hb ((0,0),unitDir 0))
  have hi : Integrable (fun z => β (impact z) * Φ z * incoming u z) collisionLaw := by
    refine ⟨((hr.mul hm).mul hx).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have hle (z : Collision) : ENNReal.ofReal ‖β (impact z) * Φ z * incoming u z‖ ≤
        ENNReal.ofReal (β (impact z)) * ENNReal.ofReal (C * incoming u z) := by
      rw [← ENNReal.ofReal_mul (h.nn _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h₀ : 0 ≤ incoming u z := mul_nonneg (hu.2.1 _) (hu.2.1 _)
      rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (h.nn _),abs_of_nonneg h₀,mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hb z) h₀) (h.nn _)
    refine (lintegral_mono hle).trans_lt ?_
    have hm₂ : Measurable (fun z : Collision => ENNReal.ofReal (β (impact z)) *
        ENNReal.ofReal (C * incoming u z)) := hr.ennreal_ofReal.mul (hx.const_mul C).ennreal_ofReal
    rw [collisionLaw,lintegral_prod _ hm₂.aemeasurable]
    have he : (∫⁻ p : Pair, ∫⁻ σ, ENNReal.ofReal (β (impact (p,σ))) *
        ENNReal.ofReal (C * incoming u (p,σ)) ∂sphereLaw) =
        ∫⁻ p : Pair, (∫⁻ θ in Ioo (0:ℝ) Real.pi, ENNReal.ofReal (β θ * Real.sin θ / 2)) *
          ENNReal.ofReal (C * binaryDensity u p) := by
      refine lintegral_congr_ae ?_
      filter_upwards [pair_norm_pos] with p hp
      change (∫⁻ σ, ENNReal.ofReal (β (angle p.2 σ)) * ENNReal.ofReal (C * binaryDensity u p) ∂sphereLaw) = _
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
        sphere_angle h.meas h.nn (norm_pos_iff.mp hp)]
    rw [he,lintegral_const_mul' _ _ h.fin.ne]
    refine ENNReal.mul_lt_top h.fin ?_
    have := ((binary_integrable hu.2.2.1).const_mul C).2
    rwa [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun p => mul_nonneg hC (binary_nn hu p))] at this
  refine ⟨hi,?_⟩
  rw [collisionLaw,integral_prod _ hi]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  exact integral_mul_const (binaryDensity u p) (fun σ => β (angle p.2 σ) * Φ (p,σ))

/-- Exchange of the velocities before and after for odd and even functions. -/
theorem Rate.swap {β : ℝ → ℝ} (h : Rate β) (hm : Measurable Φ) (hb : ∀ z, |Φ z| ≤ C)
    (hu : Admissible u) {s : ℝ} (hs : ∀ z, Φ (reverseCollision z) = s * Φ z) (h1 : s * s = 1) :
    Integrable (fun z => β (impact z) * Φ z * outgoing u z) collisionLaw ∧
    (∫ z, β (impact z) * Φ z * outgoing u z ∂collisionLaw) =
      s * ∫ z, β (impact z) * Φ z * incoming u z ∂collisionLaw := by
  obtain ⟨hi,_⟩ := h.int hm hb hu
  let W (z : Collision) := β (impact z) * Φ z * incoming u z
  have hWm : Measurable W := ((h.meas.comp impact_meas).mul hm).mul (incoming_meas hu.1)
  have he (z : Collision) : β (impact z) * Φ z * outgoing u z = s * W (reverseCollision z) := by
    simp only [W,reverse_angle,hs,← outgoing_eq]
    linear_combination (-(β (impact z) * Φ z * outgoing u z)) * h1
  have hi' : Integrable (fun z => W (reverseCollision z)) collisionLaw :=
    reverse_preserving.integrable_comp_of_integrable (g := W) hi
  have hint : (∫ z, W (reverseCollision z) ∂collisionLaw) = ∫ z, W z ∂collisionLaw := by
    have := integral_map (μ := collisionLaw) reverseCollision_measurable.aemeasurable
      (f := W) hWm.aestronglyMeasurable
    rw [reverse_preserving.map_eq] at this
    exact this.symm
  simp_rw [he]
  exact ⟨hi'.const_mul s,by rw [integral_const_mul,hint]⟩

theorem Grazing.rate_int (h : Grazing β) (n : ℕ) (hm : Measurable Φ) (hb : ∀ z, |Φ z| ≤ C)
    (hu : Admissible u) :
    Integrable (fun z => β n (impact z) * Φ z * incoming u z) collisionLaw ∧
    (∫ z, β n (impact z) * Φ z * incoming u z ∂collisionLaw) =
      ∫ p : Pair, (∫ σ, β n (angle p.2 σ) * Φ (p,σ) ∂sphereLaw) * binaryDensity u p :=
  (h.rate n).int hm hb hu

theorem Grazing.rate_swap (h : Grazing β) (n : ℕ) (hm : Measurable Φ) (hb : ∀ z, |Φ z| ≤ C)
    (hu : Admissible u) {s : ℝ} (hs : ∀ z, Φ (reverseCollision z) = s * Φ z) (h1 : s * s = 1) :
    Integrable (fun z => β n (impact z) * Φ z * outgoing u z) collisionLaw ∧
    (∫ z, β n (impact z) * Φ z * outgoing u z ∂collisionLaw) =
      s * ∫ z, β n (impact z) * Φ z * incoming u z ∂collisionLaw :=
  (h.rate n).swap hm hb hu hs h1

/-- A field times a power of the relative speed. -/
def scale (s : ℝ) (Ψ : Fin 3 → Pair → ℝ) (i : Fin 3) (z : Pair) : ℝ := ‖z.2‖ ^ s * Ψ i z

theorem off_smooth {f : Pair → ℝ} (h₁ : ContDiff ℝ ∞ f) (h₃ : tsupport f ⊆ offAxis) (s : ℝ) :
    ContDiff ℝ ∞ (fun z : Pair => ‖z.2‖ ^ s * f z) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ tsupport f
  · have hz' : z.2 ≠ 0 := h₃ hz
    have hn : ContDiffAt ℝ ∞ (fun z : Pair => ‖z.2‖) z :=
      (contDiffAt_norm ℝ hz').comp z contDiffAt_snd
    exact (hn.rpow_const_of_ne (norm_ne_zero_iff.mpr hz')).mul h₁.contDiffAt
  · have he : (fun z : Pair => ‖z.2‖ ^ s * f z) =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hz] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy,mul_zero]
    exact contDiffAt_const.congr_of_eventuallyEq he

theorem scale_test (h : OffTest Ψ) (s : ℝ) : OffTest (scale s Ψ) :=
  ⟨fun i => off_smooth (h.smooth i) (h.off i) s,fun i => (h.compact i).mul_left,
    fun i => (tsupport_mul_subset_right (f := fun z : Pair => ‖z.2‖ ^ s) (g := Ψ i)).trans (h.off i)⟩

/-- A factor that depends only on the norm of the relative velocity commutes with the rotations. -/
theorem rotationD_radial {g F : Pair → ℝ} (hF : Differentiable ℝ F)
    (hgF : Differentiable ℝ fun z => g z * F z) (hg : ∀ c k l : Vel, ‖l‖ = ‖k‖ → g (c,l) = g (c,k))
    (z : Pair) (i : Fin 3) : rotationD (fun z => g z * F z) z i = g z * rotationD F z i := by
  obtain ⟨R,hR,hd,_⟩ := tangent_rotations i
  have h₁ := rotation_derivative hgF i R hR hd z
  have h₂ := (rotation_derivative hF i R hR hd z).const_mul (g z)
  have he : (fun t => g (z.1,R t z.2) * F (z.1,R t z.2)) = fun t => g z * F (z.1,R t z.2) := by
    funext t
    rw [hg z.1 z.2 _ ((R t).norm_map _)]
  rw [he] at h₁
  exact h₁.unique h₂

theorem divX_scale (h : OffTest Ψ) (s : ℝ) (z : Pair) :
    divX (scale s Ψ) z = ‖z.2‖ ^ s * divX Ψ z := by
  rw [divX,divX,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact rotationD_radial ((h.smooth i).differentiable (by simp))
    (((scale_test h s).smooth i).differentiable (by simp)) (fun c k l hl => by simp only [hl]) z i

theorem spinTest_scale (s : ℝ) (z : Pair) {l : Vel} (hl : ‖l‖ = ‖z.2‖) :
    spinTest (scale s Ψ) z l = ‖z.2‖ ^ s * spinTest Ψ z l := by
  simp only [spinTest,scale,hl,Fin.sum_univ_three]
  ring

theorem spin_joint (hY : ∀ i, Continuous (Ψ i)) :
    Measurable (fun z : Collision => spinTest Ψ z.1 (‖z.1.2‖ • z.2.val)) := by
  have hl : Continuous (fun z : Collision => ‖z.1.2‖ • z.2.val) := by fun_prop
  have ht (i : Fin 3) : Continuous (fun z : Collision => tangent i z.1.2) :=
    (tangentMap i).continuous.comp (continuous_snd.comp continuous_fst)
  have : Continuous (fun z : Collision => spinTest Ψ z.1 (‖z.1.2‖ • z.2.val)) := by
    unfold spinTest
    refine (continuous_finsetSum _ fun i _ => ?_).div_const 2
    exact ((ht i).inner hl).mul (((hY i).comp continuous_fst).add
      ((hY i).comp ((continuous_fst.comp continuous_fst).prodMk hl)))
  exact this.measurable

theorem spin_reverse (Ψ : Fin 3 → Pair → ℝ) (z : Collision) :
    spinTest Ψ (reverseCollision z).1 (‖(reverseCollision z).1.2‖ • (reverseCollision z).2.val) =
      -spinTest Ψ z.1 (‖z.1.2‖ • z.2.val) := by
  simp only [reverseCollision,norm_direction_scaled,restore_direction]
  exact spinTest_swap Ψ z.1.1 z.1.2 _

/-- The mean over the sphere is a measurable function of the pair. -/
theorem Grazing.mean_meas (h : Grazing β) (n : ℕ) (hm : Measurable Φ) :
    Measurable (fun p : Pair => ∫ σ, β n (angle p.2 σ) * Φ (p,σ) ∂sphereLaw) := by
  let := sphere_prob
  exact ((((h.meas n).comp impact_meas).mul hm).stronglyMeasurable.integral_prod_right'
    (ν := sphereLaw)).measurable

end Graze

end Kinetic
end
