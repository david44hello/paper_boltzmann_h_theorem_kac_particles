module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.WeakPair
public import Kinetic.Gradient
public import Kinetic.LandauChain
public import Kinetic.AngularSecond
public import Kinetic.LandauAdjoint
public import Kinetic.AngularSupport
public import Kinetic.PlanarSpin

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic

namespace Weak

variable {γ : ℝ} {u : Density}

/-- A functional dominated by a seminorm from a Hilbert space is represented by a vector. -/
theorem riesz_dominated {E F : Type*} [AddCommGroup E] [Module ℝ E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] (J : E →ₗ[ℝ] F) (l : E →ₗ[ℝ] ℝ) {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ x, |l x| ≤ A * ‖J x‖) : ∃ V : F, ‖V‖ ≤ A ∧ ∀ x, l x = inner ℝ V (J x) := by
  let P := LinearMap.range J
  have hz {x y : E} (he : J x = J y) : l x = l y := by
    have := h (x-y)
    rw [map_sub,map_sub,he,sub_self,norm_zero,mul_zero] at this
    exact sub_eq_zero.mp (abs_nonpos_iff.mp this)
  choose s hs using fun y : P => (LinearMap.mem_range.mp y.2)
  let m₀ : P →ₗ[ℝ] ℝ :=
    { toFun := fun y => l (s y)
      map_add' := by
        intro x y
        rw [← map_add]
        apply hz
        rw [map_add,hs,hs,hs]
        rfl
      map_smul' := by
        intro c x
        rw [RingHom.id_apply,← map_smul]
        apply hz
        rw [map_smul,hs,hs]
        rfl }
  let m : StrongDual ℝ P := m₀.mkContinuous A fun y => by
    have := h (s y)
    rw [hs] at this
    exact this
  obtain ⟨g,hg,hn⟩ := exists_extension_norm_eq P m
  refine ⟨(InnerProductSpace.toDual ℝ F).symm g,?_,fun x => ?_⟩
  · rw [LinearIsometryEquiv.norm_map,hn]
    exact m₀.mkContinuous_norm_le hA _
  · rw [InnerProductSpace.toDual_symm_apply]
    have hx : J x ∈ P := LinearMap.mem_range_self J x
    have h₁ : g (J x) = m ⟨J x,hx⟩ := hg ⟨J x,hx⟩
    rw [h₁]
    change l x = l (s ⟨J x,hx⟩)
    exact hz (hs ⟨J x,hx⟩).symm

/-- Smooth vector fields with compact support away from zero relative velocity. -/
structure OffTest (Ψ : Fin 3 → Pair → ℝ) : Prop where
  smooth : ∀ i, ContDiff ℝ ∞ (Ψ i)
  compact : ∀ i, HasCompactSupport (Ψ i)
  off : ∀ i, tsupport (Ψ i) ⊆ offAxis

/-- The angular divergence. -/
def divX (Ψ : Fin 3 → Pair → ℝ) (z : Pair) : ℝ := ∑ i, rotationD (Ψ i) z i

def ell (u : Density) (Ψ : Fin 3 → Pair → ℝ) : ℝ := -∫ z : Pair, divX Ψ z * binaryDensity u z

def quad (γ : ℝ) (u : Density) (Ψ : Fin 3 → Pair → ℝ) : ℝ :=
  ∫ z : Pair, (‖z.2‖ ^ (-γ) * ∑ i, Ψ i z ^ 2) * binaryDensity u z

theorem cc_bound {f : Pair → ℝ} (hc : Continuous f) (hs : HasCompactSupport f) : ∃ C, ∀ z, |f z| ≤ C :=
  hs.exists_bound_of_continuous hc

theorem rotationD_compact {f : Pair → ℝ} (hs : HasCompactSupport f) (i : Fin 3) :
    HasCompactSupport (fun z => rotationD f z i) := by
  refine hs.mono' fun z hz => ?_
  by_contra hn
  exact hz (rotationD_support hn i)

theorem divX_cont {Ψ : Fin 3 → Pair → ℝ} (h : OffTest Ψ) : Continuous (divX Ψ) :=
  continuous_finsetSum _ fun i _ => rotationD_cont (h.smooth i) i

theorem divX_bound {Ψ : Fin 3 → Pair → ℝ} (h : OffTest Ψ) : ∃ C, ∀ z, |divX Ψ z| ≤ C := by
  choose C hC using fun i => cc_bound (rotationD_cont (h.smooth i) i) (rotationD_compact (h.compact i) i)
  refine ⟨∑ i, C i,fun z => ?_⟩
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hC i z)

theorem weight_cont (hu : γ < 0) {Ψ : Fin 3 → Pair → ℝ} (h : OffTest Ψ) :
    Continuous (fun z : Pair => ‖z.2‖ ^ (-γ) * ∑ i, Ψ i z ^ 2) := by
  refine Continuous.mul ?_ (continuous_finsetSum _ fun i _ => ((h.smooth i).continuous.pow 2))
  exact continuous_snd.norm.rpow_const fun z => Or.inr (by linarith)

theorem weight_bound (hu : γ < 0) {Ψ : Fin 3 → Pair → ℝ} (h : OffTest Ψ) :
    ∃ C, ∀ z : Pair, |‖z.2‖ ^ (-γ) * ∑ i, Ψ i z ^ 2| ≤ C := by
  refine cc_bound (weight_cont hu h) (HasCompactSupport.mul_left ?_)
  have hsq (i) : HasCompactSupport (fun z => Ψ i z ^ 2) := by
    refine (h.compact i).mono fun z hz => ?_
    rw [Function.mem_support] at hz ⊢
    exact fun h0 => hz (by simp [h0])
  simp only [Fin.sum_univ_three]
  exact ((hsq 0).add (hsq 1)).add (hsq 2)

theorem pair_bounded_int {F : Pair → ℝ} (hF : Integrable F) {φ : Pair → ℝ} (hm : Measurable φ)
    {C : ℝ} (hb : ∀ z, |φ z| ≤ C) : Integrable (fun z => φ z * F z) :=
  hF.bdd_mul (c := C) hm.aestronglyMeasurable (ae_of_all _ hb)

/-- The tests form a linear space. -/
def testSpace : Submodule ℝ (Fin 3 → Pair → ℝ) where
  carrier := {Ψ | OffTest Ψ}
  zero_mem' := ⟨fun i => contDiff_const,fun i => HasCompactSupport.zero,fun i => by
    simp [tsupport]⟩
  add_mem' := by
    rintro Ψ Φ h k
    refine ⟨fun i => (h.smooth i).add (k.smooth i),fun i => (h.compact i).add (k.compact i),fun i => ?_⟩
    exact (tsupport_add _ _).trans (union_subset (h.off i) (k.off i))
  smul_mem' := by
    rintro c Ψ h
    refine ⟨fun i => contDiff_const.mul (h.smooth i),fun i => (h.compact i).mul_left,fun i => ?_⟩
    exact (tsupport_mul_subset_right (f := fun _ => c) (g := Ψ i)).trans (h.off i)

theorem rotationD_add {f g : Pair → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (z : Pair)
    (i : Fin 3) : rotationD (f+g) z i = rotationD f z i + rotationD g z i := by
  change fderiv ℝ (f+g) z _ = _
  rw [fderiv_add (hf.differentiable (by simp) z) (hg.differentiable (by simp) z)]
  rfl

theorem rotationD_smul (c : ℝ) {f : Pair → ℝ} (hf : ContDiff ℝ ∞ f) (z : Pair) (i : Fin 3) :
    rotationD (c • f) z i = c * rotationD f z i := by
  change fderiv ℝ (c • f) z _ = _
  rw [fderiv_const_smul (hf.differentiable (by simp) z)]
  rfl

theorem divX_int (hu : Admissible u) {Ψ : Fin 3 → Pair → ℝ} (h : OffTest Ψ) :
    Integrable (fun z => divX Ψ z * binaryDensity u z) := by
  obtain ⟨C,hC⟩ := divX_bound h
  exact pair_bounded_int (binary_integrable hu.2.2.1) (divX_cont h).measurable hC

theorem quad_int (hg : γ < 0) (hu : Admissible u) {Ψ : Fin 3 → Pair → ℝ} (h : OffTest Ψ) :
    Integrable (fun z : Pair => (‖z.2‖ ^ (-γ) * ∑ i, Ψ i z ^ 2) * binaryDensity u z) := by
  obtain ⟨C,hC⟩ := weight_bound hg h
  exact pair_bounded_int (binary_integrable hu.2.2.1) (weight_cont hg h).measurable hC

/-- The functional as a linear map. -/
def ellMap (hu : Admissible u) : testSpace →ₗ[ℝ] ℝ where
  toFun Ψ := ell u Ψ.1
  map_add' := by
    intro Ψ Φ
    have h := Ψ.2
    have k := Φ.2
    have e (z : Pair) : divX (Ψ.1+Φ.1) z * binaryDensity u z =
        divX Ψ.1 z * binaryDensity u z + divX Φ.1 z * binaryDensity u z := by
      rw [← add_mul]
      congr 1
      simp only [divX,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => rotationD_add (h.smooth i) (k.smooth i) z i
    change -(∫ z : Pair, divX (Ψ.1+Φ.1) z * binaryDensity u z) = _
    simp_rw [e]
    rw [integral_add (divX_int hu h) (divX_int hu k),neg_add]
    rfl
  map_smul' := by
    intro c Ψ
    have h := Ψ.2
    have e (z : Pair) : divX (c • Ψ.1) z * binaryDensity u z = c * (divX Ψ.1 z * binaryDensity u z) := by
      rw [← mul_assoc]
      congr 1
      simp only [divX,Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => rotationD_smul c (h.smooth i) z i
    change -(∫ z : Pair, divX (c • Ψ.1) z * binaryDensity u z) = _
    simp_rw [e]
    rw [integral_const_mul,RingHom.id_apply,smul_eq_mul,ell]
    ring

def weightAt (γ : ℝ) (u : Density) (z : Pair) : ℝ := ‖z.2‖ ^ (-γ) * binaryDensity u z

/-- The measure with the weight of the dual norm. -/
def dualMeasure (γ : ℝ) (u : Density) : Measure Pair :=
  volume.withDensity fun z => ENNReal.ofReal (weightAt γ u z)

theorem weightAt_meas (hu : Admissible u) : Measurable (weightAt γ u) :=
  (show Measurable (fun z : Pair => ‖z.2‖ ^ (-γ)) by fun_prop).mul (binary_measurable hu.1)

theorem weightAt_nn (hu : Admissible u) (z : Pair) : 0 ≤ weightAt γ u z :=
  mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (mul_nonneg (hu.2.1 _) (hu.2.1 _))

theorem dual_integral (hu : Admissible u) (f : Pair → ℝ) :
    (∫ z, f z ∂dualMeasure γ u) = ∫ z, weightAt γ u z * f z := by
  rw [dualMeasure,integral_withDensity_eq_integral_toReal_smul (weightAt_meas hu).ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [smul_eq_mul,ENNReal.toReal_ofReal (weightAt_nn (γ := γ) hu z)]

theorem dual_integrable (hu : Admissible u) (f : Pair → ℝ) :
    Integrable f (dualMeasure γ u) ↔ Integrable (fun z => weightAt γ u z * f z) := by
  rw [dualMeasure,integrable_withDensity_iff_integrable_smul' (weightAt_meas hu).ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [smul_eq_mul,ENNReal.toReal_ofReal (weightAt_nn (γ := γ) hu _)]

def vec (Ψ : Fin 3 → Pair → ℝ) (z : Pair) : Vel := WithLp.toLp 2 fun i => Ψ i z

theorem vec_norm (Ψ : Fin 3 → Pair → ℝ) (z : Pair) : ‖vec Ψ z‖^2 = ∑ i, Ψ i z ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [vec]

theorem vec_cont {Ψ : Fin 3 → Pair → ℝ} (h : OffTest Ψ) : Continuous (vec Ψ) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => (h.smooth i).continuous)

theorem vec_memLp (hg : γ < 0) (hu : Admissible u) {Ψ : Fin 3 → Pair → ℝ} (h : OffTest Ψ) :
    MemLp (vec Ψ) 2 (dualMeasure γ u) := by
  rw [memLp_two_iff_integrable_sq_norm (vec_cont h).aestronglyMeasurable,dual_integrable hu]
  refine (quad_int hg hu h).congr (ae_of_all _ fun z => ?_)
  simp only [vec_norm,weightAt]
  ring

/-- The embedding of the tests in the weighted Hilbert space. -/
def embed (hg : γ < 0) (hu : Admissible u) : testSpace →ₗ[ℝ] Lp Vel 2 (dualMeasure γ u) where
  toFun Ψ := (vec_memLp hg hu Ψ.2).toLp _
  map_add' := by
    intro Ψ Φ
    rw [← MemLp.toLp_add]
    congr 1
  map_smul' := by
    intro c Ψ
    rw [RingHom.id_apply,← MemLp.toLp_const_smul]
    congr 1

theorem embed_norm (hg : γ < 0) (hu : Admissible u) (Ψ : testSpace) :
    ‖embed hg hu Ψ‖^2 = quad γ u Ψ.1 := by
  have h₁ : ‖embed hg hu Ψ‖^2 = ∫ z, ‖vec Ψ.1 z‖^2 ∂dualMeasure γ u := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(vec_memLp hg hu Ψ.2).coeFn_toLp] with z hz
    have : (embed hg hu Ψ : Pair → Vel) z = vec Ψ.1 z := hz
    rw [this,real_inner_self_eq_norm_sq]
  rw [h₁,dual_integral hu,quad]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [vec_norm,weightAt]
  ring

theorem quad_nn (hu : Admissible u) (Ψ : Fin 3 → Pair → ℝ) : 0 ≤ quad γ u Ψ :=
  integral_nonneg fun z => mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
    (Finset.sum_nonneg fun i _ => sq_nonneg _)) (mul_nonneg (hu.2.1 _) (hu.2.1 _))

theorem ell_smul (hu : Admissible u) (c : ℝ) (Ψ : testSpace) :
    ell u (c • Ψ : testSpace).1 = c * ell u Ψ.1 := (ellMap hu).map_smul c Ψ

theorem quad_smul (c : ℝ) (Ψ : testSpace) : quad γ u (c • Ψ : testSpace).1 = c^2 * quad γ u Ψ.1 := by
  unfold quad
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have : (∑ i, (c • Ψ : testSpace).1 i z ^ 2) = c^2 * ∑ i, Ψ.1 i z ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (c * Ψ.1 i z)^2 = _
    ring
  simp only [this]
  ring

/-- Duality for the Landau production: a bound for all tests gives the angular derivative. -/
theorem landau_dual (hg : γ < 0) (hu : Admissible u) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ Ψ, OffTest Ψ → 4 * ell u Ψ - 2 * quad γ u Ψ ≤ c) : productionL γ u ≤ ENNReal.ofReal c := by
  let A := Real.sqrt (c/2)
  have hA : A^2 = c/2 := Real.sq_sqrt (by positivity)
  have hbound (Ψ : testSpace) : |ellMap hu Ψ| ≤ A * ‖embed hg hu Ψ‖ := by
    apply abs_le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,embed_norm,hA]
    change (ell u Ψ.1)^2 ≤ _
    set l := ell u Ψ.1
    set r := quad γ u Ψ.1
    have hr : 0 ≤ r := quad_nn hu _
    have hq (t : ℝ) : 4 * (t*l) - 2 * (t^2*r) ≤ c := by
      have := h _ (t • Ψ).2
      rwa [ell_smul hu,quad_smul] at this
    rcases hr.eq_or_lt with hr|hr
    · rw [← hr,mul_zero]
      have hl : l = 0 := by
        by_contra hl
        have := hq ((c+1)/(4*l))
        rw [← hr] at this
        have e : 4 * ((c+1)/(4*l)*l) = c+1 := by field_simp
        linarith
      rw [hl]
      norm_num
    · have := hq (l/r)
      have e : 4 * (l/r*l) - 2 * ((l/r)^2*r) = 2 * l^2/r := by field_simp; ring
      rw [e,div_le_iff₀ hr] at this
      linarith
  obtain ⟨V,hV,hr⟩ := riesz_dominated (embed hg hu) (ellMap hu) (Real.sqrt_nonneg _) hbound
  have hVm : StronglyMeasurable (V : Pair → Vel) := Lp.stronglyMeasurable V
  let G : VectorField := fun z => weightAt γ u z • V z
  have hVi : Integrable (fun z => weightAt γ u z * ‖V z‖^2) := by
    rw [← dual_integrable hu]
    exact (memLp_two_iff_integrable_sq_norm hVm.aestronglyMeasurable).mp (Lp.memLp V)
  have hVn : (∫ z, weightAt γ u z * ‖V z‖^2) = ‖V‖^2 := by
    rw [← dual_integral hu,← real_inner_self_eq_norm_sq,L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
  have hGm : Measurable G := (weightAt_meas hu).smul hVm.measurable
  have hpow : Continuous (fun z : Pair => ‖z.2‖ ^ (-γ)) :=
    continuous_snd.norm.rpow_const fun z => Or.inr (by linarith)
  have hloc : LocallyIntegrable G := by
    refine locallyIntegrable_iff.mpr fun K hK => ?_
    obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hpow.continuousOn
    have hw : IntegrableOn (fun z => weightAt γ u z) K := by
      refine ((binary_integrable hu.2.2.1).integrableOn.const_mul B).mono'
        (weightAt_meas hu).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
      have hp : 0 ≤ binaryDensity u z := mul_nonneg (hu.2.1 _) (hu.2.1 _)
      rw [weightAt,norm_mul,Real.norm_of_nonneg hp]
      exact mul_le_mul_of_nonneg_right (hB z hz) hp
    refine (hw.add hVi.integrableOn).mono' hGm.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    have h0 := weightAt_nn (γ := γ) hu z
    rw [norm_smul,Real.norm_of_nonneg h0]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (‖V z‖-1),norm_nonneg (V z)]
  have hgrad : AngularGradient u G := by
    refine ⟨hloc.locallyIntegrableOn _,ae_of_all _ fun z hz => ?_,fun φ h₁ h₂ h₃ i => ?_⟩
    · have : weightAt γ u z = 0 := by
        change ‖z.2‖ ^ (-γ) * pairValue u z.1 z.2 = 0
        rw [hz,mul_zero]
      change weightAt γ u z • V z = 0
      rw [this,zero_smul]
    · let Ψ : Fin 3 → Pair → ℝ := fun j => if j = i then φ else 0
      have hΨ : OffTest Ψ := by
        refine ⟨fun j => ?_,fun j => ?_,fun j => ?_⟩ <;> by_cases hj : j = i <;> simp only [Ψ,hj,if_true,if_false]
        · exact h₁
        · exact contDiff_const
        · exact h₂
        · exact HasCompactSupport.zero
        · exact h₃
        · simp [tsupport]
      have h₄ := hr ⟨Ψ,hΨ⟩
      have e₁ : divX Ψ = fun z => rotationD φ z i := by
        ext z
        rw [divX,Finset.sum_eq_single i]
        · simp only [Ψ,if_true]
        · intro j _ hj
          simp only [Ψ,hj,if_false]
          change fderiv ℝ (fun _ => (0:ℝ)) z _ = 0
          simp
        · simp
      have e₂ : ellMap hu ⟨Ψ,hΨ⟩ = -∫ z : Pair, pairValue u z.1 z.2 * rotationD φ z i := by
        change -(∫ z : Pair, divX Ψ z * binaryDensity u z) = _
        rw [e₁]
        congr 1
        exact integral_congr_ae (ae_of_all _ fun z => mul_comm _ _)
      have e₃ : inner ℝ V (embed hg hu ⟨Ψ,hΨ⟩) = ∫ z : Pair, G z i * φ z := by
        rw [L2.inner_def]
        have e₄ : (∫ z, inner ℝ (V z) ((embed hg hu ⟨Ψ,hΨ⟩ : Pair → Vel) z) ∂dualMeasure γ u) =
            ∫ z, V z i * φ z ∂dualMeasure γ u := by
          refine integral_congr_ae ?_
          filter_upwards [(vec_memLp hg hu hΨ).coeFn_toLp] with z hz
          have : (embed hg hu ⟨Ψ,hΨ⟩ : Pair → Vel) z = vec Ψ z := hz
          rw [this,vel_inner]
          fin_cases i <;> simp [vec,Ψ]
        rw [e₄,dual_integral hu]
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        change weightAt γ u z * (V z i * φ z) = (weightAt γ u z * V z i) * φ z
        ring
      rw [← e₃,← h₄,e₂]
  rw [production_eq_of_gradient hgrad,productionWith]
  have hpt : ∀ᵐ z : Pair, ENNReal.ofReal (‖z.2‖ ^ γ) * quadratic ‖G z‖ (pairValue u z.1 z.2) ≤
      ENNReal.ofReal (weightAt γ u z * ‖V z‖^2) := by
    filter_upwards [pair_norm_pos] with z hz
    have hp : 0 ≤ pairValue u z.1 z.2 := mul_nonneg (hu.2.1 _) (hu.2.1 _)
    have hk : 0 < ‖z.2‖ ^ γ := Real.rpow_pos_of_pos hz _
    have hk' : ‖z.2‖ ^ (-γ) = (‖z.2‖ ^ γ)⁻¹ := Real.rpow_neg hz.le _
    have hG : ‖G z‖ = weightAt γ u z * ‖V z‖ := by
      change ‖weightAt γ u z • V z‖ = _
      rw [norm_smul,Real.norm_of_nonneg (weightAt_nn hu z)]
    have hw : weightAt γ u z = (‖z.2‖ ^ γ)⁻¹ * pairValue u z.1 z.2 := by
      rw [← hk']
      rfl
    rcases hp.eq_or_lt with h0|h0
    · have : ‖G z‖ = 0 := by rw [hG,hw,← h0,mul_zero,zero_mul]
      rw [this]
      simp [quadratic]
    · rw [quadratic_pos_formula h0,← ENNReal.ofReal_mul hk.le,hG,hw]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      field_simp
  have hfin := lintegral_mono_ae hpt
  rw [← ofReal_integral_eq_lintegral_ofReal hVi (ae_of_all _ fun z =>
    mul_nonneg (weightAt_nn hu z) (sq_nonneg _)),hVn] at hfin
  refine (mul_le_mul_of_nonneg_left hfin (by positivity : (0:ℝ≥0∞) ≤ 2)).trans ?_
  have h2 : (2:ℝ≥0∞) * ENNReal.ofReal (‖V‖^2) = ENNReal.ofReal (2 * ‖V‖^2) := by
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
    simp
  rw [h2]
  refine ENNReal.ofReal_le_ofReal ?_
  have : ‖V‖^2 ≤ A^2 := pow_le_pow_left₀ (norm_nonneg _) hV 2
  rw [hA] at this
  linarith

end Weak

end Kinetic
end
