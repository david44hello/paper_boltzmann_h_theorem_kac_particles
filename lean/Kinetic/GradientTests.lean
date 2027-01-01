module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.AngularSupport
public import Kinetic.DenseTests
public import Kinetic.IntegrableTimeSet
public import Kinetic.CompactPairing
public import Kinetic.OffAxisExhaust
public import Kinetic.GradientTime
public import Kinetic.LandauAdjoint

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic


open scoped ContDiff

def testsGradient (f : Density) (G : VectorField) (φ : Pair → ℝ) (i : Fin 3) :=
  (∫ z : Pair, G z i * φ z) = -(∫ z : Pair, binaryDensity f z * rotationD φ z i)

theorem measurable_testsGradient {f : Path} {G : CurrentL}
    (hf : Measurable (Function.uncurry f)) (hg : Measurable (Function.uncurry G))
    {φ : Pair → ℝ} (hp : ContDiff ℝ ∞ φ) (i : Fin 3) :
    MeasurableSet {t | testsGradient (f t) (G t) φ i} := by
  have h₁ := (component_measurable hg i).mul (hp.continuous.measurable.comp measurable_snd)
  have h₂ := (binary_family hf).mul ((rotationD_cont hp i).measurable.comp measurable_snd)
  exact measurableSet_eq_fun (h₁.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
    (h₂.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable.neg

def restrictedTest (K : Set Pair) {φ : Pair → ℝ} (hp : ContDiff ℝ ∞ φ) (i : Fin 3) :
    C(K,ℝ) × C(K,ℝ) :=
  (⟨fun z => φ z, hp.continuous.comp continuous_subtype_val⟩,
    ⟨fun z => rotationD φ z i,(rotationD_cont hp i).comp continuous_subtype_val⟩)

def compactPairing (K : Set Pair) (f : Density) (G : VectorField) (i : Fin 3)
    (p : C(K,ℝ) × C(K,ℝ)) :=
  (∫ z : K, G z.val i * p.1 z ∂(volume.comap (Subtype.val : K → Pair))) +
    ∫ z : K, binaryDensity f z.val * p.2 z ∂(volume.comap (Subtype.val : K → Pair))

theorem on_compact_tests {K : Set Pair} (hk : IsCompact K) {φ : Pair → ℝ}
    (hp : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ K) (f : Density) (G : VectorField) (i : Fin 3) :
    compactPairing K f G i (restrictedTest K hp i) = 0 ↔ testsGradient f G φ i := by
  rw [testsGradient,← add_eq_zero_iff_eq_neg]
  have h₁ (z) (hz : z ∉ K) : φ z = 0 := by
    by_contra hn
    exact hz (hs (subset_tsupport φ hn))
  have h₂ (z) (hz : z ∉ K) : rotationD φ z i = 0 :=
    rotationD_support (fun he => hz (hs he)) i
  rw [restrict_to_compact hk (fun z => G z i) φ h₁,
    restrict_to_compact hk (binaryDensity f) (fun z => rotationD φ z i) h₂]
  rfl

theorem joint_compact_tests {f : Path} {G : CurrentL} {μ : Measure ℝ}
    {K : Set Pair} (hk : IsCompact K) (hf : ∀ᵐ t ∂μ, Integrable (binaryDensity (f t)))
    (hg : ∀ᵐ t ∂μ, IntegrableOn (G t) K)
    (ht : ∀ φ : Pair → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ K →
      ∀ i, ∀ᵐ t ∂μ, testsGradient (f t) (G t) φ i) (i : Fin 3) :
    ∀ᵐ t ∂μ, ∀ φ : Pair → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ K →
      testsGradient (f t) (G t) φ i := by
  let S : Set (C(K,ℝ) × C(K,ℝ)) := {p | ∃ φ : Pair → ℝ, ∃ hp : ContDiff ℝ ∞ φ,
    tsupport φ ⊆ K ∧ p = restrictedTest K hp i}
  let J := fun t => compactPairing K (f t) (G t) i
  have hc : ∀ᵐ t ∂μ, Continuous (J t) := by
    filter_upwards [hf,hg] with t ht' ht''
    let p : Vel →L[ℝ] ℝ := EuclideanSpace.proj i
    have h' : IntegrableOn (fun z => G t z i) K := p.integrable_comp ht''
    exact ((continuous_on_compact_pairing hk h').comp continuous_fst).add
      ((continuous_on_compact_pairing hk ht'.integrableOn).comp continuous_snd)
  have he (x) (hx : x ∈ S) : ∀ᵐ t ∂μ, J t x = 0 := by
    obtain ⟨φ,hp,hs,rfl⟩ := hx
    filter_upwards [ht φ hp hs i] with t h
    exact (on_compact_tests hk hp hs _ _ i).mpr h
  filter_upwards [ae_all_continuous_tests hk S J hc he] with t hh
  intro φ hp hs
  exact (on_compact_tests hk hp hs _ _ i).mp (hh _ ⟨φ,hp,hs,rfl⟩)

end Kinetic
end
