module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacLawCut
public import Kinetic.WeakLandau
public import Kinetic.Selected

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic.Kac
open Weak

variable {γ : ℝ} {f u : Density}

theorem dens_pair (a : ℝ) : Measurable fun p : (Cloud × Pair) × Pair => dens p.1.1 (p.2.1 + a • p.2.2) :=
  dens_joint (measurable_fst.comp measurable_fst) (by fun_prop)

private theorem integrate_three {v₁ v₂ v₃ : (Cloud × Pair) × Pair → ℝ} (h₁ : Measurable v₁) (h₂ : Measurable v₂)
    (h₃ : Measurable v₃) : Measurable fun p : Cloud × Pair => -(∫ x : Pair, v₁ (p,x) * v₂ (p,x) * v₃ (p,x)) :=
  (((h₁.mul h₂).mul h₃).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable.neg

private theorem kernel_cloud (k : Pair × Pair → ℝ) (hk : Continuous k) :
    Measurable fun p : (Cloud × Pair) × Pair => k (p.1.2,p.2) :=
  hk.measurable.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)

theorem smoothed_cloud (n : ℕ) (i : Fin 3) :
    Measurable fun p : Cloud × Pair => smoothed n (dens p.1) i p.2 := by
  have h₁ := dens_pair (1/2)
  have h₂ := dens_pair (-(1/2))
  simp only [neg_smul,← sub_eq_add_neg] at h₂
  exact integrate_three h₁ h₂ (kernel_cloud _ (rotation_joint_continuous n i))

/-- The selected angular derivative, measurable in the cloud and the pair. -/
theorem selected_cloud : Measurable fun p : Cloud × Pair => selected (dens p.1) p.2 := by
  let F : Cloud × Pair → Fin 3 → ℝ := fun x i => limsup (fun n => smoothed n (dens x.1) i x.2) atTop
  have hF : Measurable F := measurable_pi_iff.mpr fun i => measurable_coord_limit fun n => smoothed_cloud n i
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).measurable.comp hF

/-- The right side of the Landau equation is a measurable function of the cloud. -/
theorem landau_pairing_cloud (γ : ℝ) (hf : IsTest f) :
    Measurable (fun μ : Cloud => pairing γ .landau f (dens μ)) := by
  have hpm : Measurable (fun p : Cloud × Pair => -(‖p.2.2‖ ^ γ)) := by fun_prop
  have hm : Measurable (fun p : Cloud × Pair => inner ℝ ((-(‖p.2.2‖ ^ γ)) • selected (dens p.1) p.2)
      (testL f p.2)) := (hpm.smul selected_cloud).inner ((Weak.testL_meas hf.1).comp measurable_snd)
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable.const_mul 2

theorem binary_cloud : Measurable fun p : Cloud × Pair => binaryDensity (dens p.1) p.2 := by
  have h₁ : Measurable fun p : Cloud × Pair => dens p.1 (p.2.1 + (1/2:ℝ) • p.2.2) :=
    dens_joint measurable_fst (by fun_prop)
  have h₂ : Measurable fun p : Cloud × Pair => dens p.1 (p.2.1 - (1/2:ℝ) • p.2.2) :=
    dens_joint measurable_fst (by fun_prop)
  exact h₁.mul h₂

theorem ell_cloud {Ψ : Fin 3 → Pair → ℝ} (hΨ : OffTest Ψ) : Measurable fun μ : Cloud => ell (dens μ) Ψ := by
  have : Measurable (fun p : Cloud × Pair => divX Ψ p.2 * binaryDensity (dens p.1) p.2) :=
    ((divX_cont hΨ).measurable.comp measurable_snd).mul binary_cloud
  exact (this.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable.neg

theorem quad_cloud (hg : γ < 0) {Ψ : Fin 3 → Pair → ℝ} (hΨ : OffTest Ψ) :
    Measurable fun μ : Cloud => quad γ (dens μ) Ψ := by
  have : Measurable (fun p : Cloud × Pair => (‖p.2.2‖ ^ (-γ) * ∑ i, Ψ i p.2 ^ 2) * binaryDensity (dens p.1) p.2) :=
    ((weight_cont hg hΨ).measurable.comp measurable_snd).mul binary_cloud
  exact (this.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

/-- The compact sets of pairs that exhaust the pairs with a relative velocity. -/
def ring (N : ℕ) : Set Pair := {p | ‖p‖ ≤ N}

/-- Countably many tests approximate each test with its angular divergence, boundedly and pointwise. -/
theorem countable_fields : ∃ Φ : ℕ → Fin 3 → Pair → ℝ, (∀ j, OffTest (Φ j)) ∧ ∀ Ψ, OffTest Ψ →
    ∃ q : ℕ → ℕ, (∃ C : ℝ, ∀ k z, |divX (Φ (q k)) z| ≤ C ∧ (∀ i, |Φ (q k) i z| ≤ C) ∧ (C < ‖z‖ → ∀ i, Φ (q k) i z = 0)) ∧
      ∀ z, Tendsto (fun k => divX (Φ (q k)) z) atTop (𝓝 (divX Ψ z)) ∧
        ∀ i, Tendsto (fun k => Φ (q k) i z) atTop (𝓝 (Ψ i z)) := by
  let S (N : ℕ) : Set (C(Pair, ℝ) × (Fin 3 → C(Pair, ℝ))) := {x | OffTest (fun i z => x.2 i z) ∧
    (∀ z, x.1 z = divX (fun i z => x.2 i z) z) ∧ (∀ z, |x.1 z| ≤ N) ∧ (∀ i z, |x.2 i z| ≤ N) ∧
    ∀ i z, (N:ℝ) < ‖z‖ → x.2 i z = 0}
  have hz : OffTest (fun (_ : Fin 3) (_ : Pair) => (0:ℝ)) :=
    ⟨fun i => contDiff_const,fun i => HasCompactSupport.zero,fun i => by simp [tsupport]⟩
  have hdz (z : Pair) : divX (fun (_ : Fin 3) (_ : Pair) => (0:ℝ)) z = 0 := by
    simp [divX,rotationD]
  have h0 (N) : (S N).Nonempty := ⟨0,hz,fun z => (hdz z).symm,fun z => by simp,fun i z => by simp,fun i z _ => rfl⟩
  have hd (N) : ∃ v : ℕ → S N, DenseRange v := by
    have := (h0 N).to_subtype
    exact TopologicalSpace.exists_dense_seq (S N)
  choose v hv using hd
  refine ⟨fun j i z => (v j.unpair.1 j.unpair.2 : C(Pair, ℝ) × (Fin 3 → C(Pair, ℝ))).2 i z,fun j => (v _ _).2.1,
    fun Ψ hΨ => ?_⟩
  obtain ⟨C₁,hC₁⟩ := divX_bound hΨ
  choose C₂ hC₂ using fun i => cc_bound (hΨ.smooth i).continuous (hΨ.compact i)
  have hR (i) : ∃ R, ∀ z : Pair, R < ‖z‖ → Ψ i z = 0 := by
    obtain ⟨R,hR⟩ := (hΨ.compact i).isCompact.isBounded.subset_closedBall 0
    refine ⟨R,fun z hz => image_eq_zero_of_notMem_tsupport fun hm => ?_⟩
    exact absurd (mem_closedBall_zero_iff.mp (hR hm)) (not_le.mpr hz)
  choose R hR using hR
  obtain ⟨N,hN⟩ := exists_nat_ge (C₁ + ∑ i, (|C₂ i| + |R i|))
  have hC₁0 : 0 ≤ C₁ := (abs_nonneg _).trans (hC₁ 0)
  have hpos (i) : |C₂ i| + |R i| ≤ ∑ i, (|C₂ i| + |R i|) :=
    Finset.single_le_sum (f := fun i => |C₂ i| + |R i|) (fun i _ => by positivity) (Finset.mem_univ i)
  have hsum : 0 ≤ ∑ i, (|C₂ i| + |R i|) := Finset.sum_nonneg fun i _ => by positivity
  let x : S N := ⟨(⟨divX Ψ,divX_cont hΨ⟩,fun i => ⟨Ψ i,(hΨ.smooth i).continuous⟩),hΨ,fun z => rfl,
    fun z => (hC₁ z).trans (by linarith),
    fun i z => (hC₂ i z).trans (by linarith [hpos i,le_abs_self (C₂ i),abs_nonneg (R i)]),
    fun i z hz => hR i z (by linarith [hpos i,le_abs_self (R i),abs_nonneg (C₂ i)])⟩
  obtain ⟨w,hw,hl⟩ := mem_closure_iff_seq_limit.mp (hv N x)
  choose r hr using hw
  have hq (k : ℕ) : ((v (Nat.pair N (r k)).unpair.1 (Nat.pair N (r k)).unpair.2 :
      C(Pair, ℝ) × (Fin 3 → C(Pair, ℝ)))) = (w k : C(Pair, ℝ) × (Fin 3 → C(Pair, ℝ))) := by
    rw [Nat.unpair_pair,← hr k]
  refine ⟨fun k => Nat.pair N (r k),⟨N,fun k z => ?_⟩,fun z => ?_⟩
  · simp only [hq k]
    have h := (w k).2
    refine ⟨?_,fun i => h.2.2.2.1 i z,fun hz i => h.2.2.2.2 i z hz⟩
    rw [← h.2.1 z]
    exact h.2.2.1 z
  · have hc : Tendsto (fun k => ((w k : S N) : C(Pair, ℝ) × (Fin 3 → C(Pair, ℝ)))) atTop (𝓝 x.1) :=
      (continuous_subtype_val.tendsto x).comp hl
    simp only [hq]
    constructor
    · have h₁ : Tendsto (fun k => (w k).1.1 z) atTop (𝓝 (divX Ψ z)) :=
        ((continuous_eval_const (F := C(Pair, ℝ)) z).tendsto _).comp
          ((continuous_fst.tendsto _).comp hc)
      exact h₁.congr fun k => (w k).2.2.1 z
    · intro i
      exact ((continuous_eval_const (F := C(Pair, ℝ)) z).tendsto _).comp
        (((continuous_apply i).tendsto _).comp ((continuous_snd.tendsto _).comp hc))

/-- The countable family of the tests. -/
def fields : ℕ → Fin 3 → Pair → ℝ := Classical.choose countable_fields
theorem fields_test (j : ℕ) : OffTest (fields j) := (Classical.choose_spec countable_fields).1 j

/-- The dual form of the Landau production over the countable family. -/
def landauC (γ : ℝ) (μ : Cloud) : ℝ≥0∞ :=
  ⨆ j, ENNReal.ofReal (4 * ell (dens μ) (fields j) - 2 * quad γ (dens μ) (fields j))

theorem landauC_meas (hg : γ < 0) : Measurable (landauC γ) :=
  Measurable.iSup fun j => (((ell_cloud (fields_test j)).const_mul 4).sub
    ((quad_cloud hg (fields_test j)).const_mul 2)).ennreal_ofReal

/-- The countable family gives the whole production. -/
theorem landau_sup (hg : γ < 0) (hu : Admissible u) : productionL γ u =
    ⨆ j, ENNReal.ofReal (4 * ell u (fields j) - 2 * quad γ u (fields j)) := by
  apply le_antisymm
  · by_cases htop : (⨆ j, ENNReal.ofReal (4 * ell u (fields j) - 2 * quad γ u (fields j))) = ⊤
    · rw [htop]
      exact le_top
    rw [← ENNReal.ofReal_toReal htop]
    refine landau_dual hg hu ENNReal.toReal_nonneg fun Ψ hΨ => ?_
    obtain ⟨q,⟨C,hC⟩,hlim⟩ := (Classical.choose_spec countable_fields).2 Ψ hΨ
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 0).1
    have hbi := binary_integrable hu.2.2.1
    have hbm := binary_measurable hu.1
    have l₁ : Tendsto (fun k => ell u (fields (q k))) atTop (𝓝 (ell u Ψ)) := by
      refine Tendsto.neg (tendsto_integral_of_dominated_convergence (fun z => C * binaryDensity u z)
        (fun k => ((divX_cont (fields_test _)).measurable.mul hbm).aestronglyMeasurable) (hbi.const_mul C)
        (fun k => ae_of_all _ fun z => ?_) (ae_of_all _ fun z => (hlim z).1.mul_const _))
      rw [norm_mul,Real.norm_of_nonneg (binary_nn hu z)]
      exact mul_le_mul_of_nonneg_right (hC k z).1 (binary_nn hu z)
    have l₂ : Tendsto (fun k => quad γ u (fields (q k))) atTop (𝓝 (quad γ u Ψ)) := by
      refine tendsto_integral_of_dominated_convergence (fun z => (C ^ (-γ) * (3*C^2)) * binaryDensity u z)
        (fun k => ((weight_cont hg (fields_test _)).measurable.mul hbm).aestronglyMeasurable) (hbi.const_mul _)
        (fun k => ae_of_all _ fun z => ?_) (ae_of_all _ fun z => ?_)
      · have hw0 : 0 ≤ ‖z.2‖ ^ (-γ) * ∑ i, fields (q k) i z ^ 2 :=
          mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Finset.sum_nonneg fun i _ => sq_nonneg _)
        rw [norm_mul,Real.norm_of_nonneg (binary_nn hu z),Real.norm_of_nonneg hw0]
        refine mul_le_mul_of_nonneg_right ?_ (binary_nn hu z)
        by_cases hz : C < ‖z‖
        · have : ∑ i, fields (q k) i z ^ 2 = 0 := Finset.sum_eq_zero fun i _ => by
            have := (hC k z).2.2 hz i
            change fields (q k) i z = 0 at this
            rw [this]
            norm_num
          rw [this,mul_zero]
          positivity
        · have hz' : ‖z.2‖ ≤ C := (norm_snd_le z).trans (not_lt.mp hz)
          refine mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) hz' (by linarith)) ?_
            (Finset.sum_nonneg fun i _ => sq_nonneg _) (by positivity)
          have hsq (i) : fields (q k) i z ^ 2 ≤ C^2 := by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) ((hC k z).2.1 i) 2
          simp only [Fin.sum_univ_three]
          linarith [hsq 0,hsq 1,hsq 2]
      · refine Tendsto.mul_const _ (Tendsto.const_mul _ (tendsto_finsetSum _ fun i _ => ?_))
        exact ((hlim z).2 i).pow 2
    refine le_of_tendsto' ((l₁.const_mul 4).sub (l₂.const_mul 2)) fun k => ?_
    refine (le_max_left _ 0).trans ?_
    rw [← ENNReal.toReal_ofReal']
    exact ENNReal.toReal_mono htop (le_iSup (fun j => ENNReal.ofReal (4 * ell u (fields j) -
      2 * quad γ u (fields j))) (q k))
  · refine iSup_le fun j => ?_
    by_cases htop : productionL γ u = ⊤
    · rw [htop]
      exact le_top
    exact ENNReal.ofReal_le_of_le_toReal (landau_tests hg hu (lt_top_iff_ne_top.mpr htop) (fields_test j))

/-- For a cloud with a density and a finite energy the dual form is the Landau production. -/
theorem landauC_eq (hg : γ < 0) {μ : Cloud} (hμ : (μ : Measure Vel) ≪ volume) (hw : warmth μ < ⊤) :
    landauC γ μ = productionL γ (dens μ) := (landau_sup hg (dens_state hμ hw).1).symm

end Kinetic.Kac
end
