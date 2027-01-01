module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.WeakNoLoss
public import Kinetic.MetricL2

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic

namespace Weak

variable {M H T : ℝ}

/-- The production of a run is bounded by its data. -/
def runBudget (M H : ℝ) : ℝ := H + M + ∫ v, gaussianFloor v

theorem entropy_floor {g : Density} (hg : Admissible g) (hi : EntropyFinite g)
    (hb : mass g + energy g ≤ M) : -(M + ∫ v, gaussianFloor v) ≤ entropy g := by
  have h := shifted_integral hg hi
  have h0 : 0 ≤ ∫ v, shiftedEntropy g v := integral_nonneg (shiftedEntropy_nonneg hg.2.1)
  linarith [mass_nn hg]

theorem Run.budget {D : Dissipation} {v : Path} (h : Run M H T D v) :
    (total (D ∘ v) 0 T).toReal ≤ runBudget M H := by
  have hT : T ∈ Icc 0 T := ⟨h.pos.le,le_rfl⟩
  have := entropy_floor (h.adm T hT) (h.ent T hT) (h.bound T hT)
  unfold runBudget
  linarith [h.ineq T hT,h.start]

theorem root_le (x : ℝ) : Real.sqrt x ≤ 1 + |x| := by
  have h : Real.sqrt x ≤ Real.sqrt |x| := Real.sqrt_le_sqrt (le_abs_self x)
  have h₁ := Real.sq_sqrt (abs_nonneg x)
  nlinarith [Real.sqrt_nonneg |x|,sq_nonneg (Real.sqrt |x| - 1)]

theorem root_int {μ : Measure ℝ} [IsFiniteMeasure μ] {D : ℝ → ℝ} (hD : Integrable D μ) :
    Integrable (fun r => Real.sqrt (D r)) μ :=
  ((integrable_const (1:ℝ)).add hD.abs).mono'
    (Real.continuous_sqrt.comp_aestronglyMeasurable hD.aestronglyMeasurable)
    (ae_of_all _ fun r => by rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]; exact root_le _)

/-- Cauchy and Schwarz in time. -/
theorem root_integral {s t : ℝ} (hst : s ≤ t) {D : ℝ → ℝ} (hD : IntegrableOn D (Ioc s t))
    (h0 : ∀ r, 0 ≤ D r) :
    (∫ r in Ioc s t, Real.sqrt (D r)) ≤ Real.sqrt (t-s) * Real.sqrt (∫ r in Ioc s t, D r) := by
  let μ := volume.restrict (Ioc s t)
  have h₁ : MemLp (fun _ : ℝ => (1:ℝ)) 2 μ := memLp_const 1
  have h₂ : MemLp (fun r => Real.sqrt (D r)) 2 μ := by
    rw [memLp_two_iff_integrable_sq (root_int hD).aestronglyMeasurable]
    simp only [Real.sq_sqrt (h0 _)]
    exact hD
  have h := Transport.size_product h₁ h₂
  simp only [one_mul] at h
  refine h.trans (le_of_eq ?_)
  unfold Transport.size
  simp only [Real.sq_sqrt (h0 _),one_pow]
  congr 2
  simp [μ,hst]

/-- A weak formulation with a real functional for each time. -/
def Evolves (Q : Density → Density → ℝ) (u : Path) (T : ℝ) : Prop :=
  ∀ φ, IsTest φ → ∀ s t, 0 ≤ s → s < t → t ≤ T →
    IntegrableOn (fun r => Q φ (u r)) (Ioc s t) ∧
    (∫ v, φ v * (u t v - u s v)) = ∫ r in Ioc s t, Q φ (u r)

/-- The functional is bounded by the root of the production. -/
def Dominated (M H : ℝ) (Dₙ : ℕ → Dissipation) (Q : ℕ → Density → Density → ℝ) : Prop :=
  ∀ φ, IsTest φ → ∃ A, 0 ≤ A ∧ ∀ n w, Tame M (entropyLevel M H) w → Dₙ n w < ⊤ →
    |Q n φ w| ≤ A * Real.sqrt (Dₙ n w).toReal

theorem production_int {D : Dissipation} {v : Path} (h : Run M H T D v) :
    IntegrableOn (fun r => (D (v r)).toReal) (Ioc 0 T) :=
  integrable_toReal_of_lintegral_ne_top h.dmeas h.fin.ne

theorem production_total {D : Dissipation} {v : Path} (h : Run M H T D v) :
    (∫ r in Ioc 0 T, (D (v r)).toReal) ≤ runBudget M H := by
  refine le_trans (le_of_eq ?_) h.budget
  exact integral_toReal h.dmeas (ae_lt_top' h.dmeas h.fin.ne)

theorem test_difference {φ : Density} (hφ : IsTest φ) {f g : Density} (hf : Integrable f)
    (hg : Integrable g) : (∫ v, φ v * (f v - g v)) = (∫ v, φ v * f v) - ∫ v, φ v * g v := by
  obtain ⟨C,hC⟩ := test_bound hφ
  rw [← integral_sub (bounded_int hf (test_measurable hφ) hC) (bounded_int hg (test_measurable hφ) hC)]
  simp only [mul_sub]

/-- The common modulus of continuity in time. -/
theorem modulus_of_dominated {Dₙ : ℕ → Dissipation} {Q : ℕ → Density → Density → ℝ} {u : ℕ → Path}
    (hu : ∀ n, Run M H T (Dₙ n) (u n)) (he : ∀ n, Evolves (Q n) (u n) T)
    (hd : Dominated M H Dₙ Q) : TimeModulus u T := by
  intro φ hφ
  obtain ⟨A,hA,hb⟩ := hd φ hφ
  have key : ∀ n, ∀ s t, 0 ≤ s → s < t → t ≤ T →
      |(∫ v, φ v * u n t v) - ∫ v, φ v * u n s v| ≤
        A * Real.sqrt (runBudget M H) * Real.sqrt (t-s) := by
    intro n s t hs hst ht
    obtain ⟨hi,h⟩ := he n φ hφ s t hs hst ht
    have hsm : s ∈ Icc 0 T := ⟨hs,hst.le.trans ht⟩
    have htm : t ∈ Icc 0 T := ⟨hs.trans hst.le,ht⟩
    rw [← test_difference hφ ((hu n).adm t htm).2.2.1 ((hu n).adm s hsm).2.2.1,h]
    have hsub : Ioc s t ⊆ Ioc 0 T := Ioc_subset_Ioc hs ht
    have hD := (production_int (hu n)).mono_set hsub
    have hfin : ∀ᵐ r ∂volume.restrict (Ioc s t), Dₙ n (u n r) < ⊤ :=
      ae_restrict_of_ae_restrict_of_subset hsub (ae_lt_top' (hu n).dmeas (hu n).fin.ne)
    have hle : ∀ᵐ r ∂volume.restrict (Ioc s t), ‖Q n φ (u n r)‖ ≤
        A * Real.sqrt (Dₙ n (u n r)).toReal := by
      filter_upwards [hfin,ae_restrict_mem measurableSet_Ioc] with r hr hm
      exact hb n _ ((hu n).tame (Ioc_subset_Icc_self (hsub hm))) hr
    have h₁ := norm_integral_le_of_norm_le ((root_int hD).const_mul A) hle
    rw [Real.norm_eq_abs,integral_const_mul] at h₁
    refine h₁.trans ?_
    have h₂ := root_integral hst.le hD fun r => ENNReal.toReal_nonneg
    have h₃ : (∫ r in Ioc s t, (Dₙ n (u n r)).toReal) ≤ runBudget M H :=
      (setIntegral_mono_set (production_int (hu n)) (ae_of_all _ fun _ => ENNReal.toReal_nonneg)
        (ae_of_all _ hsub)).trans (production_total (hu n))
    have h₄ := Real.sqrt_le_sqrt h₃
    calc A * ∫ r in Ioc s t, Real.sqrt (Dₙ n (u n r)).toReal
        ≤ A * (Real.sqrt (t-s) * Real.sqrt (runBudget M H)) :=
          mul_le_mul_of_nonneg_left (h₂.trans (mul_le_mul_of_nonneg_left h₄ (Real.sqrt_nonneg _))) hA
      _ = _ := by ring
  refine ⟨A * Real.sqrt (runBudget M H),by positivity,fun n s hs t ht => ?_⟩
  rcases lt_trichotomy s t with hst|rfl|hst
  · rw [abs_of_pos (sub_pos.mpr hst)]
    exact key n s t hs.1 hst ht.2
  · simp
  · rw [abs_sub_comm,abs_sub_comm t s,abs_of_pos (sub_pos.mpr hst)]
    exact key n t s ht.1 hst hs.2

/-- Approximation of the functionals by weakly continuous bounded ones, with an error that the
root of the production controls. -/
def Approximable (M H : ℝ) (Dₙ : ℕ → Dissipation) (d : Dissipation)
    (Q : ℕ → Density → Density → ℝ) (q : Density → Density → ℝ) : Prop :=
  ∀ φ, IsTest φ → ∀ ε > 0, ∃ C : ℝ, ∃ R : ℕ → Density → ℝ, ∃ r : Density → ℝ,
    (∀ n w, Tame M (entropyLevel M H) w → |R n w| ≤ C) ∧
    (∀ w, Tame M (entropyLevel M H) w → |r w| ≤ C) ∧
    (∀ᶠ n in atTop, ∀ w, Tame M (entropyLevel M H) w → Dₙ n w < ⊤ →
      |Q n φ w - R n w| ≤ ε * Real.sqrt (Dₙ n w).toReal) ∧
    (∀ w, Tame M (entropyLevel M H) w → d w < ⊤ →
      |q φ w - r w| ≤ ε * Real.sqrt (d w).toReal) ∧
    (∀ p : ℕ → ℕ, StrictMono p → ∀ (g : ℕ → Density) h, (∀ n, Tame M (entropyLevel M H) (g n)) →
      Tame M (entropyLevel M H) h → WeakL1 g h → Tendsto (fun n => R (p n) (g n)) atTop (𝓝 (r h))) ∧
    (∀ n (w : Path), Measurable (Function.uncurry w) → Measurable fun t => R n (w t)) ∧
    (∀ w : Path, Measurable (Function.uncurry w) → Measurable fun t => r (w t))

/-- The limit satisfies the weak equation of the limit. -/
theorem evolves_limit {Dₙ : ℕ → Dissipation} {d : Dissipation}
    {Q : ℕ → Density → Density → ℝ} {q : Density → Density → ℝ} {u : ℕ → Path} {f : Path}
    (hu : ∀ n, Run M H T (Dₙ n) (u n)) (he : ∀ n, Evolves (Q n) (u n) T)
    (hq : Dominated M H (fun _ => d) (fun _ => q)) (ha : Approximable M H Dₙ d Q q)
    (hf : ∀ t ∈ Icc 0 T, Tame M (entropyLevel M H) (f t) ∧ WeakL1 (fun n => u n t) (f t))
    (hfm : Measurable (Function.uncurry f))
    (hdm : AEMeasurable (d ∘ f) (volume.restrict (Ioc 0 T))) (hfin : total (d ∘ f) 0 T < ⊤)
    (hdB : (total (d ∘ f) 0 T).toReal ≤ runBudget M H)
    (hqm : ∀ φ, IsTest φ → AEStronglyMeasurable (fun t => q φ (f t)) (volume.restrict (Ioc 0 T))) :
    Evolves q f T := by
  intro φ hφ s t hs hst ht
  have hsub : Ioc s t ⊆ Ioc 0 T := Ioc_subset_Ioc hs ht
  have hdi : IntegrableOn (fun r => (d (f r)).toReal) (Ioc 0 T) :=
    integrable_toReal_of_lintegral_ne_top hdm hfin.ne
  have hdt : (∫ r in Ioc 0 T, (d (f r)).toReal) ≤ runBudget M H := by
    refine le_trans (le_of_eq ?_) hdB
    exact integral_toReal hdm (ae_lt_top' hdm hfin.ne)
  have hdf : ∀ᵐ r ∂volume.restrict (Ioc s t), d (f r) < ⊤ :=
    ae_restrict_of_ae_restrict_of_subset hsub (ae_lt_top' hdm hfin.ne)
  have hmem : ∀ᵐ r ∂volume.restrict (Ioc s t), r ∈ Icc 0 T :=
    (ae_restrict_mem measurableSet_Ioc).mono fun r hr => Ioc_subset_Icc_self (hsub hr)
  obtain ⟨A,hA,hb⟩ := hq φ hφ
  have hqi : IntegrableOn (fun r => q φ (f r)) (Ioc s t) := by
    refine ((root_int (hdi.mono_set hsub)).const_mul A).mono' ((hqm φ hφ).mono_set hsub) ?_
    filter_upwards [hdf,hmem] with r h₁ h₂
    exact hb 0 _ (hf r h₂).1 h₁
  refine ⟨hqi,?_⟩
  have hB : 0 ≤ runBudget M H := ENNReal.toReal_nonneg.trans hdB
  have hsm : s ∈ Icc 0 T := ⟨hs,hst.le.trans ht⟩
  have htm : t ∈ Icc 0 T := ⟨hs.trans hst.le,ht⟩
  let L := T + runBudget M H + 1
  have hL : 0 < L := by have := (hu 0).pos; positivity
  have hroot {D : ℝ → ℝ} (h0 : ∀ r, 0 ≤ D r) (hD : IntegrableOn D (Ioc 0 T))
      (hDB : (∫ r in Ioc 0 T, D r) ≤ runBudget M H) : (∫ r in Ioc s t, Real.sqrt (D r)) ≤ L := by
    have h₁ : (∫ r in Ioc s t, Real.sqrt (D r)) ≤ ∫ r in Ioc 0 T, Real.sqrt (D r) :=
      setIntegral_mono_set (root_int hD) (ae_of_all _ fun _ => Real.sqrt_nonneg _) (ae_of_all _ hsub)
    have h₂ : (∫ r in Ioc 0 T, Real.sqrt (D r)) ≤ ∫ r in Ioc 0 T, (1 + D r) := by
      refine integral_mono (root_int hD) ((integrable_const (1:ℝ)).add hD) fun r => ?_
      have := root_le (D r)
      rwa [abs_of_nonneg (h0 r)] at this
    have h₃ : (∫ r in Ioc 0 T, (1 + D r)) = T + ∫ r in Ioc 0 T, D r := by
      rw [integral_add (integrable_const (1:ℝ)) hD]
      simp [(hu 0).pos.le]
    unfold L
    linarith
  have hlim : Tendsto (fun n => ∫ r in Ioc s t, Q n φ (u n r)) atTop
      (𝓝 (∫ v, φ v * (f t v - f s v))) := by
    rw [test_difference hφ (hf t htm).1.adm.2.2.1 (hf s hsm).1.adm.2.2.1]
    refine (((hf t htm).2 φ (test_measurable hφ) (test_bound hφ)).sub
      ((hf s hsm).2 φ (test_measurable hφ) (test_bound hφ))).congr fun n => ?_
    rw [← (he n φ hφ s t hs hst ht).2,
      test_difference hφ ((hu n).adm t htm).2.2.1 ((hu n).adm s hsm).2.2.1]
  by_contra hne
  have hpos : 0 < |(∫ v, φ v * (f t v - f s v)) - ∫ r in Ioc s t, q φ (f r)| :=
    abs_pos.mpr (sub_ne_zero.mpr hne)
  set z := |(∫ v, φ v * (f t v - f s v)) - ∫ r in Ioc s t, q φ (f r)| with hz
  obtain ⟨C,R,r,hR,hr,hQR,hqr,hcv,hRm,hrm⟩ := ha φ hφ (z/(4*L)) (by positivity)
  have hRi (n) : IntegrableOn (fun x => R n (u n x)) (Ioc s t) := by
    refine Integrable.mono' (integrable_const C) (hRm n _ (hu n).meas).aestronglyMeasurable ?_
    filter_upwards [hmem] with x hx
    exact hR n _ ((hu n).tame hx)
  have hri : IntegrableOn (fun x => r (f x)) (Ioc s t) := by
    refine Integrable.mono' (integrable_const C) (hrm _ hfm).aestronglyMeasurable ?_
    filter_upwards [hmem] with x hx
    exact hr _ (hf x hx).1
  have hRl : Tendsto (fun n => ∫ x in Ioc s t, R n (u n x)) atTop (𝓝 (∫ x in Ioc s t, r (f x))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun n => (hRi n).aestronglyMeasurable) (integrable_const C) (fun n => ?_) ?_
    · filter_upwards [hmem] with x hx
      exact hR n _ ((hu n).tame hx)
    · filter_upwards [hmem] with x hx
      exact hcv id strictMono_id _ _ (fun n => (hu n).tame hx) (hf x hx).1 (hf x hx).2
  have herr {a b D : ℝ → ℝ} (hai : IntegrableOn a (Ioc s t)) (hbi : IntegrableOn b (Ioc s t))
      (h0 : ∀ r, 0 ≤ D r) (hD : IntegrableOn D (Ioc 0 T)) (hDB : (∫ r in Ioc 0 T, D r) ≤ runBudget M H)
      (hab : ∀ᵐ x ∂volume.restrict (Ioc s t), |a x - b x| ≤ z/(4*L) * Real.sqrt (D x)) :
      |(∫ x in Ioc s t, a x) - ∫ x in Ioc s t, b x| ≤ z/4 := by
    rw [← integral_sub hai hbi]
    have h₁ := norm_integral_le_of_norm_le (f := fun x => a x - b x)
      ((root_int (hD.mono_set hsub)).const_mul (z/(4*L))) hab
    rw [Real.norm_eq_abs,integral_const_mul] at h₁
    refine h₁.trans ((mul_le_mul_of_nonneg_left (hroot h0 hD hDB) (by positivity)).trans_eq ?_)
    field_simp
  have h₂ : |(∫ x in Ioc s t, q φ (f x)) - ∫ x in Ioc s t, r (f x)| ≤ z/4 := by
    refine herr hqi hri (fun _ => ENNReal.toReal_nonneg) hdi hdt ?_
    filter_upwards [hdf,hmem] with x h₁ h₂
    exact hqr _ (hf x h₂).1 h₁
  have h₁ : |(∫ v, φ v * (f t v - f s v)) - ∫ x in Ioc s t, r (f x)| ≤ z/4 := by
    refine le_of_tendsto (hlim.sub hRl).abs ?_
    filter_upwards [hQR] with n hn
    refine herr (he n φ hφ s t hs hst ht).1 (hRi n) (fun _ => ENNReal.toReal_nonneg)
      (production_int (hu n)) (production_total (hu n)) ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub
      (ae_lt_top' (hu n).dmeas (hu n).fin.ne),hmem] with x h₁ h₂
    exact hn _ ((hu n).tame h₂) h₁
  have h₃ : z ≤ z/4 + z/4 := by
    rw [hz]
    calc |(∫ v, φ v * (f t v - f s v)) - ∫ r in Ioc s t, q φ (f r)|
        = |((∫ v, φ v * (f t v - f s v)) - ∫ x in Ioc s t, r (f x)) -
            ((∫ x in Ioc s t, q φ (f x)) - ∫ x in Ioc s t, r (f x))| := by congr 1; ring
      _ ≤ _ := (abs_sub _ _).trans (add_le_add h₁ h₂)
  linarith

/-- Fatou for the productions along a sequence of runs. -/
theorem total_lower {Dₙ : ℕ → Dissipation} {d : Dissipation} {u : ℕ → Path} {f : Path}
    (hu : ∀ n, Run M H T (Dₙ n) (u n))
    (hlow : ∀ᵐ t ∂volume.restrict (Ioc 0 T), d (f t) ≤ liminf (fun n => Dₙ n (u n t)) atTop) :
    total (d ∘ f) 0 T ≤ ENNReal.ofReal (runBudget M H) := by
  refine (lintegral_mono_ae hlow).trans ((lintegral_liminf_le' fun n => (hu n).dmeas).trans ?_)
  refine liminf_le_of_frequently_le' (Eventually.of_forall fun n => ?_).frequently
  exact (ENNReal.ofReal_toReal (hu n).fin.ne).symm.le.trans (ENNReal.ofReal_le_ofReal (hu n).budget)

end Weak

end Kinetic
end
