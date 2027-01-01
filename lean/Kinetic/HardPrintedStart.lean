module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.HardPrintedSystem
public import Kinetic.KacSharp
public import Kinetic.KacChaosAlong

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Printed.Build
open Kac

/-! Independent particles satisfy the conditions on the initial states. -/

variable {f₀ : Density} {n : ℕ} {γ : ℝ} {b : ℝ → ℝ}

/-- A function of two different particles, for independent velocities. -/
theorem tensor_two (h0 : ProbState f₀) {N : ℕ} {φ ψ : Density} (hφ : Integrable fun v => φ v * f₀ v) (hψ : Integrable fun v => ψ v * f₀ v)
    {i j : Fin N} (hij : i ≠ j) : Integrable (fun V => φ (V i) * ψ (V j) * tensor f₀ N V) ∧
      (∫ V : State N, φ (V i) * ψ (V j) * tensor f₀ N V) = (∫ v, φ v * f₀ v) * ∫ v, ψ v * f₀ v := by
  let F (l : Fin N) : Density := if l = i then (fun v => φ v * f₀ v) else if l = j then (fun v => ψ v * f₀ v) else f₀
  have e (V : State N) : φ (V i) * ψ (V j) * tensor f₀ N V = ∏ l, F l (V l) := by
    have h₁ : ∀ l, F l (V l) = ((if l = i then φ (V i) else 1) * (if l = j then ψ (V j) else 1)) * f₀ (V l) := by
      intro l
      simp only [F]
      by_cases h₁ : l = i
      · subst h₁; simp [hij]
      · by_cases h₂ : l = j
        · subst h₂; simp [h₁]
        · simp [h₁,h₂]
    simp_rw [h₁]
    rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_ite_eq' Finset.univ i,Finset.prod_ite_eq' Finset.univ j]
    simp [tensor]
  have hF (l : Fin N) : Integrable (F l) := by
    simp only [F]
    split_ifs
    · exact hφ
    · exact hψ
    · exact h0.1.2.2.1
  refine ⟨(Integrable.fintype_prod (f := F) hF).congr (ae_of_all _ fun V => (e V).symm),?_⟩
  simp_rw [e]
  rw [integral_fintype_prod_volume_eq_prod (𝕜 := ℝ) F]
  have h₁ : ∀ l, (∫ v, F l v) = (if l = i then ∫ v, φ v * f₀ v else 1) * (if l = j then ∫ v, ψ v * f₀ v else 1) := by
    intro l
    simp only [F]
    by_cases h₁ : l = i
    · subst h₁; simp [hij]
    · by_cases h₂ : l = j
      · subst h₂; simp [h₁]
      · simp only [h₁,h₂,if_false,mul_one]; exact h0.2.1
  simp_rw [h₁]
  rw [Finset.prod_mul_distrib,Finset.prod_ite_eq' Finset.univ i,Finset.prod_ite_eq' Finset.univ j]
  simp

/-- A function of one particle, for independent velocities. -/
theorem tensor_single (h0 : ProbState f₀) {N : ℕ} {φ : Density} (hφ : Integrable fun v => φ v * f₀ v) (i : Fin N) :
    Integrable (fun V => φ (V i) * tensor f₀ N V) ∧ (∫ V : State N, φ (V i) * tensor f₀ N V) = ∫ v, φ v * f₀ v := by
  let F (l : Fin N) : Density := if l = i then (fun v => φ v * f₀ v) else f₀
  have e (V : State N) : φ (V i) * tensor f₀ N V = ∏ l, F l (V l) := by
    have h₁ : ∀ l, F l (V l) = (if l = i then φ (V i) else 1) * f₀ (V l) := by
      intro l
      simp only [F]
      by_cases h₁ : l = i
      · subst h₁; simp
      · simp [h₁]
    simp_rw [h₁]
    rw [Finset.prod_mul_distrib,Finset.prod_ite_eq' Finset.univ i]
    simp [tensor]
  have hF (l : Fin N) : Integrable (F l) := by
    simp only [F]
    split_ifs
    · exact hφ
    · exact h0.1.2.2.1
  refine ⟨(Integrable.fintype_prod (f := F) hF).congr (ae_of_all _ fun V => (e V).symm),?_⟩
  simp_rw [e]
  rw [integral_fintype_prod_volume_eq_prod (𝕜 := ℝ) F]
  have h₁ : ∀ l, (∫ v, F l v) = if l = i then ∫ v, φ v * f₀ v else 1 := by
    intro l
    simp only [F]
    by_cases h₁ : l = i
    · subst h₁; simp
    · simp only [h₁,if_false]; exact h0.2.1
  simp_rw [h₁]
  rw [Finset.prod_ite_eq' Finset.univ i]
  simp

theorem tensor_sum (h0 : ProbState f₀) {N : ℕ} {φ : Density} (hφ : Integrable fun v => φ v * f₀ v) :
    Integrable (fun V => (∑ i, φ (V i)) * tensor f₀ N V) ∧ (∫ V : State N, (∑ i, φ (V i)) * tensor f₀ N V) = N * ∫ v, φ v * f₀ v := by
  have e (V : State N) : (∑ i, φ (V i)) * tensor f₀ N V = ∑ i, φ (V i) * tensor f₀ N V := Finset.sum_mul _ _ _
  simp_rw [e]
  refine ⟨integrable_finsetSum _ fun i _ => (tensor_single h0 hφ i).1,?_⟩
  rw [integral_finsetSum _ fun i _ => (tensor_single h0 hφ i).1]
  simp_rw [(tensor_single h0 hφ _).2]
  simp

theorem tensor_log (h0 : ProbState f₀) {N : ℕ} (V : State N) :
    tensor f₀ N V * Real.log (tensor f₀ N V) = (∑ i, Real.log (f₀ (V i))) * tensor f₀ N V := by
  by_cases h : tensor f₀ N V = 0
  · simp [h]
  · have h₁ : ∀ i ∈ Finset.univ, f₀ (V i) ≠ 0 := Finset.prod_ne_zero_iff.mp h
    rw [mul_comm]
    congr 1
    exact Real.log_prod h₁

theorem tensor_sym (h0 : ProbState f₀) (N : ℕ) : SymmetricProb (tensor f₀ N) ∧ ∀ (π : Equiv.Perm (Fin N)) V, tensor f₀ N (V ∘ π) = tensor f₀ N V := by
  obtain ⟨h₁,h₂⟩ := tensor_law (N := N) h0.1 h0.2.1
  have hs (π : Equiv.Perm (Fin N)) (V : State N) : tensor f₀ N (V ∘ π) = tensor f₀ N V := Equiv.prod_comp π fun i => f₀ (V i)
  exact ⟨⟨Flow.tensor_meas h0.1.1 N,fun V => Finset.prod_nonneg fun i _ => h0.1.2.1 _,h₁,h₂,fun π => ae_of_all _ (hs π)⟩,hs⟩

theorem avg_cloud (φ : Density) (V : State (n+2)) : Kac.avg φ (cloud V) = (∑ i, φ (V i)) / ((n+2 : ℕ) : ℝ) := by
  change (∫ v, φ v ∂empirical V) = _
  unfold empirical
  rw [integral_smul_measure,integral_finsetSum_measure fun i _ => integrable_dirac (by simp)]
  simp only [integral_dirac]
  rw [ENNReal.toReal_inv,ENNReal.toReal_natCast,smul_eq_mul,div_eq_inv_mul]

/-- The law of large numbers in the mean square. -/
theorem mean_square (h0 : ProbState f₀) {φ : Density} (hφm : Measurable φ) {M : ℝ} (hM : ∀ v, |φ v| ≤ M) :
    Integrable (fun V : State (n+2) => (Kac.avg φ (cloud V) - ∫ v, φ v * f₀ v)^2 * tensor f₀ (n+2) V) ∧
    (∫ V : State (n+2), (Kac.avg φ (cloud V) - ∫ v, φ v * f₀ v)^2 * tensor f₀ (n+2) V) ≤ (2*M)^2 / ((n+2 : ℕ) : ℝ) := by
  have hf := h0.1.2.2.1
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hN : (0:ℝ) < ((n+2 : ℕ) : ℝ) := by positivity
  let N : ℝ := ((n+2 : ℕ) : ℝ)
  have hφ : Integrable fun v => φ v * f₀ v := hf.bdd_mul (c := M) hφm.aestronglyMeasurable (ae_of_all _ hM)
  let m := ∫ v, φ v * f₀ v
  have hm : |m| ≤ M := by
    have h₁ : |m| ≤ ∫ v, M * f₀ v := by
      refine abs_integral_le_integral_abs.trans (integral_mono hφ.abs (hf.const_mul M) fun v => ?_)
      simp only
      rw [abs_mul,abs_of_nonneg (h0.1.2.1 v)]
      exact mul_le_mul_of_nonneg_right (hM v) (h0.1.2.1 v)
    rw [integral_const_mul,show (∫ v, f₀ v) = 1 from h0.2.1,mul_one] at h₁
    exact h₁
  let g (v : Vel) := φ v - m
  have hgm : Measurable g := hφm.sub_const m
  have hgb (v) : |g v| ≤ 2*M := (abs_sub _ _).trans (by linarith [hM v])
  have hg : Integrable fun v => g v * f₀ v := hf.bdd_mul (c := 2*M) hgm.aestronglyMeasurable (ae_of_all _ hgb)
  have hg0 : (∫ v, g v * f₀ v) = 0 := by
    have e (v) : g v * f₀ v = φ v * f₀ v - m * f₀ v := by simp only [g]; ring
    simp_rw [e]
    rw [integral_sub hφ (hf.const_mul m),integral_const_mul,show (∫ v, f₀ v) = 1 from h0.2.1,mul_one]
    exact sub_self m
  have hg2 : Integrable fun v => g v^2 * f₀ v := by
    refine hf.bdd_mul (c := (2*M)^2) (hgm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun v => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hgb v) 2
  have hg2b : (∫ v, g v^2 * f₀ v) ≤ (2*M)^2 := by
    have := integral_mono hg2 (hf.const_mul ((2*M)^2)) fun v => by
      have h₁ : g v^2 ≤ (2*M)^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hgb v) 2
      exact mul_le_mul_of_nonneg_right h₁ (h0.1.2.1 v)
    rwa [integral_const_mul,show (∫ v, f₀ v) = 1 from h0.2.1,mul_one] at this
  have e (V : State (n+2)) : (Kac.avg φ (cloud V) - m)^2 * tensor f₀ (n+2) V =
      ∑ i, ∑ j, N⁻¹^2 * (g (V i) * g (V j) * tensor f₀ (n+2) V) := by
    have h₁ : Kac.avg φ (cloud V) - m = N⁻¹ * ∑ i, g (V i) := by
      simp only [g]
      rw [avg_cloud,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      change _ / N - m = N⁻¹ * (_ - N * m)
      have : N ≠ 0 := hN.ne'
      field_simp
    rw [h₁,mul_pow,sq (∑ i, g (V i)),Finset.sum_mul_sum,mul_assoc,Finset.sum_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul,Finset.mul_sum]
  have two (i j : Fin (n+2)) : Integrable (fun V : State (n+2) => N⁻¹^2 * (g (V i) * g (V j) * tensor f₀ (n+2) V)) ∧
      (∫ V : State (n+2), N⁻¹^2 * (g (V i) * g (V j) * tensor f₀ (n+2) V)) = if i = j then N⁻¹^2 * ∫ v, g v^2 * f₀ v else 0 := by
    by_cases hij : i = j
    · subst hij
      obtain ⟨a₁,a₂⟩ := tensor_single h0 (N := n+2) (φ := fun v => g v^2) hg2 i
      have e' (V : State (n+2)) : g (V i) * g (V i) * tensor f₀ (n+2) V = g (V i)^2 * tensor f₀ (n+2) V := by ring
      simp_rw [e']
      refine ⟨a₁.const_mul _,?_⟩
      rw [integral_const_mul,a₂]
      simp
    · obtain ⟨a₁,a₂⟩ := tensor_two h0 (N := n+2) hg hg hij
      refine ⟨a₁.const_mul _,?_⟩
      rw [integral_const_mul,a₂,hg0,if_neg hij]
      ring
  simp_rw [show (∫ v, φ v * f₀ v) = m from rfl,e]
  refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (two i j).1,?_⟩
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (two i j).1]
  have h₂ (i : Fin (n+2)) : (∫ V : State (n+2), ∑ j, N⁻¹^2 * (g (V i) * g (V j) * tensor f₀ (n+2) V)) = N⁻¹^2 * ∫ v, g v^2 * f₀ v := by
    rw [integral_finsetSum _ fun j _ => (two i j).1]
    simp_rw [(two i _).2]
    simp
  simp_rw [h₂]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  change N * (N⁻¹^2 * _) ≤ (2*M)^2 / N
  have hN' : N ≠ 0 := hN.ne'
  rw [show N * (N⁻¹^2 * ∫ v, g v^2 * f₀ v) = (∫ v, g v^2 * f₀ v) / N by field_simp]
  exact div_le_div_of_nonneg_right hg2b hN.le

/-- The empirical measures of independent velocities converge in law. -/
theorem independent_point (h0 : ProbState f₀) :
    Tendsto (fun n : ℕ => cloudLaw (tensor f₀ (n+2))) atTop (𝓝 (pointLaw (seed f₀ h0))) := by
  have hf := h0.1.2.2.1
  have hE : 0 ≤ energy f₀ := Weak.energy_nn h0.1
  refine law_tendsto hE (fun n => ?_) ?_ fun m ψ hψ => ?_
  · have hN := number_pos n
    rw [cloudLaw_lintegral (tensor_sym h0 _).1 warmth_meas]
    have e (V : State (n+2)) : warmth (cloud V) = ENNReal.ofReal (∑ i, ‖V i‖^2) * ((n+2 : ℕ) : ℝ≥0∞)⁻¹ := by
      rw [warmth_cloud,ENNReal.ofReal_div_of_pos hN,ENNReal.ofReal_natCast,div_eq_mul_inv]
    simp_rw [e]
    rw [lintegral_mul_const _ energy_meas.ennreal_ofReal]
    obtain ⟨a₁,a₂⟩ := tensor_sum h0 (N := n+2) (φ := fun v => ‖v‖^2) h0.1.2.2.2
    have hnn (V : State (n+2)) : 0 ≤ tensor f₀ (n+2) V := (tensor_sym h0 _).1.2.1 V
    have h₁ : (∫⁻ V, ENNReal.ofReal (∑ i, ‖V i‖^2) ∂lawOf (tensor f₀ (n+2))) = ENNReal.ofReal (((n+2 : ℕ) : ℝ) * ∫ v, ‖v‖^2 * f₀ v) := by
      have hm : Measurable fun V : State (n+2) => ENNReal.ofReal (∑ i, ‖V i‖^2) := energy_meas.ennreal_ofReal
      unfold lawOf
      rw [lintegral_withDensity_eq_lintegral_mul _ (tensor_sym h0 _).1.1.ennreal_ofReal hm,← a₂,
        ofReal_integral_eq_lintegral_ofReal a₁ (ae_of_all _ fun V => mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (hnn V))]
      refine lintegral_congr fun V => ?_
      simp only [Pi.mul_apply]
      rw [mul_comm,← ENNReal.ofReal_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    rw [h₁,ENNReal.ofReal_mul hN.le,ENNReal.ofReal_natCast,mul_comm (((n+2 : ℕ) : ℝ≥0∞)),mul_assoc,
      ENNReal.mul_inv_cancel (by simp) (ENNReal.natCast_ne_top _),mul_one]
    exact le_rfl
  · change (∫⁻ μ, warmth μ ∂Measure.dirac (seed f₀ h0)) ≤ _
    rw [lintegral_dirac' _ warmth_meas]
    exact (warmth_density h0.1 _).le
  · obtain ⟨M,hM0,hM⟩ := tests_bound (firsts_test m)
    obtain ⟨c,hc⟩ := cyl_bdd hψ (firsts_test m)
    have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc (seed f₀ h0))
    let x₀ (i : Fin m) : ℝ := ∫ v, firsts m i v * f₀ v
    have hx₀ (i : Fin m) : Kac.avg (firsts m i) (seed f₀ h0) = x₀ i := by
      change (∫ v, firsts m i v ∂densityLaw f₀) = _
      unfold densityLaw
      rw [integral_withDensity_eq_integral_toReal_smul h0.1.1.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun v => ?_)
      simp only [ENNReal.toReal_ofReal (h0.1.2.1 v),smul_eq_mul]
      ring
    have hlast : (∫ μ, cyl ψ (firsts m) μ ∂(pointLaw (seed f₀ h0) : Measure Cloud)) = ψ x₀ := by
      refine (integral_dirac' _ _ (cyl_cont hψ (firsts_test m)).measurable.stronglyMeasurable).trans ?_
      change ψ (fun i => Kac.avg (firsts m i) (seed f₀ h0)) = _
      simp_rw [hx₀]
    rw [hlast,Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ,hδ,hδψ⟩ := Metric.continuousAt_iff.mp (hψ.continuous.continuousAt (x := x₀)) (ε/2) (half_pos hε)
    have hψ0 : |ψ x₀| ≤ c := by
      have := hc (seed f₀ h0)
      change |ψ (fun i => Kac.avg (firsts m i) (seed f₀ h0))| ≤ c at this
      simp_rw [hx₀] at this
      exact this
    have key (n : ℕ) : |(∫ μ, cyl ψ (firsts m) μ ∂(cloudLaw (tensor f₀ (n+2)) : Measure Cloud)) - ψ x₀| ≤
        ε/2 + 2*c/δ^2 * (m * ((2*M)^2 / ((n+2 : ℕ) : ℝ))) := by
      obtain ⟨s₁,s₂,s₃,s₄,_⟩ := (tensor_sym h0 (n+2)).1
      have hcm : Measurable (cyl ψ (firsts m)) := (cyl_cont hψ (firsts_test m)).measurable
      rw [cloudLaw_integral (tensor_sym h0 _).1 hcm]
      have i₁ : Integrable fun V => tensor f₀ (n+2) V * cyl ψ (firsts m) (cloud V) :=
        (s₃.bdd_mul (c := c) (hcm.comp cloud_meas).aestronglyMeasurable (ae_of_all _ fun V => hc _)).congr (ae_of_all _ fun V => mul_comm _ _)
      have i₂ : Integrable fun V => tensor f₀ (n+2) V * ψ x₀ := s₃.mul_const _
      have e : ψ x₀ = ∫ V, tensor f₀ (n+2) V * ψ x₀ := by rw [integral_mul_const,s₄,one_mul]
      have ms (i : Fin m) := mean_square (n := n) h0 (firsts_test m i).1.continuous.measurable (hM i)
      let S (V : State (n+2)) : ℝ := ∑ i, (Kac.avg (firsts m i) (cloud V) - x₀ i)^2 * tensor f₀ (n+2) V
      have iS : Integrable S := integrable_finsetSum _ fun i _ => (ms i).1
      have hS : (∫ V, S V) ≤ m * ((2*M)^2 / ((n+2 : ℕ) : ℝ)) := by
        simp only [S]
        rw [integral_finsetSum _ fun i _ => (ms i).1]
        refine (Finset.sum_le_sum fun i _ => (ms i).2).trans (le_of_eq ?_)
        simp
      have hbound (V : State (n+2)) : |tensor f₀ (n+2) V * cyl ψ (firsts m) (cloud V) - tensor f₀ (n+2) V * ψ x₀| ≤
          ε/2 * tensor f₀ (n+2) V + 2*c/δ^2 * S V := by
        have hS0 : 0 ≤ S V := Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (s₂ V)
        rw [← mul_sub,abs_mul,abs_of_nonneg (s₂ V)]
        let x (i : Fin m) := Kac.avg (firsts m i) (cloud V)
        change tensor f₀ (n+2) V * |ψ x - ψ x₀| ≤ _
        by_cases hd : dist x x₀ < δ
        · have h₁ := hδψ hd
          rw [Real.dist_eq] at h₁
          have h₂ := mul_le_mul_of_nonneg_left h₁.le (s₂ V)
          have : 0 ≤ 2*c/δ^2 * S V := by positivity
          linarith
        · have h₁ : |ψ x - ψ x₀| ≤ 2*c := (abs_sub _ _).trans (by linarith [show |ψ x| ≤ c from hc (cloud V)])
          have h₂ : ∃ i, δ ≤ |x i - x₀ i| := by
            by_contra! hh
            exact hd ((dist_pi_lt_iff hδ).mpr fun i => by rw [Real.dist_eq]; exact hh i)
          obtain ⟨i,hi⟩ := h₂
          have h₃ : δ^2 * tensor f₀ (n+2) V ≤ S V := by
            refine le_trans ?_ (Finset.single_le_sum (f := fun i => (Kac.avg (firsts m i) (cloud V) - x₀ i)^2 * tensor f₀ (n+2) V)
              (fun i _ => mul_nonneg (sq_nonneg _) (s₂ V)) (Finset.mem_univ i))
            refine mul_le_mul_of_nonneg_right ?_ (s₂ V)
            rw [← sq_abs (Kac.avg (firsts m i) (cloud V) - x₀ i)]
            exact pow_le_pow_left₀ hδ.le hi 2
          have h₄ : 0 ≤ ε/2 * tensor f₀ (n+2) V := mul_nonneg (by positivity) (s₂ V)
          have h₅ : tensor f₀ (n+2) V * (2*c) ≤ 2*c/δ^2 * S V := by
            rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
            calc tensor f₀ (n+2) V * (2*c) * δ^2 = 2*c * (δ^2 * tensor f₀ (n+2) V) := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_left h₃ (by positivity)
          linarith [mul_le_mul_of_nonneg_left h₁ (s₂ V)]
      nth_rw 1 [e]
      rw [← integral_sub i₁ i₂]
      refine abs_integral_le_integral_abs.trans ((integral_mono (i₁.sub i₂).abs ((s₃.const_mul (ε/2)).add (iS.const_mul (2*c/δ^2))) hbound).trans ?_)
      change (∫ V, (ε/2 * tensor f₀ (n+2) V + 2*c/δ^2 * S V)) ≤ _
      rw [integral_add (s₃.const_mul _) (iS.const_mul _),integral_const_mul,integral_const_mul,s₄,mul_one]
      have := mul_le_mul_of_nonneg_left hS (by positivity : 0 ≤ 2*c/δ^2)
      linarith
    have hlim : Tendsto (fun n : ℕ => ε/2 + 2*c/δ^2 * (m * ((2*M)^2 / ((n+2 : ℕ) : ℝ)))) atTop (𝓝 (ε/2 + 2*c/δ^2 * (m * 0))) := by
      have h₁ : Tendsto (fun n : ℕ => (2*M)^2 / ((n+2 : ℕ) : ℝ)) atTop (𝓝 0) :=
        (tendsto_const_div_atTop_nhds_zero_nat ((2*M)^2)).comp (tendsto_add_atTop_nat 2)
      exact ((h₁.const_mul (m:ℝ)).const_mul _).const_add _
    rw [mul_zero,mul_zero,add_zero] at hlim
    filter_upwards [hlim.eventually (gt_mem_nhds (show ε/2 < ε by linarith))] with n hn
    rw [Real.dist_eq]
    exact (key n).trans_lt hn

/-- The rates of hard potentials and Maxwell molecules with a finite angular integral. -/
theorem rate_power (h : Hard γ b) : ∃ A, Rate (power γ b) A := by
  obtain ⟨h0,h1,hb,_,hfin⟩ := h
  obtain ⟨C,hC0,hC⟩ := Free.angle_total hb.1 hfin
  have hz : 0 ≤ max 0 (b (Real.pi/2)) := le_max_left _ _
  refine ⟨C + max 0 (b (Real.pi/2)),?_,fun k σ => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (le_max_left _ _),fun z => ?_,fun k σ => ?_,
    by positivity,fun k => ?_⟩
  · have hi : Measurable (fun p : Vel × Direction => impact (((0:Vel),p.1),p.2)) := impact_meas.comp (by fun_prop)
    have hn : Measurable (fun p : Vel × Direction => ‖p.1‖^γ) := by fun_prop
    exact hn.mul (measurable_const.max (hb.1.comp hi))
  · have hn : ‖(reverseCollision z).1.2‖ = ‖z.1.2‖ := norm_direction_scaled _ _
    change ‖(reverseCollision z).1.2‖^γ * max 0 (b (impact (reverseCollision z))) = _
    rw [hn,reverse_angle]
    rfl
  · have ha : angle (-k) σ = angle k (dirMap (LinearIsometryEquiv.neg ℝ) σ) := by
      unfold angle
      change Real.arccos (inner ℝ (-k) σ.val / ‖-k‖) = Real.arccos (inner ℝ k (-σ.val) / ‖k‖)
      rw [inner_neg_left,inner_neg_right,norm_neg]
    unfold power
    rw [ha,norm_neg]
  · have h₁ : (∫⁻ σ, ENNReal.ofReal (power γ b k σ) ∂sphereLaw) =
        ENNReal.ofReal (‖k‖ ^ γ) * ∫⁻ σ, ENNReal.ofReal (max 0 (b (angle k σ))) ∂sphereLaw := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_congr fun σ => ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _)
    have h₂ : (∫⁻ σ, ENNReal.ofReal (max 0 (b (angle k σ))) ∂sphereLaw) ≤ ENNReal.ofReal (C + max 0 (b (Real.pi/2))) := by
      by_cases h0 : k = 0
      · have : IsProbabilityMeasure sphereLaw := ⟨sphere_univ⟩
        have ha (σ : Direction) : angle k σ = Real.pi/2 := by simp [angle,h0]
        simp only [ha,lintegral_const,measure_univ,mul_one]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      · exact (hC k h0).trans (ENNReal.ofReal_le_ofReal (by linarith))
    have h₃ : ‖k‖ ^ γ ≤ 1 + ‖k‖^2 := by
      rcases le_total ‖k‖ 1 with hk|hk
      · linarith [Real.rpow_le_one (norm_nonneg _) hk h0,sq_nonneg ‖k‖]
      · have := Real.rpow_le_rpow_of_exponent_le hk (by linarith : γ ≤ 2)
        rw [Real.rpow_two] at this
        linarith
    rw [h₁,mul_comm,ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul h₂ (ENNReal.ofReal_le_ofReal h₃) bot_le bot_le

/-- Systems whose velocities are independent at the time zero satisfy the conditions on the initial states. -/
theorem independent_initial (h0 : ProbState f₀) {P : Ensemble} (hP0 : ∀ N, P N 0 = tensor f₀ N) : Initial f₀ P := by
  refine ⟨h0,fun N _ => ?_,fun Φ hΦ => ?_,?_,?_⟩
  · rw [hP0]
    refine ⟨(tensor_sym h0 N).1,(tensor_sum h0 (φ := fun v => ‖v‖^2) h0.1.2.2.2).1,?_⟩
    have hl : Integrable fun v => Real.log (f₀ v) * f₀ v := h0.2.2.congr (ae_of_all _ fun v => mul_comm _ _)
    exact (tensor_sum h0 (N := N) hl).1.congr (ae_of_all _ fun V => (tensor_log h0 V).symm)
  · rw [← tendsto_add_atTop_iff_nat 2]
    have hc := lawTest_cont hΦ
    obtain ⟨c,hcb⟩ := hΦ.1
    have h₁ := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (independent_point h0)
      (BoundedContinuousFunction.ofNormedAddCommGroup (fun μ : Cloud => Φ (μ : Measure Vel)) hc c fun μ => hcb _)
    have e₂ : (∫ μ : Cloud, Φ (μ : Measure Vel) ∂(pointLaw (seed f₀ h0) : Measure Cloud)) = Φ (densityLaw f₀) :=
      integral_dirac' (fun μ : Cloud => Φ (μ : Measure Vel)) _ hc.measurable.stronglyMeasurable
    have h₂ : Tendsto (fun n : ℕ => ∫ μ : Cloud, Φ (μ : Measure Vel) ∂(cloudLaw (tensor f₀ (n+2)) : Measure Cloud)) atTop (𝓝 (Φ (densityLaw f₀))) := by
      rw [← e₂]; exact h₁
    refine h₂.congr fun n => ?_
    rw [cloudLaw_integral (tensor_sym h0 _).1 hc.measurable]
    change _ = ∫ V : State (n+2), P (n+2) 0 V * Φ (empirical V)
    have e := hP0 (n+2)
    refine integral_congr_ae (ae_of_all _ fun V => ?_)
    change tensor f₀ (n+2) V * Φ (empirical V) = P (n+2) 0 V * Φ (empirical V)
    rw [e]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hN' : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    rw [hP0,energyN,(tensor_sum h0 (N := N) (φ := fun v => ‖v‖^2) h0.1.2.2.2).2]
    rw [mul_div_cancel_left₀ _ hN']
    rfl
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hN' : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    have hl : Integrable fun v => Real.log (f₀ v) * f₀ v := h0.2.2.congr (ae_of_all _ fun v => mul_comm _ _)
    rw [hP0,entropyN,integral_congr_ae (ae_of_all _ (tensor_log h0)),(tensor_sum h0 (N := N) hl).2,mul_div_cancel_left₀ _ hN']
    exact integral_congr_ae (ae_of_all _ fun v => mul_comm _ _)

/-- For each initial density there is a family of particle systems that starts with independent velocities. -/
theorem particles_exist (h : Hard γ b) (h0 : ProbState f₀) : ∃ P : Ensemble, Initial f₀ P ∧ Master (fun _ => power γ b) P ∧
    ∀ N, P N 0 = tensor f₀ N := by
  obtain ⟨A,hA⟩ := rate_power h
  have hex (n : ℕ) : ∃ P : ℝ → Law (n+2), MasterAt (power γ b) P ∧ P 0 = tensor f₀ (n+2) := by
    obtain ⟨⟨s₁,s₂,s₃,s₄,_⟩,hs⟩ := tensor_sym h0 (n+2)
    exact system_exists hA s₁ s₂ s₃ s₄ hs
  choose R hR hR0 using hex
  let P : Ensemble := fun N => match N with
    | 0 => fun _ => tensor f₀ 0
    | 1 => fun _ => tensor f₀ 1
    | n+2 => R n
  have hP0 (N : ℕ) : P N 0 = tensor f₀ N := by
    match N with
    | 0 => rfl
    | 1 => rfl
    | n+2 => exact hR0 n
  refine ⟨P,independent_initial h0 hP0,fun N hN => ?_,hP0⟩
  obtain ⟨n,rfl⟩ : ∃ n, N = n+2 := ⟨N-2,by omega⟩
  exact hR n

end Kinetic.Printed.Build
end
