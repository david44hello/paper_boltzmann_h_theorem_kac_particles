module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacMean

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac
variable {n m : ℕ}

/-! ### Continuous weights near the largest coordinate -/

def peak (y : Fin (m+1) → ℝ) : ℝ := Finset.univ.sup' ⟨0,Finset.mem_univ _⟩ y
theorem le_peak (y : Fin (m+1) → ℝ) (i) : y i ≤ peak y := Finset.le_sup' y (Finset.mem_univ i)
theorem peak_mem (y : Fin (m+1) → ℝ) : ∃ i, peak y = y i := by
  obtain ⟨i,_,h⟩ := Finset.exists_mem_eq_sup' (⟨0,Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin (m+1))).Nonempty) y
  exact ⟨i,h⟩
theorem peak_cont : Continuous (peak (m := m)) := Continuous.finset_sup'_apply _ fun i _ => continuous_apply i

theorem peak_near (y z : Fin (m+1) → ℝ) : peak y ≤ peak z + ∑ i, |y i - z i| := by
  obtain ⟨i,hi⟩ := peak_mem y
  have h₁ := Finset.single_le_sum (f := fun i => |y i - z i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
  have h₂ := le_abs_self (y i - z i)
  have h₃ := le_peak z i
  rw [hi]
  change |y i - z i| ≤ _ at h₁
  linarith

def bulk (δ : ℝ) (y : Fin (m+1) → ℝ) : ℝ := ∑ j, max 0 (y j - peak y + δ)
def part (δ : ℝ) (i : Fin (m+1)) (y : Fin (m+1) → ℝ) : ℝ := max 0 (y i - peak y + δ) / bulk δ y

theorem bulk_ge {δ : ℝ} (y : Fin (m+1) → ℝ) : δ ≤ bulk δ y := by
  obtain ⟨i,hi⟩ := peak_mem y
  refine le_trans ?_ (Finset.single_le_sum (f := fun j => max 0 (y j - peak y + δ)) (fun j _ => le_max_left _ _) (Finset.mem_univ i))
  simp only [hi,sub_self,zero_add]
  exact le_max_right _ _

theorem part_facts {δ : ℝ} (hδ : 0 < δ) (y : Fin (m+1) → ℝ) : (∀ i, 0 ≤ part δ i y) ∧ (∑ i, part δ i y) = 1 ∧
    peak y - δ ≤ ∑ i, part δ i y * y i := by
  have hb : 0 < bulk δ y := hδ.trans_le (bulk_ge y)
  have h0 (i) : 0 ≤ part δ i y := div_nonneg (le_max_left _ _) hb.le
  have h1 : (∑ i, part δ i y) = 1 := by
    unfold part
    rw [← Finset.sum_div]
    exact div_self hb.ne'
  refine ⟨h0,h1,?_⟩
  have h (i) : part δ i y * (peak y - δ) ≤ part δ i y * y i := by
    by_cases hi : 0 ≤ y i - peak y + δ
    · exact mul_le_mul_of_nonneg_left (by linarith) (h0 i)
    · have : part δ i y = 0 := by unfold part; rw [max_eq_left (not_le.mp hi).le,zero_div]
      rw [this]; simp
  calc peak y - δ = ∑ i, part δ i y * (peak y - δ) := by rw [← Finset.sum_mul,h1,one_mul]
    _ ≤ _ := Finset.sum_le_sum fun i _ => h i

theorem part_cont {δ : ℝ} (hδ : 0 < δ) (i : Fin (m+1)) : Continuous (part δ i) := by
  have h (j : Fin (m+1)) : Continuous (fun y : Fin (m+1) → ℝ => max 0 (y j - peak y + δ)) :=
    continuous_const.max (((continuous_apply j).sub peak_cont).add continuous_const)
  exact (h i).div (continuous_finsetSum _ fun j _ => h j) fun y => (hδ.trans_le (bulk_ge y)).ne'

theorem part_one {δ : ℝ} (hδ : 0 < δ) (i : Fin (m+1)) (y) : part δ i y ≤ 1 := by
  obtain ⟨h0,h1,_⟩ := part_facts hδ y
  rw [← h1]
  exact Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i)

/-! ### Two particles change the pair means by little -/

theorem pair_change {G : Pair → ℝ} (hG : Measurable G) {c : ℝ} (hc : ∀ p, |G p| ≤ c) (p p' : Pair) (W : State n) :
    |pairMean G (cloud (join p W)) - pairMean G (cloud (join p' W))| ≤ 8*c/((n+2 : ℕ) : ℝ) := by
  let N : ℝ := ((n+2 : ℕ) : ℝ)
  have hN : 0 < N := by simp only [N]; positivity
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc 0)
  let a (i : Fin (n+2)) : ℝ := if i = 0 ∨ i = 1 then 1 else 0
  have ha0 (i) : 0 ≤ a i := by simp only [a]; split_ifs <;> norm_num
  have ha : (∑ i, a i) = 2 := by
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
    have h (i : Fin n) : a i.succ.succ = 0 := by
      simp only [a]
      rw [if_neg]
      simp [Fin.ext_iff]
    simp only [h,Finset.sum_const_zero,add_zero]
    have h0 : a 0 = 1 := if_pos (Or.inl rfl)
    have h1 : a (Fin.succ 0) = 1 := if_pos (Or.inr rfl)
    rw [h0,h1]; norm_num
  have hsame (i : Fin (n+2)) (hi : ¬ (i = 0 ∨ i = 1)) : join p W i = join p' W i := by
    push Not at hi
    refine Fin.cases (fun h => absurd rfl h.1) (fun i h => ?_) i hi
    refine Fin.cases (fun h => absurd rfl h.2) (fun i _ => rfl) i h
  rw [pairMean_cloud hG hc,pairMean_cloud hG hc,← sub_div,← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  have ht (i j : Fin (n+2)) : |G (duo (join p W i) (join p W j)) - G (duo (join p' W i) (join p' W j))| ≤ 2*c*(a i + a j) := by
    by_cases hi : i = 0 ∨ i = 1
    · have h₁ : a i = 1 := if_pos hi
      have h₂ := abs_le.mp (hc (duo (join p W i) (join p W j)))
      have h₃ := abs_le.mp (hc (duo (join p' W i) (join p' W j)))
      have h₄ := mul_nonneg hc0 (ha0 j)
      rw [h₁]
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    · by_cases hj : j = 0 ∨ j = 1
      · have h₁ : a j = 1 := if_pos hj
        have h₂ := abs_le.mp (hc (duo (join p W i) (join p W j)))
        have h₃ := abs_le.mp (hc (duo (join p' W i) (join p' W j)))
        have h₄ := mul_nonneg hc0 (ha0 i)
        rw [h₁]
        exact abs_le.mpr ⟨by linarith,by linarith⟩
      · rw [hsame i hi,hsame j hj,sub_self,abs_zero]
        have := ha0 i
        have := ha0 j
        positivity
  have hs : |∑ i, ∑ j, (G (duo (join p W i) (join p W j)) - G (duo (join p' W i) (join p' W j)))| ≤ 8*c*N := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ => ht i j)).trans (le_of_eq ?_))
    simp only [mul_add,Finset.sum_add_distrib,← Finset.mul_sum,ha,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    change 2*c*(N*2) + 2*c*(N*2) = 8*c*N
    ring
  rw [abs_div,abs_of_pos (by positivity : 0 < N^2),div_le_div_iff₀ (by positivity) hN]
  calc _ ≤ 8*c*N*N := mul_le_mul_of_nonneg_right hs hN.le
    _ = _ := by ring

def spread (H : Fin (m+1) → Pair → ℝ) (μ : Cloud) : Fin (m+1) → ℝ := fun i => pairMean (H i) μ

theorem weight_change {H : Fin (m+1) → Pair → ℝ} (hH : ∀ i, Measurable (H i)) {c : ℝ} (hc : ∀ i p, |H i p| ≤ c)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) : ∃ K, ∀ n ≥ K, ∀ (p p' : Pair) (W : State n) (i : Fin (m+1)),
      |part δ i (spread H (cloud (join p W))) - part δ i (spread H (cloud (join p' W)))| ≤ ε := by
  have hK : IsCompact (Metric.closedBall (0 : Fin (m+1) → ℝ) c) := isCompact_closedBall _ _
  have hu (i) := Metric.uniformContinuousOn_iff.mp (hK.uniformContinuousOn_of_continuous (part_cont hδ i).continuousOn) ε hε
  choose η hη hη' using hu
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc 0 0)
  let e := Finset.univ.inf' ⟨(0 : Fin (m+1)),Finset.mem_univ _⟩ η
  have he : 0 < e := (Finset.lt_inf'_iff _).mpr fun i _ => hη i
  obtain ⟨K,hK'⟩ := exists_nat_gt (8*c/e)
  refine ⟨K,fun n hn p p' W i => ?_⟩
  have hin (μ) : spread H μ ∈ Metric.closedBall (0 : Fin (m+1) → ℝ) c := by
    rw [mem_closedBall_zero_iff,pi_norm_le_iff_of_nonneg hc0]
    exact fun i => pairMean_bdd (hc i) μ
  have hd : dist (spread H (cloud (join p W))) (spread H (cloud (join p' W))) < η i := by
    rw [dist_pi_lt_iff (hη i)]
    intro j
    rw [Real.dist_eq]
    refine (pair_change (hH j) (hc j) p p' W).trans_lt (lt_of_lt_of_le ?_ (Finset.inf'_le η (Finset.mem_univ i)))
    have h₁ : (K:ℝ) ≤ ((n+2 : ℕ) : ℝ) := by exact_mod_cast (hn.le.trans (Nat.le_add_right _ _))
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ he] at hK'
    change 8*c < e * _
    nlinarith
  exact (hη' i _ (hin _) _ (hin _) hd).le

end Kinetic.Kac
end
