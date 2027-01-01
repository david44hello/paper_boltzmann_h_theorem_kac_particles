module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

private lemma one_angle_image {q : ℝ} (hq : 0 < q) :
    (fun u : ℝ => q*(1-u^2)) '' Ioo (0:ℝ) 1 = Ioo (0:ℝ) q := by
  ext p
  constructor
  · rintro ⟨u, ⟨h0, h1⟩, rfl⟩
    have h2 : 0 < 1 - u^2 := by
      nlinarith [mul_pos (sub_pos.2 h1) (by linarith : (0:ℝ) < 1 + u)]
    have h3 : 0 < u^2 := pow_pos h0 2
    have h4 : 0 < q * u^2 := mul_pos hq h3
    refine ⟨?_, ?_⟩
    · show 0 < q*(1-u^2)
      exact mul_pos hq h2
    · show q*(1-u^2) < q
      nlinarith
  · rintro ⟨h0, h1⟩
    have hq0 : q ≠ 0 := hq.ne'
    have hpq1 : p / q < 1 := (div_lt_one hq).2 h1
    have hpq0 : 0 < p / q := div_pos h0 hq
    have hnn : 0 ≤ 1 - p / q := by linarith
    refine ⟨Real.sqrt (1 - p / q), ⟨?_, ?_⟩, ?_⟩
    · exact Real.sqrt_pos.2 (by linarith)
    · have h := Real.sqrt_lt_sqrt hnn (by linarith : 1 - p / q < 1)
      rwa [Real.sqrt_one] at h
    · show q*(1 - (Real.sqrt (1 - p / q))^2) = p
      rw [Real.sq_sqrt hnn]
      have h5 : q * (1 - (1 - p / q)) = q * (p / q) := by ring
      have h6 : q * (p / q) = p := by field_simp
      rw [h5]
      exact h6

private lemma lintegral_neg_half (h : ℝ → ℝ≥0∞) (hh : ∀ u, h (-u) = h u) :
    ∫⁻ u in Ioo (-1:ℝ) 0, h u = ∫⁻ u in Ioo (0:ℝ) 1, h u := by
  have him : (fun u : ℝ => -u) '' Ioo (0:ℝ) 1 = Ioo (-1:ℝ) 0 := by
    ext p
    constructor
    · rintro ⟨u, ⟨h0, h1⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · show (-1:ℝ) < -u
        linarith
      · show -u < (0:ℝ)
        linarith
    · rintro ⟨h0, h1⟩
      exact ⟨-p, ⟨by linarith, by linarith⟩, neg_neg p⟩
  have hd : ∀ x ∈ Ioo (0:ℝ) 1,
      HasDerivWithinAt (fun u : ℝ => -u) (-1:ℝ) (Ioo (0:ℝ) 1) x :=
    fun x _ => (hasDerivAt_neg x).hasDerivWithinAt
  have hinj : InjOn (fun u : ℝ => -u) (Ioo (0:ℝ) 1) := by
    intro a _ b _ hab
    have hab' : -a = -b := hab
    linarith
  have key := lintegral_image_eq_lintegral_abs_deriv_mul (s := Ioo (0:ℝ) 1)
    (f := fun u : ℝ => -u) (f' := fun _ : ℝ => (-1:ℝ)) measurableSet_Ioo hd hinj h
  rw [him] at key
  refine key.trans ?_
  refine setLIntegral_congr_fun measurableSet_Ioo ?_
  intro u _
  show ENNReal.ofReal |(-1:ℝ)| * h (-u) = h u
  rw [hh, abs_neg, abs_one, ENNReal.ofReal_one, one_mul]

private lemma lintegral_split (h : ℝ → ℝ≥0∞) :
    ∫⁻ u in Ioo (-1:ℝ) 1, h u =
      (∫⁻ u in Ioo (-1:ℝ) 0, h u) + ∫⁻ u in Ioo (0:ℝ) 1, h u := by
  have hU : Ioo (-1:ℝ) 1 = Ioc (-1:ℝ) 0 ∪ Ioo (0:ℝ) 1 := by
    ext u
    simp only [mem_union, mem_Ioo, mem_Ioc]
    constructor
    · rintro ⟨a, b⟩
      by_cases hu : u ≤ 0
      · exact Or.inl ⟨a, hu⟩
      · exact Or.inr ⟨not_le.1 hu, b⟩
    · rintro (⟨a, b⟩ | ⟨a, b⟩)
      · exact ⟨a, by linarith⟩
      · exact ⟨by linarith, b⟩
  have hdis : Disjoint (Ioc (-1:ℝ) 0) (Ioo (0:ℝ) 1) :=
    Set.disjoint_left.2 (fun u h1 h2 => absurd h2.1 (not_lt.2 h1.2))
  have hae : ∫⁻ u in Ioo (-1:ℝ) 0, h u = ∫⁻ u in Ioc (-1:ℝ) 0, h u :=
    setLIntegral_congr Ioo_ae_eq_Ioc
  rw [hU, lintegral_union measurableSet_Ioo hdis, hae]

private lemma add_self_half (a : ℝ≥0∞) : (a + a) / 2 = a := by
  rw [div_eq_mul_inv, add_mul, ← div_eq_mul_inv]
  exact ENNReal.add_halves a

private lemma one_angle_change {q : ℝ} (hq : 0 < q) (g : ℝ → ℝ≥0∞) :
    ∫⁻ p in Ioo (0:ℝ) q, ENNReal.ofReal (1 / (2 * Real.sqrt (q*(q-p)))) * g p =
      ∫⁻ u in Ioo (0:ℝ) 1, g (q*(1-u^2)) := by
  have hd : ∀ x ∈ Ioo (0:ℝ) 1,
      HasDerivWithinAt (fun u : ℝ => q*(1-u^2)) (-2*q*x) (Ioo (0:ℝ) 1) x := by
    intro x _
    have h1 : HasDerivAt (fun u : ℝ => u^2) (2*x) x := by
      simpa using hasDerivAt_pow 2 x
    have h2 : HasDerivAt (fun u : ℝ => q*(1-u^2)) (q*(-(2*x))) x :=
      (h1.const_sub 1).const_mul q
    have h3 : q*(-(2*x)) = -2*q*x := by ring
    rw [h3] at h2
    exact h2.hasDerivWithinAt
  have hinj : InjOn (fun u : ℝ => q*(1-u^2)) (Ioo (0:ℝ) 1) := by
    intro a ha b hb hab
    have hab' : q*(1-a^2) = q*(1-b^2) := hab
    have h4 : 1-a^2 = 1-b^2 := mul_left_cancel₀ hq.ne' hab'
    have h5 : (a-b)*(a+b) = 0 := by linear_combination (-1)*h4
    have ha0 : 0 < a := ha.1
    have hb0 : 0 < b := hb.1
    rcases mul_eq_zero.1 h5 with h | h
    · linarith
    · linarith
  have key := lintegral_image_eq_lintegral_abs_deriv_mul (s := Ioo (0:ℝ) 1)
    (f := fun u : ℝ => q*(1-u^2)) (f' := fun u : ℝ => -2*q*u) measurableSet_Ioo hd hinj
    (fun p : ℝ => ENNReal.ofReal (1 / (2 * Real.sqrt (q*(q-p)))) * g p)
  rw [one_angle_image hq] at key
  refine key.trans ?_
  refine setLIntegral_congr_fun measurableSet_Ioo ?_
  intro u hu
  have hu0 : 0 < u := hu.1
  have hqu : 0 < q*u := mul_pos hq hu0
  have h2pos : 0 < 2*(q*u) := by linarith
  have hs : Real.sqrt (q*(q-q*(1-u^2))) = q*u := by
    have h7 : q*(q-q*(1-u^2)) = (q*u)^2 := by ring
    rw [h7, Real.sqrt_sq hqu.le]
  have ha : |(-2*q*u)| = 2*(q*u) := by
    have h8 : -2*q*u = -(2*(q*u)) := by ring
    rw [h8, abs_neg, abs_of_pos h2pos]
  have hone : 2*(q*u) * (1 / (2*(q*u))) = 1 := mul_one_div_cancel h2pos.ne'
  have hc : ENNReal.ofReal (2*(q*u)) * ENNReal.ofReal (1 / (2*(q*u))) = 1 := by
    rw [← ENNReal.ofReal_mul h2pos.le, hone, ENNReal.ofReal_one]
  show ENNReal.ofReal |(-2*q*u)| *
      (ENNReal.ofReal (1 / (2 * Real.sqrt (q*(q-q*(1-u^2))))) * g (q*(1-u^2))) =
    g (q*(1-u^2))
  rw [hs, ha, ← mul_assoc, hc, one_mul]

theorem one_angle_density {q : ℝ} (hq : 0 < q) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ((∫⁻ u in Ioo (-1:ℝ) 1, g (q*(1-u^2))) / 2) =
      ∫⁻ p in Ioo (0:ℝ) q, ENNReal.ofReal (1 / (2 * Real.sqrt (q*(q-p)))) * g p := by
  have hh : ∀ u : ℝ, (fun u : ℝ => g (q*(1-u^2))) (-u) = (fun u : ℝ => g (q*(1-u^2))) u := by
    intro u
    show g (q*(1-(-u)^2)) = g (q*(1-u^2))
    rw [neg_sq]
  have hneg : ∫⁻ u in Ioo (-1:ℝ) 0, g (q*(1-u^2)) = ∫⁻ u in Ioo (0:ℝ) 1, g (q*(1-u^2)) :=
    lintegral_neg_half (fun u : ℝ => g (q*(1-u^2))) hh
  have hsplit : ∫⁻ u in Ioo (-1:ℝ) 1, g (q*(1-u^2)) =
      (∫⁻ u in Ioo (-1:ℝ) 0, g (q*(1-u^2))) + ∫⁻ u in Ioo (0:ℝ) 1, g (q*(1-u^2)) :=
    lintegral_split (fun u : ℝ => g (q*(1-u^2)))
  rw [hsplit, hneg, add_self_half]
  exact (one_angle_change hq g).symm

end Kinetic
end
