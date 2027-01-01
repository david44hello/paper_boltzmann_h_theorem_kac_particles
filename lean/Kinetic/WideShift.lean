module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model
public import Kinetic.Smoothing
public import Kinetic.CoshFactor
public import Kinetic.RotatedDifference

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

private lemma wide_exp_tangent (a b : ℝ) :
    Real.exp a - Real.exp b ≤ Real.exp a * (a - b) := by
  have ht := mul_le_mul_of_nonneg_left
    (Real.add_one_le_exp (b - a)) (Real.exp_pos a).le
  rw [← Real.exp_add, show a + (b - a) = b by ring] at ht
  linear_combination ht

private lemma wide_core {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ r s d : ℝ, 0 ≤ r → 0 ≤ s → 0 ≤ d → s ≤ r + d →
      Real.exp (-r^2 / (2*δ^2)) - Real.exp (-s^2 / (2*δ^2)) ≤
        K * d * Real.exp (-r^2 / (2*(2*δ)^2)) := by
  have hδ2 : 0 < δ^2 := by positivity
  refine ⟨1 + (3*δ^2 + 2) / (2*δ^2), by positivity, ?_⟩
  intro r s d hr hs hd hsd
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = 3*r^2 / (8*δ^2) := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by
    rw [hu]
    positivity
  have hum : u * (8*δ^2) = 3*r^2 := by
    rw [hu]
    exact div_mul_cancel₀ _ (by positivity)
  have harg : -r^2 / (2*δ^2) + u = -r^2 / (2*(2*δ)^2) := by
    rw [hu]
    first
      | ring1
      | (field_simp <;> ring1)
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (-r^2 / (2*(2*δ)^2)) := ⟨_, rfl⟩
  have hE0 : 0 < E := by
    rw [hE]
    exact Real.exp_pos _
  have hsplit : Real.exp (-r^2 / (2*δ^2)) * Real.exp u = E := by
    rw [hE, ← Real.exp_add, harg]
  rw [← hE]
  have h7 : (1 + (3*δ^2 + 2) / (2*δ^2)) * d * E =
      (3*δ^2 + 2) / (2*δ^2) * d * E + d * E := by ring
  have hdE : 0 ≤ d * E := mul_nonneg hd hE0.le
  rcases le_total 1 d with h1 | h1
  · have h2 : Real.exp (-r^2 / (2*δ^2)) ≤ E := by
      rw [hE]
      apply Real.exp_le_exp.mpr
      linarith only [harg, hu0]
    have h4 : E ≤ d * E := le_mul_of_one_le_left hE0.le h1
    have h5 : 0 ≤ (3*δ^2 + 2) / (2*δ^2) * d * E := by positivity
    have h6 := Real.exp_pos (-s^2 / (2*δ^2))
    rw [h7]
    linarith only [h2, h4, h5, h6]
  · have hab : -r^2 / (2*δ^2) - -s^2 / (2*δ^2) ≤ d * (r^2 + 2) / (2*δ^2) := by
      have heq : -r^2 / (2*δ^2) - -s^2 / (2*δ^2) = (s^2 - r^2) / (2*δ^2) := by
        ring
      rw [heq]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hsq : s^2 ≤ (r + d)^2 := pow_le_pow_left₀ hs hsd 2
      have hdd : d * d ≤ d * 1 := mul_le_mul_of_nonneg_left h1 hd
      have hdr : 0 ≤ d * (r - 1)^2 := mul_nonneg hd (sq_nonneg _)
      nlinarith only [hsq, hdd, hdr, hd]
    have hpoly : r^2 + 2 ≤ (3*δ^2 + 2) * Real.exp u := by
      calc
        r^2 + 2 ≤ (3*δ^2 + 2) * (u + 1) := by
          nlinarith only [hum, hu0, sq_nonneg r, hδ2]
        _ ≤ (3*δ^2 + 2) * Real.exp u :=
          mul_le_mul_of_nonneg_left (Real.add_one_le_exp u) (by positivity)
    have h5 : Real.exp (-r^2 / (2*δ^2)) * (r^2 + 2) ≤ (3*δ^2 + 2) * E := by
      calc
        Real.exp (-r^2 / (2*δ^2)) * (r^2 + 2)
            ≤ Real.exp (-r^2 / (2*δ^2)) * ((3*δ^2 + 2) * Real.exp u) :=
          mul_le_mul_of_nonneg_left hpoly (Real.exp_pos _).le
        _ = (3*δ^2 + 2) * (Real.exp (-r^2 / (2*δ^2)) * Real.exp u) := by ring
        _ = (3*δ^2 + 2) * E := by rw [hsplit]
    calc
      Real.exp (-r^2 / (2*δ^2)) - Real.exp (-s^2 / (2*δ^2))
          ≤ Real.exp (-r^2 / (2*δ^2)) *
              (-r^2 / (2*δ^2) - -s^2 / (2*δ^2)) := wide_exp_tangent _ _
      _ ≤ Real.exp (-r^2 / (2*δ^2)) * (d * (r^2 + 2) / (2*δ^2)) :=
        mul_le_mul_of_nonneg_left hab (Real.exp_pos _).le
      _ = d / (2*δ^2) * (Real.exp (-r^2 / (2*δ^2)) * (r^2 + 2)) := by ring
      _ ≤ d / (2*δ^2) * ((3*δ^2 + 2) * E) :=
        mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = (3*δ^2 + 2) / (2*δ^2) * d * E := by ring
      _ ≤ (1 + (3*δ^2 + 2) / (2*δ^2)) * d * E := by
        rw [h7]
        linarith only [hdE]

theorem gaussian_shift_wide {δ : ℝ} (hd : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : Vel,
      |gVel δ x - gVel δ y| ≤ C * ‖x-y‖ * (gVel (2*δ) x + gVel (2*δ) y) := by
  obtain ⟨K, hK0, hK⟩ := wide_core hd
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (2 * Real.pi * δ^2) ^ (-3/2 : ℝ) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = (2 * Real.pi * (2*δ)^2) ^ (-3/2 : ℝ) := ⟨_, rfl⟩
  have hA0 : 0 < A := by
    rw [hA]
    exact Real.rpow_pos_of_pos (by positivity) _
  have hB0 : 0 < B := by
    rw [hB]
    exact Real.rpow_pos_of_pos (by positivity) _
  have hg : ∀ v : Vel, gVel δ v = A * Real.exp (-‖v‖^2 / (2*δ^2)) := by
    intro v
    unfold gVel
    rw [hA]
  have hG : ∀ v : Vel, gVel (2*δ) v = B * Real.exp (-‖v‖^2 / (2*(2*δ)^2)) := by
    intro v
    unfold gVel
    rw [hB]
  have hG0 : ∀ v : Vel, 0 ≤ gVel (2*δ) v := by
    intro v
    rw [hG v]
    exact mul_nonneg hB0.le (Real.exp_pos _).le
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = A * K / B := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by
    rw [hC]
    positivity
  have hCB : C * B = A * K := by
    rw [hC]
    exact div_mul_cancel₀ _ hB0.ne'
  have key : ∀ x y : Vel,
      gVel δ x - gVel δ y ≤ C * ‖x - y‖ * gVel (2*δ) x := by
    intro x y
    have hsd : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by
      have h := norm_sub_norm_le y x
      rw [norm_sub_rev y x] at h
      linarith only [h]
    have h := hK ‖x‖ ‖y‖ ‖x - y‖ (norm_nonneg _) (norm_nonneg _)
      (norm_nonneg _) hsd
    rw [hg x, hg y, hG x]
    calc
      A * Real.exp (-‖x‖^2 / (2*δ^2)) - A * Real.exp (-‖y‖^2 / (2*δ^2))
          = A * (Real.exp (-‖x‖^2 / (2*δ^2)) -
              Real.exp (-‖y‖^2 / (2*δ^2))) := by ring
      _ ≤ A * (K * ‖x - y‖ * Real.exp (-‖x‖^2 / (2*(2*δ)^2))) :=
        mul_le_mul_of_nonneg_left h hA0.le
      _ = (A * K) * ‖x - y‖ * Real.exp (-‖x‖^2 / (2*(2*δ)^2)) := by ring
      _ = (C * B) * ‖x - y‖ * Real.exp (-‖x‖^2 / (2*(2*δ)^2)) := by rw [hCB]
      _ = C * ‖x - y‖ * (B * Real.exp (-‖x‖^2 / (2*(2*δ)^2))) := by ring
  refine ⟨C, hC0, ?_⟩
  intro x y
  have k1 := key x y
  have k2 := key y x
  rw [norm_sub_rev y x] at k2
  have p1 : 0 ≤ C * ‖x - y‖ * gVel (2*δ) x :=
    mul_nonneg (mul_nonneg hC0 (norm_nonneg _)) (hG0 x)
  have p2 : 0 ≤ C * ‖x - y‖ * gVel (2*δ) y :=
    mul_nonneg (mul_nonneg hC0 (norm_nonneg _)) (hG0 y)
  rw [mul_add]
  exact abs_le.mpr ⟨by linarith only [k2, p1], by linarith only [k1, p2]⟩

end Kinetic
end
