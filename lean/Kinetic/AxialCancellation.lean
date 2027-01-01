module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.ImpactTests

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic


def axialJump (φ : Density) (z : Collision) :=
  jump φ z + jump φ (z.1,dirMap (axialTurn z.1.2) z.2)

theorem axialJump_bound {φ : Density} {M : ℝ} (h : IsTest φ) (hM : 0 ≤ M)
    (hb : GradientBound φ M) (z : Collision) :
    |axialJump φ z| ≤ 3 * M * impact z ^ 2 * ‖z.1.2‖^2 := by
  let c := z.1.1
  let k := z.1.2
  let σ := z.2
  let τ := dirMap (axialTurn k) σ
  let d := fun ω : Direction => ‖k‖ • ω.val - k
  let L := pairSlope φ c k
  let A := fun ω => jump φ ((c,k),ω) - L (d ω)
  have hr (ω) : |A ω| ≤ M * (angle k ω * ‖k‖)^2 := by
    exact (pair_remainder h hM hb c k _).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (impact_chord k ω) _) hM)
  have ht := hr τ
  rw [show angle k τ = angle k σ from axialTurn_angle k σ] at ht
  have hl : |L (d σ + d τ)| ≤ M * ‖k‖ * (angle k σ ^ 2 * ‖k‖) := by
    rw [← Real.norm_eq_abs]
    exact (L.le_opNorm _).trans (mul_le_mul (pairSlope_norm hb _ _)
      (axial_displacement _ _) (norm_nonneg _) (by positivity))
  have he : axialJump φ z = A σ + A τ + L (d σ + d τ) := by
    rw [map_add]
    change jump φ ((c,k),σ) + jump φ ((c,k),τ) = _
    unfold A
    ring
  rw [he]
  exact (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
    (add_le_add (hr σ) ht)) hl).trans_eq (by change _ = 3*M*angle k σ ^ 2 * ‖k‖^2; ring))

theorem jump_moment_limit {g : Density} {φ : ℕ → Density} {M : ℝ}
    (h : MomentTests g φ M) (z : Collision) : ∀ᶠ n in atTop, jump (φ n) z = 0 := by
  have he (v) := (h.2.2.2.2.1 v).mono fun _ hx => hx.eq_of_nhds
  let c := z.1.1
  let k := z.1.2
  let l := ‖k‖ • z.2.val
  filter_upwards [he (c + (1/2:ℝ) • l), he (c - (1/2:ℝ) • l),
    he (c + (1/2:ℝ) • k), he (c - (1/2:ℝ) • k)] with n a b d e
  refine Eq.trans ?_ (h.2.1 z)
  change φ n (c + (1/2:ℝ) • l) + φ n (c - (1/2:ℝ) • l) -
    (φ n (c + (1/2:ℝ) • k) + φ n (c - (1/2:ℝ) • k)) = _
  rw [a,b,d,e]
  rfl

end Kinetic
end
