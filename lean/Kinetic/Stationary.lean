module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Claims

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem mass_pos_or_zero {g : Density} (h : Admissible g) :
    0 < mass g ∨ g =ᵐ[volume] 0 := by
  by_cases hp : 0 < mass g
  · exact Or.inl hp
  right
  apply (integral_eq_zero_iff_of_nonneg_ae (ae_of_all volume h.2.1) h.2.2.1).mp
  exact le_antisymm (not_lt.mp hp) (integral_nonneg h.2.1)

theorem stationary_production_zero {g : Density} {d : Dissipation} {T : ℝ}
    (ht : 0 < T) (balance : Balance (fun _ => g) (fun _ => d g) T) :
    d g = 0 := by
  obtain ⟨hf, he⟩ := balance.2 0 T le_rfl ht.le le_rfl
  have hz : (total (fun _ => d g) 0 T).toReal = 0 := by linarith
  have zero := (ENNReal.toReal_eq_zero_iff _).mp hz
  have hit := zero.resolve_right hf.ne
  rw [total, setLIntegral_const] at hit
  have ht' : volume (Ioc (0 : ℝ) T) ≠ 0 := by
    rw [Real.volume_Ioc]
    exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  exact (mul_eq_zero.mp hit).resolve_right ht'

theorem steady_eq_of_equilibrium {γ : ℝ} {K : Dynamics} {g : Density}
    (trend : Equilibrates γ K) (h : Global γ K (fun _ => g)) (hm : 0 < mass g)
    (hi : Integrable (fun v => (1 + ‖v‖^2) * |g v - associated g v|)) :
    g =ᵐ[volume] associated g := by
  have hl := (trend _ h hm).2.2
  have hz : L1error g (associated g) true = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds (x := L1error g (associated g) true)) hl
  have he : (∫ v, (1 + ‖v‖^2) * |g v - associated g v|) = 0 := hz
  have ha := (integral_eq_zero_iff_of_nonneg_ae
    (ae_of_all volume (fun v : Vel => mul_nonneg (by positivity : 0 ≤ 1 + ‖v‖^2)
      (abs_nonneg (g v - associated g v)))) hi).mp he
  filter_upwards [ha] with v hv
  change (1+‖v‖^2) * |g v - associated g v| = 0 at hv
  exact sub_eq_zero.mp (abs_eq_zero.mp ((mul_eq_zero.mp hv).resolve_left (by positivity)))

end Kinetic
end
