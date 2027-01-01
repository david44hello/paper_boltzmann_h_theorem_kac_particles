module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.RadialGrowth
public import Kinetic.LandauFatou

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Radial

variable {γ T : ℝ} {g : Path}

theorem Profile.uniform_clipped (h : Profile γ T g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R > 0, ∀ t ∈ Icc 0 T, clipped R (g t) ≤ C := by
  let M := mass (g 0)
  let K := 8*T*avgConstant γ*M
  have ht : Tendsto (fun D : ℝ => D^γ) atTop (𝓝 0) := by
    simpa only [neg_neg] using tendsto_rpow_neg_atTop (neg_pos.mpr h.hi)
  have hk := ht.const_mul K
  rw [mul_zero] at hk
  obtain ⟨D,hD,hd⟩ := ((eventually_ge_atTop (1:ℝ)).and
    (hk.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)))).exists
  let A := 2*energy (g 0) + K * D^2 * M
  refine ⟨max 0 (2*A),le_max_left ..,?_⟩
  intro R hr
  let S := (fun t => clipped R (g t)) '' Icc 0 T
  have hs : S.Nonempty := ⟨_,0,h.zero,rfl⟩
  have hb : BddAbove S := by
    refine ⟨R*M,?_⟩
    rintro _ ⟨t,ht',rfl⟩
    exact h.clip_le hr.le ht'
  have hl (t) (ht' : t ∈ Icc 0 T) : clipped R (g t) ≤ sSup S :=
    le_csSup hb ⟨t,ht',rfl⟩
  have hu : sSup S ≤ A + (K*D^γ) * sSup S := by
    apply csSup_le hs
    rintro _ ⟨t,ht',rfl⟩
    apply (h.growth hr hD hl ht').trans_eq
    unfold lossBound A K M
    ring
  intro t ht'
  have hn : 0 ≤ clipped R (g t) :=
    integral_nonneg fun v => mul_nonneg (cap_nonneg hr.le _) (h.nn t _)
  have hh := mul_le_mul_of_nonneg_right hd.le (hn.trans (hl t ht'))
  exact (hl t ht').trans ((show sSup S ≤ 2*A by linarith only [hu,hh]).trans (le_max_right ..))

theorem Profile.energy_bound (h : Profile γ T g) : EnergyBound g T := by
  obtain ⟨C,hC,hb⟩ := h.uniform_clipped
  have h₁ (t) (ht : t ∈ Icc 0 T) :
      Integrable (fun v => ‖v‖^2 * g t v) ∧ energy (g t) ≤ C := by
    let F (n : ℕ) (v : Vel) := cap ((n:ℝ)+1) v * g t v
    have hp (n : ℕ) : 0 < (n:ℝ)+1 := by positivity
    refine real_uniform_fatou (F := F) hC
      (fun n => (cap_meas _).mul (slice_measurable h.meas t))
      (fun n v => mul_nonneg (cap_nonneg (hp n).le v) (h.nn t v)) ?_
      (fun n => ⟨cap_int (hp n).le (h.int t ht),hb _ (hp n) t ht⟩)
    intro v
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (‖v‖^2))] with n hn
    simp only [F,cap,min_eq_right (hn.trans (le_add_of_nonneg_right zero_le_one))]
  refine ⟨h.pos,h.meas,fun t ht => ⟨slice_measurable h.meas t,h.nn t,h.int t ht,(h₁ t ht).1⟩,
    mass (g 0) + C,?_⟩
  intro t ht
  rw [h.conserved t ht]
  exact add_le_add le_rfl (h₁ t ht).2

end Radial

end Kinetic
end
