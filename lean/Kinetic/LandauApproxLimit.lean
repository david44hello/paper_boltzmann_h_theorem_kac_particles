module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.LandauWeightApprox
public import Kinetic.LandauCommutation
public import Kinetic.SubseqL1

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic


theorem damped_error {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1)
    {G : Pair → ℝ} (hi : Integrable (dampedGradient G)) (x : Pair)
    (hj : Integrable (fun z => smoothWeight δ x.1 x.2 z * G z)) :
    |pairSmoothed δ G x - quadraticWeight x * pairSmoothed δ (dampedGradient G) x| ≤
      (128 * (1 + 2*‖x.2‖)) * δ * widen δ (fun z => |dampedGradient G z|) x := by
  let L := smoothWeight δ x.1 x.2
  let H := dampedGradient G
  have hk : Integrable (fun z => L z * H z) := pair_integrable hi hd x.1 x.2 false
  have he z : G z = quadraticWeight z * H z := by
    have hp : 0 < quadraticWeight z := by unfold quadraticWeight; positivity
    exact (mul_div_cancel₀ (G z) hp.ne').symm
  change |(∫ z, L z * G z) - quadraticWeight x * (∫ z, L z * H z)| ≤ _
  rw [← integral_const_mul, ← integral_sub hj (hk.const_mul _)]
  unfold widen
  rw [← integral_const_mul]
  apply le_trans abs_integral_le_integral_abs
  refine integral_mono (hj.sub (hk.const_mul _)).abs ((wide_integrable hd hi.abs x).const_mul _) ?_
  intro z
  have h := mul_le_mul_of_nonneg_right (weight_difference hd hu x z) (abs_nonneg (H z))
  refine le_trans ?_ (h.trans_eq (mul_assoc _ _ _))
  change |L z * G z - quadraticWeight x * (L z * H z)| ≤ L z * _ * _
  rw [he z,show L z * (quadraticWeight z * H z) - quadraticWeight x * (L z * H z) =
    L z * (quadraticWeight z - quadraticWeight x) * H z by ring,abs_mul,abs_mul,
    abs_of_pos (show 0 < L z from smoothWeight_pos hd _ _ _)]

theorem wide_integrable_input {H : Pair → ℝ} (hi : Integrable H) (hm : Measurable H)
    {δ : ℝ} (hd : 0 < δ) : Integrable (widen δ (fun z => |H z|)) := by
  have he : (∫⁻ z, ENNReal.ofReal |H z|) < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hi.abs (ae_of_all _ fun z => abs_nonneg _)]
    exact ENNReal.ofReal_lt_top
  simpa only [ENNReal.toReal_ofReal (abs_nonneg _)] using widen_L1 hd hm.abs.ennreal_ofReal he

theorem angular_ae_subsequence {a : ℝ} (ha : 0 < a) (hu : a ≤ 4)
    {F G : Pair → ℝ} (hf : Integrable F) (hm : Measurable F) (hp : ∀ z, 0 ≤ F z)
    (hg : Measurable G) (hfin : scalarAction (-a) F G < ⊤)
    {d : ℕ → ℝ} (hd : ∀ n, 0 < d n) (ht : Tendsto d atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ x,
      Tendsto (fun n => pairSmoothed (d (φ n)) G x) atTop (𝓝 (G x)) := by
  let H := dampedGradient G
  have hi : Integrable H := weighted_gradient_integrable ha hu hf hm hp hg hfin
  have hH : Measurable H := hg.div
    (show Measurable quadraticWeight by unfold quadraticWeight; fun_prop)
  obtain ⟨φ,hφ,h₁⟩ := l1_ae_subseq (μ := volume)
    (fun n => (smoothed_pair_mass (hd n) hi).1) hi (smoothPair_L1 hi hH hd ht)
  obtain ⟨ψ,hψ,h₂⟩ := l1_ae_subseq (μ := volume)
    (fun n => wide_integrable_input hi hH (hd (φ n))) hi.abs
    (widen_L1_limit hi.abs hH.abs (fun n => hd (φ n)) (ht.comp hφ.tendsto_atTop))
  let q := φ ∘ ψ
  have hq : StrictMono q := hφ.comp hψ
  refine ⟨q,hq,?_⟩
  filter_upwards [h₁,h₂] with x hx hy
  have hl : Tendsto (fun n => quadraticWeight x * pairSmoothed (d (q n)) H x)
      atTop (𝓝 (G x)) := by
    have hp₀ : 0 < quadraticWeight x := by unfold quadraticWeight; positivity
    have he : quadraticWeight x * H x = G x := mul_div_cancel₀ _ hp₀.ne'
    exact he ▸ ((hx.comp hψ.tendsto_atTop).const_mul (quadraticWeight x))
  have ht' := ht.comp hq.tendsto_atTop
  have hb := ((ht'.const_mul (128*(1+2*‖x.2‖))).mul hy)
  rw [mul_zero, zero_mul] at hb
  have he : Tendsto (fun n => |pairSmoothed (d (q n)) G x -
      quadraticWeight x * pairSmoothed (d (q n)) H x|) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hb
    filter_upwards [ht'.eventually (gt_mem_nhds zero_lt_one)] with n hn
    exact damped_error (hd _) hn.le hi x
      (gaussian_gradient_integrable (hd _) ha hu hf hm hp hg hfin _ _)
  have hzero : Tendsto (fun n => pairSmoothed (d (q n)) G x -
      quadraticWeight x * pairSmoothed (d (q n)) H x) atTop (𝓝 0) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simpa only [dist_zero_right,Real.norm_eq_abs] using he
  have hh := hzero.add hl
  simp only [sub_add_cancel,zero_add] at hh
  exact hh

end Kinetic
end
