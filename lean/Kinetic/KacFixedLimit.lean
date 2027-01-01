module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacFixedMaster

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac.Fixed
open Flow

/-! Fixed number of particles: the limit of the systems with a cut-off. -/

variable {n : ℕ} {γ : ℝ} {b : ℝ → ℝ}

theorem cutoff_fair (r : ℝ≥0∞) : Fair (cutoff γ b r) := by
  intro k σ
  have hv : (away σ).val = -σ.val := rfl
  have ha : angle (-k) (away σ) = angle k σ := by
    unfold angle
    rw [hv,inner_neg_neg,norm_neg]
  unfold cutoff
  split_ifs
  · simp only [power,norm_neg,ha]
  · simp only [norm_neg,ha]

theorem cutoff_mono {r s : ℝ} (h : r ≤ s) (k : Vel) (σ : Direction) : cutoff γ b (ENNReal.ofReal r) k σ ≤ cutoff γ b (ENNReal.ofReal s) k σ := by
  have hrs : (ENNReal.ofReal r).toReal ≤ (ENNReal.ofReal s).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top (ENNReal.ofReal_le_ofReal h)
  have h0 : 0 ≤ ‖k‖ ^ γ := Real.rpow_nonneg (norm_nonneg _) _
  simp only [cutoff,if_neg ENNReal.ofReal_ne_top]
  exact mul_le_mul (min_le_min le_rfl hrs) (min_le_min le_rfl hrs) (le_min (le_max_left _ _) ENNReal.toReal_nonneg)
    (le_min h0 ENNReal.toReal_nonneg)

/-- The root of the product of Maxwellians. -/
def root (V : State (n+2)) : ℝ := Real.sqrt (tensor (maxwellian 1 0 1) (n+2) V)

theorem root_heavy : Heavy (volume : Measure (State (n+2))) root := by
  have hm : Measurable (root : State (n+2) → ℝ) := (tensor_meas (maxwellian_meas 1 0 1) (n+2)).sqrt
  refine ⟨hm,fun V => Real.sqrt_pos.mpr (tensor_pos one_pos V),?_⟩
  have hm' : AEStronglyMeasurable (fun V : State (n+2) => (root V : ℂ)) volume := (Complex.measurable_ofReal.comp hm).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hm']
  refine (tensor_int (maxwellian_int 0 one_pos) (n+2)).congr (ae_of_all _ fun V => ?_)
  beta_reduce
  have hs : 0 ≤ root V := Real.sqrt_nonneg _
  rw [Complex.norm_real,Real.norm_of_nonneg hs]
  exact (Real.sq_sqrt (tensor_pos one_pos V).le).symm

theorem root_inv {V W : State (n+2)} (h : inv V = inv W) : root V = root W := by
  unfold root
  rw [tensor_inv,tensor_inv,h]

/-- The evolution with the cut-off `r`. -/
def cutOrbit (γ : ℝ) (hb : Measurable b) (F : Space n) (t r : ℝ) : Space n :=
  orbit (mild_cutoff (γ := γ) hb (r := ENNReal.ofReal r) ENNReal.ofReal_lt_top) F t

/-- The evolutions with a cut-off converge in `L¹` at each time. -/
theorem cut_limit (hb : Measurable b) (F : Space n) {t : ℝ} (ht : 0 ≤ t) : ∃ w, Tendsto (cutOrbit γ hb F t) atTop (𝓝 w) := by
  have hM (r : ℝ) := mild_cutoff (γ := γ) hb (r := ENNReal.ofReal r) ENNReal.ofReal_lt_top
  exact jump_limit (fun r => (jump_swap (n := n) (hM r)).choose_spec) (fun r s h => jump_mono (hM r) (hM s) (cutoff_mono h)) root_heavy
    (fun r => jump_ae.mono fun z hz => root_inv hz) (fun r => total_runs (hM r)) ht (fun r => total_contract (hM r) ht) F

theorem dens_gap (F G : Space n) : (∫ V, |dens F V - dens G V|) ≤ ‖F - G‖ := by
  rw [L1.norm_eq_integral_norm]
  refine integral_mono_ae (gap_int (L1.integrable_coeFn F).norm (L1.integrable_coeFn G).norm) (L1.integrable_coeFn _).norm ?_
  filter_upwards [Lp.coeFn_sub F G] with V a
  rw [a]
  exact abs_norm_sub_norm_le _ _

theorem atom_dens {P₀ : Law (n+2)} (h : SymmetricProb P₀) : dens (atom P₀ h.2.2.1) =ᵐ[volume] P₀ := by
  filter_upwards [atom_coe P₀ h.2.2.1] with V a
  change ‖atom P₀ h.2.2.1 V‖ = _
  rw [a,Complex.norm_real,Real.norm_of_nonneg (h.2.1 V)]

/-- The limits in `L¹` are an evolution without cut-off. -/
theorem approx_of_limit (hb : Measurable b) {P₀ : Law (n+2)} (h : SymmetricProb P₀) {w : ℝ → Space n}
    (hw : ∀ t, 0 ≤ t → Tendsto (cutOrbit γ hb (atom P₀ h.2.2.1) t) atTop (𝓝 (w t))) :
    dens (w 0) =ᵐ[volume] P₀ ∧ (∀ t, 0 ≤ t → Good (w t)) ∧ ApproxEvolution (cutoff γ b) fun t => dens (w t) := by
  have hM (r : ℝ) := mild_cutoff (γ := γ) hb (r := ENNReal.ofReal r) ENNReal.ofReal_lt_top
  have hF : Good (atom P₀ h.2.2.1) := good_atom h
  have hG (r t) (ht : 0 ≤ t) : Good (cutOrbit γ hb (atom P₀ h.2.2.1) t r) := hF.exp (hM r) (cutoff_fair _) ht
  have hGw (t) (ht : 0 ≤ t) : Good (w t) := Good.limit (fun r => hG r t ht) (hw t ht)
  choose U hU1 hU2 hU3 using fun r : ℝ => orbit_version (hM r) (cutoff_fair _) hF
  have hP0 : dens (w 0) =ᵐ[volume] P₀ := by
    have e : w 0 = atom P₀ h.2.2.1 := tendsto_nhds_unique (hw 0 le_rfl) (tendsto_const_nhds.congr fun r => (orbit_zero (hM r) _).symm)
    rw [e]; exact atom_dens h
  refine ⟨hP0,hGw,fun t ht => (hGw t ht).prob,U,fun r _ => ⟨?_,orbit_master (hM r) (cutoff_fair _) hF (hU1 r) (hU2 r) (hU3 r)⟩,fun t ht => ?_⟩
  · refine ((hU3 r 0 le_rfl).trans ?_).trans hP0.symm
    rw [orbit_zero]; exact atom_dens h
  · refine squeeze_zero (fun r => integral_nonneg fun _ => abs_nonneg _) (fun r => ?_) (tendsto_iff_norm_sub_tendsto_zero.mp (hw t ht))
    refine le_trans (le_of_eq (integral_congr_ae ?_)) (dens_gap _ _)
    filter_upwards [hU3 r t ht] with V a
    rw [a]; rfl

/-- For a fixed number of particles the solutions with a cut-off converge, and the limit is an evolution without cut-off. -/
theorem approx_exists (hb : Measurable b) {P₀ : Law (n+2)} (h : SymmetricProb P₀) :
    ∃ P : ℝ → Law (n+2), P 0 =ᵐ[volume] P₀ ∧ ApproxEvolution (cutoff γ b) P := by
  choose w hw using fun t : {t : ℝ // 0 ≤ t} => cut_limit (γ := γ) hb (atom P₀ h.2.2.1) t.2
  let w' (t : ℝ) : Space n := if ht : 0 ≤ t then w ⟨t,ht⟩ else 0
  have hw' (t) (ht : 0 ≤ t) : w' t = w ⟨t,ht⟩ := dif_pos ht
  obtain ⟨h₁,-,h₂⟩ := approx_of_limit (w := w') hb h fun t ht => by rw [hw' t ht]; exact hw ⟨t,ht⟩
  exact ⟨_,h₁,h₂⟩

end Kinetic.Kac.Fixed
end
