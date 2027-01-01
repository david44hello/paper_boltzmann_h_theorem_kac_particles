module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.UniqueLandau

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic

namespace Unique

open Weak Graze Tail

variable {γ R : ℝ} {φ M u : Density}

/-- A radial cut in the relative velocity that tends to the indicator of the small ones. -/
def inside (m : ℕ) (z : Pair) : ℝ := Real.smoothTransition (m*(1-‖z.2‖^2))

theorem inside_smooth (m : ℕ) : ContDiff ℝ ∞ (inside m) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub
    ((contDiff_norm_sq ℝ).comp contDiff_snd)))
theorem inside_mem (m : ℕ) (z : Pair) : 0 ≤ inside m z ∧ inside m z ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
theorem inside_out (m : ℕ) {z : Pair} (h : ¬ ‖z.2‖ < 1) : inside m z = 0 := by
  refine Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg m) ?_)
  have := one_le_pow₀ (not_lt.mp h) (n := 2)
  linarith
theorem inside_limit (z : Pair) : Tendsto (fun m => inside m z) atTop (𝓝 (if ‖z.2‖ < 1 then 1 else 0)) := by
  split_ifs with h
  · have hp : 0 < 1-‖z.2‖^2 := by nlinarith [norm_nonneg z.2]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (1/(1-‖z.2‖^2))] with m hm
    refine (Real.smoothTransition.one_of_one_le ?_).symm
    rwa [div_le_iff₀ hp] at hm
  · simp only [inside_out _ h]
    exact tendsto_const_nhds

/-- The chain rule tested with the gradient of the exponent and a radial cut. -/
theorem chain_cut {h : ℝ → ℝ} {L : ℝ} (hh : ContDiff ℝ ∞ h) (hL : 0 ≤ L) (hd : ∀ p, |deriv h p| ≤ L)
    (hlip : ∀ p q, |h p - h q| ≤ L*|p-q|) (h0 : h 0 = 0) (hM : ExactMaxwellian M) (hφ : ContDiff ℝ ∞ φ)
    (hu : Admissible u) (hD : productionL γ u < ⊤) {X : Pair → ℝ} (x₁ : ContDiff ℝ ∞ X)
    (x₂ : HasCompactSupport X) (x₃ : tsupport X ⊆ offAxis)
    (x₄ : ∀ c k l : Vel, ‖l‖ = ‖k‖ → X (c,l) = X (c,k)) :
    Integrable (fun z => X z * (‖z.2‖^γ * -(deriv h (binaryDensity u z/binaryDensity (tilt M φ) z) *
      inner ℝ (selected u z - binaryDensity u z • testL φ z) (testL φ z)))) ∧
    4 * (∫ z, X z * (‖z.2‖^γ * -(deriv h (binaryDensity u z/binaryDensity (tilt M φ) z) *
      inner ℝ (selected u z - binaryDensity u z • testL φ z) (testL φ z)))) =
    ∫ z, X z * (binaryDensity (tilt M φ) z * h (binaryDensity u z/binaryDensity (tilt M φ) z) * gainL γ φ z) := by
  have hJ : OffTest (cutField γ φ X) := cutField_test hφ x₁ x₂ x₃
  obtain ⟨i₁,e₁⟩ := chain_weak hh hL hd hlip h0 hM hφ hu hD hJ
  have hgp : ∀ z, 0 < binaryDensity (tilt M φ) z := by
    obtain ⟨m,hm,e,θ,hθ,rfl⟩ := hM
    exact binary_pos fun v => mul_pos (maxwell_pos e hm hθ v) (Real.exp_pos _)
  have hGc := (tilt_smooth hM hφ).continuous
  set G := binaryDensity (tilt M φ)
  set F := binaryDensity u
  have hF : Integrable F := binary_integrable hu.2.2.1
  have hFm : Measurable F := binary_measurable hu.1
  let V (z : Pair) := G z * h (F z/G z)
  have hVm : Measurable V := hGc.measurable.mul (hh.continuous.measurable.comp (hFm.div hGc.measurable))
  have iV : Integrable V := by
    refine (hF.abs.const_mul L).mono' hVm.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    have h₁ := hlip (F z/G z) 0
    rw [h0,sub_zero,sub_zero,abs_div,abs_of_pos (hgp z)] at h₁
    rw [norm_mul,Real.norm_of_nonneg (hgp z).le,Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left h₁ (hgp z).le).trans (le_of_eq ?_)
    have := (hgp z).ne'
    field_simp
  -- the square of the gradient
  let S (z : Pair) := ∑ i, testL φ z i * cutField γ φ X i z
  have hSc : Continuous S := continuous_finsetSum _ fun i _ => (testL_i_smooth hφ i).continuous.mul (hJ.smooth i).continuous
  have hSs : HasCompactSupport S := by
    refine HasCompactSupport.intro x₂ fun z hz => Finset.sum_eq_zero fun i _ => ?_
    rw [cutField,image_eq_zero_of_notMem_tsupport hz,zero_mul,mul_zero]
  obtain ⟨B,hB⟩ := cc_bound hSc hSs
  obtain ⟨B',hB'⟩ := divX_bound hJ
  have i₂ : Integrable (fun z => S z * V z) := pair_bounded_int iV hSc.measurable hB
  have i₃ : Integrable (fun z => divX (cutField γ φ X) z * V z) := pair_bounded_int iV (divX_cont hJ).measurable hB'
  have hS (z : Pair) : S z = X z * (‖z.2‖^γ * ‖testL φ z‖^2) := by
    simp only [S,cutField]
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs,sq_abs,Fin.sum_univ_three]
    ring
  have hpt (z : Pair) : X z * (‖z.2‖^γ * -(deriv h (F z/G z) *
      inner ℝ (selected u z - F z • testL φ z) (testL φ z))) = S z * V z -
      ∑ i, (deriv h (F z/G z) * (selected u z i - F z * testL φ z i) + G z * h (F z/G z) * testL φ z i) *
        cutField γ φ X i z := by
    rw [hS]
    rw [EuclideanSpace.norm_sq_eq]
    simp only [vel_inner,cutField,V,Real.norm_eq_abs,sq_abs,Fin.sum_univ_three,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
    ring
  simp_rw [hpt]
  refine ⟨i₂.sub i₁,?_⟩
  rw [integral_sub i₂ i₁,e₁,sub_neg_eq_add]
  have e₂ : (∫ z, G z * h (F z/G z) * divX (cutField γ φ X) z) = ∫ z, divX (cutField γ φ X) z * V z :=
    integral_congr_ae (ae_of_all _ fun z => mul_comm _ _)
  rw [e₂,← integral_add i₂ i₃,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only
  rw [hS,divX_cut hφ x₁ x₂ x₃ x₄ z]
  simp only [V,gainL]
  ring

theorem radial_compl {X Y : Pair → ℝ} (hX : ∀ c k l : Vel, ‖l‖ = ‖k‖ → X (c,l) = X (c,k))
    (hY : ∀ c k l : Vel, ‖l‖ = ‖k‖ → Y (c,l) = Y (c,k)) (c k l : Vel) (h : ‖l‖ = ‖k‖) :
    (fun z => X z * Y z) (c,l) = (fun z => X z * Y z) (c,k) := by simp only [hX c k l h,hY c k l h]

/-- The estimate at one time for the Landau equation. -/
theorem level_landau (hl : -4 ≤ γ) (hg : γ < 0) (R : ℝ) : ∃ C, 0 ≤ C ∧
    ∀ M φ u : Density, ExactMaxwellian M → Mild φ R → (∀ v, |φ v| ≤ R) → Admissible u →
    productionL γ u < ⊤ →
    -(productionL γ u).toReal - pairingL γ φ u ≤
      (∫ z : Pair, kept u (tilt M φ) z * gainL γ φ z)/2 + C * (∫ z, dense u (tilt M φ) z) := by
  obtain ⟨C₀,hC₀,hpoint⟩ := landau_point_cap
  obtain ⟨L₁,hL₁,hcd⟩ := cap_deriv_bound
  have hclip : ∀ p q, |cap p - cap q| ≤ L₁*|p-q| := fun p q => by
    have := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := cap) (s := univ) (C := L₁)
      (fun x _ => (cap_smooth.differentiable (by simp)).differentiableAt) (fun x _ => hcd x) convex_univ
      (mem_univ q) (mem_univ p)
    simpa only [Real.norm_eq_abs] using this
  refine ⟨2*(C₀*(4*R^2)),by positivity,fun M φ u hM hφ hφb hu hD => ?_⟩
  have hR := hφ.nn
  have hφs := hφ.smooth
  obtain ⟨A,a₀,hA,ha₀,hMm,hMp,hMl⟩ := exact_below hM
  have hBel : Below (A*Real.exp R) a₀ (tilt M φ) := tilt_below hA hMm hMp hMl hφs.continuous.measurable (ae_of_all _ hφb)
  have hgp := hBel.pos
  have hw := pair_weight (γ := γ) (mul_pos hA (Real.exp_pos R)) ha₀ hl hg hBel
  have hk := kept_int hg hu hBel.meas hgp hw
  have hN := dense_int hu hBel.meas hgp
  have hG := gradient_of_finite hD
  obtain ⟨iD,eD⟩ := landau_real hu hD
  have hGp := binary_pos hgp
  have hGc := (tilt_smooth hM hφs).continuous
  have hgm := gainL_meas hφs γ
  have hgb := gainL_bound γ hφ
  set g := tilt M φ
  have hF : Integrable (binaryDensity u) := binary_integrable hu.2.2.1
  have hFm := binary_measurable hu.1
  have ham := selected_meas hu.1
  have hTm := Weak.testL_meas hφs
  let P (z : Pair) := -(‖selected u z‖^2/binaryDensity u z) + inner ℝ (selected u z) (testL φ z)
  -- the left side as an integral
  have iI : Integrable (fun z : Pair => inner ℝ ((-(‖z.2‖ ^ γ)) • selected u z) (testL φ z)) := by
    have hpm : Measurable (fun z : Pair => ‖z.2‖ ^ γ) := by fun_prop
    exact (landau_majorant hl hg R hu hD hR).mono' ((hpm.neg.smul ham).inner hTm).aestronglyMeasurable
      (ae_of_all _ (flux_le hφ γ u))
  have hPe (z : Pair) : ‖z.2‖^γ * P z = -(landauDensity γ u z) - inner ℝ ((-(‖z.2‖ ^ γ)) • selected u z) (testL φ z) := by
    simp only [P,landauDensity,real_inner_smul_left]
    ring
  have iP : Integrable (fun z : Pair => ‖z.2‖^γ * P z) := by
    simp_rw [hPe]
    exact iD.neg.sub iI
  have eP : 2 * (∫ z : Pair, ‖z.2‖^γ * P z) = -(productionL γ u).toReal - pairingL γ φ u := by
    simp_rw [hPe]
    have := integral_sub iD.neg iI
    simp only [Pi.neg_apply] at this
    rw [this,integral_neg,eD]
    unfold pairingL
    ring
  rw [← eP]
  obtain ⟨χ,x₁,x₂,x₃,x₄,x₅,x₆⟩ := radial_test_family
  have hθr (m : ℕ) (c k l : Vel) (h : ‖l‖ = ‖k‖) : inside m (c,l) = inside m (c,k) := by simp only [inside,h]
  have hθr' (m : ℕ) (c k l : Vel) (h : ‖l‖ = ‖k‖) : (fun z => 1 - inside m z) (c,l) = (fun z => 1 - inside m z) (c,k) := by
    simp only [hθr m c k l h]
  let Q := 12*(R+R^2)
  have hQ : 0 ≤ Q := by positivity
  -- the weights are bounded on the support of a cut
  have hχg (n : ℕ) : ∃ B, ∀ z, |χ n z * gainL γ φ z| ≤ B := by
    have hJ : OffTest (cutField γ φ (χ n)) := cutField_test hφs (x₁ n) (x₂ n) (x₃ n)
    have hc : Continuous fun z => 4*(divX (cutField γ φ (χ n)) z + ∑ i, testL φ z i * cutField γ φ (χ n) i z) :=
      continuous_const.mul ((divX_cont hJ).add (continuous_finsetSum _ fun i _ =>
        (testL_i_smooth hφs i).continuous.mul (hJ.smooth i).continuous))
    have he (z : Pair) : 4*(divX (cutField γ φ (χ n)) z + ∑ i, testL φ z i * cutField γ φ (χ n) i z) =
        χ n z * gainL γ φ z := by
      rw [divX_cut hφs (x₁ n) (x₂ n) (x₃ n) (x₆ n) z]
      unfold gainL
      rw [EuclideanSpace.norm_sq_eq]
      simp only [cutField,Real.norm_eq_abs,sq_abs,Fin.sum_univ_three]
      ring
    have hs : HasCompactSupport fun z => 4*(divX (cutField γ φ (χ n)) z + ∑ i, testL φ z i * cutField γ φ (χ n) i z) := by
      refine HasCompactSupport.intro (x₂ n) fun z hz => ?_
      rw [he,image_eq_zero_of_notMem_tsupport hz,zero_mul]
    obtain ⟨B,hB⟩ := cc_bound hc hs
    exact ⟨B,fun z => by rw [← he]; exact hB z⟩
  have hkm := kept_meas hu.1 hBel.meas (u := u) (g := g)
  -- the estimate with one cut
  have cut (n : ℕ) : (∫ z, χ n z * (‖z.2‖^γ * P z)) ≤
      (∫ z, χ n z * (kept u g z * gainL γ φ z))/4 + C₀*(4*R^2) * ∫ z, dense u g z := by
    have step (m : ℕ) : (∫ z, χ n z * (‖z.2‖^γ * P z)) ≤
        (∫ z, (inside m z * (binaryDensity g z * cap (binaryDensity u z/binaryDensity g z)) +
          (1 - inside m z) * binaryDensity u z) * (χ n z * gainL γ φ z))/4 +
          C₀*(4*R^2) * ∫ z, dense u g z := by
      have a₁ : ContDiff ℝ ∞ fun z => χ n z * inside m z := (x₁ n).mul (inside_smooth m)
      have a₂ : ContDiff ℝ ∞ fun z => χ n z * (1 - inside m z) := (x₁ n).mul (contDiff_const.sub (inside_smooth m))
      obtain ⟨i₁,e₁⟩ := chain_cut (γ := γ) cap_smooth (by linarith) hcd hclip (cap_eq (by norm_num)) hM hφs hu hD a₁
        (x₂ n).mul_right ((tsupport_mul_subset_left (f := χ n) (g := inside m)).trans (x₃ n)) (radial_compl (x₆ n) (hθr m))
      obtain ⟨i₂,e₂⟩ := chain_cut (γ := γ) (h := fun p => p) (L := 1) contDiff_id zero_le_one (fun p => by simp)
        (fun p q => by simp) rfl hM hφs hu hD a₂
        (x₂ n).mul_right ((tsupport_mul_subset_left (f := χ n) (g := fun z => 1 - inside m z)).trans (x₃ n))
        (fun c k l hc => by simp only [x₆ n c k l hc,hθr m c k l hc])
      have iχP : Integrable (fun z => χ n z * (‖z.2‖^γ * P z)) := pair_bounded_int iP (x₁ n).continuous.measurable
        (C := 1) fun z => abs_le.mpr ⟨by linarith [(x₄ n z).1],(x₄ n z).2⟩
      have hle : ∀ᵐ z : Pair, χ n z * (‖z.2‖^γ * P z) ≤
          (χ n z * inside m z * (‖z.2‖^γ * -(deriv cap (binaryDensity u z/binaryDensity g z) *
            inner ℝ (selected u z - binaryDensity u z • testL φ z) (testL φ z))) +
          χ n z * (1 - inside m z) * (‖z.2‖^γ * -(deriv (fun p => p) (binaryDensity u z/binaryDensity g z) *
            inner ℝ (selected u z - binaryDensity u z • testL φ z) (testL φ z)))) +
          C₀*(4*R^2) * dense u g z := by
        filter_upwards [hG.2.1,pair_norm_pos] with z hz hpos
        have hFn := binary_nn hu z
        have b₁ := hpoint (binaryDensity u z) (binaryDensity g z) (selected u z) (testL φ z) hFn hz (hGp z)
        have b₂ : P z ≤ -(inner ℝ (selected u z - binaryDensity u z • testL φ z) (testL φ z)) := by
          simp only [P]
          rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
          rcases hFn.eq_or_lt with hf|hf
          · rw [hz hf.symm,← hf]
            simp
          · have h₁ : 0 ≤ ‖selected u z - binaryDensity u z • testL φ z‖^2 := sq_nonneg _
            rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_of_nonneg hf.le] at h₁
            have h₂ : ‖selected u z‖^2/binaryDensity u z*binaryDensity u z = ‖selected u z‖^2 := by field_simp
            set s := ‖selected u z‖^2/binaryDensity u z
            have h₃ : 0 ≤ binaryDensity u z*(s - 2*inner ℝ (selected u z) (testL φ z) + binaryDensity u z*‖testL φ z‖^2) := by nlinarith
            have := nonneg_of_mul_nonneg_right h₃ hf
            linarith
        have hχ := x₄ n z
        have hθ := inside_mem m z
        have hkg : 0 ≤ ‖z.2‖^γ := Real.rpow_nonneg (norm_nonneg _) _
        have b₃ : inside m z * (‖z.2‖^γ * (C₀ * ‖testL φ z‖^2 * max (binaryDensity u z - 8*binaryDensity g z) 0)) ≤
            C₀*(4*R^2) * dense u g z := by
          have hmx := le_max_right (binaryDensity u z - 8*binaryDensity g z) 0
          by_cases h1 : ‖z.2‖ < 1
          · have hde : dense u g z = max (binaryDensity u z - 8*binaryDensity g z) 0 := if_pos h1
            rw [hde]
            have c₁ := pow_le_pow_left₀ (norm_nonneg _) (gradient_le hφ z) 2
            have c₂ : ‖z.2‖^γ * ‖testL φ z‖^2 ≤ 4*R^2 := by
              have c₃ : ‖z.2‖^γ * ‖z.2‖^4 ≤ 1 := by
                have : ‖z.2‖^γ * ‖z.2‖^4 = ‖z.2‖^(γ+4) := by rw [Real.rpow_add hpos,← Real.rpow_natCast _ 4]; norm_num
                rw [this]
                exact Real.rpow_le_one hpos.le h1.le (by linarith)
              calc ‖z.2‖^γ * ‖testL φ z‖^2 ≤ ‖z.2‖^γ * (2*R*(‖z.2‖ * min ‖z.2‖ 1))^2 := mul_le_mul_of_nonneg_left c₁ hkg
                _ = 4*R^2*(‖z.2‖^γ * ‖z.2‖^4) := by rw [min_eq_left h1.le]; ring
                _ ≤ 4*R^2*1 := mul_le_mul_of_nonneg_left c₃ (by positivity)
                _ = _ := mul_one _
            have c₄ := mul_le_mul_of_nonneg_right c₂ (mul_nonneg hC₀ hmx)
            have c₅ : 0 ≤ ‖z.2‖^γ * (C₀ * ‖testL φ z‖^2 * max (binaryDensity u z - 8*binaryDensity g z) 0) := by positivity
            have c₆ := mul_le_of_le_one_left c₅ hθ.2
            linarith
          · rw [inside_out m h1,zero_mul]
            exact mul_nonneg (by positivity) (dense_bounds hu hgp z).1
        have hdn : 0 ≤ C₀*(4*R^2) * dense u g z := mul_nonneg (by positivity) (dense_bounds hu hgp z).1
        have b₄ := mul_le_mul_of_nonneg_left b₁ (mul_nonneg (mul_nonneg hχ.1 hθ.1) hkg)
        have b₅ := mul_le_mul_of_nonneg_left b₂ (mul_nonneg (mul_nonneg hχ.1 (sub_nonneg.mpr hθ.2)) hkg)
        have b₆ := mul_le_mul_of_nonneg_left b₃ hχ.1
        have b₇ := mul_le_of_le_one_left hdn hχ.2
        have hid : deriv (fun p : ℝ => p) (binaryDensity u z/binaryDensity g z) = 1 := deriv_id _
        rw [hid]
        change χ n z * (‖z.2‖^γ * P z) ≤ _
        change χ n z * inside m z * ‖z.2‖^γ * P z ≤ _ at b₄
        linarith
      have h₁ := integral_mono_ae iχP ((i₁.add i₂).add (hN.const_mul (C₀*(4*R^2)))) hle
      have h₂ := integral_add (i₁.add i₂) (hN.const_mul (C₀*(4*R^2)))
      have h₃ := integral_add i₁ i₂
      simp only [Pi.add_apply] at h₁ h₂ h₃
      rw [h₂,h₃,integral_const_mul] at h₁
      refine h₁.trans (le_of_eq ?_)
      obtain ⟨B,hB⟩ := hχg n
      have hcm : Measurable fun z => binaryDensity g z * cap (binaryDensity u z/binaryDensity g z) :=
        hGc.measurable.mul (cap_smooth.continuous.measurable.comp (hFm.div hGc.measurable))
      have hci : Integrable fun z => binaryDensity g z * cap (binaryDensity u z/binaryDensity g z) := by
        refine hF.mono' hcm.aestronglyMeasurable (ae_of_all _ fun z => ?_)
        obtain ⟨c₁,c₂,_⟩ := cap_bounds (div_nonneg (binary_nn hu z) (hGp z).le)
        rw [Real.norm_of_nonneg (mul_nonneg (hGp z).le c₁)]
        refine (mul_le_mul_of_nonneg_left c₂ (hGp z).le).trans (le_of_eq ?_)
        have := (hGp z).ne'
        field_simp
      have hins : Measurable (inside m) := (inside_smooth m).continuous.measurable
      have bI (z) : |inside m z * (χ n z * gainL γ φ z)| ≤ B := by
        rw [abs_mul,abs_of_nonneg (inside_mem m z).1]
        exact (mul_le_of_le_one_left (abs_nonneg _) (inside_mem m z).2).trans (hB z)
      have bO (z) : |(1 - inside m z) * (χ n z * gainL γ φ z)| ≤ B := by
        rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (inside_mem m z).2)]
        exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [(inside_mem m z).1])).trans (hB z)
      have hχgm : Measurable fun z => χ n z * gainL γ φ z := (x₁ n).continuous.measurable.mul hgm
      have j₁ : Integrable fun z => inside m z * (χ n z * gainL γ φ z) *
          (binaryDensity g z * cap (binaryDensity u z/binaryDensity g z)) := pair_bounded_int hci (hins.mul hχgm) bI
      have j₂ : Integrable fun z => (1 - inside m z) * (χ n z * gainL γ φ z) * binaryDensity u z :=
        pair_bounded_int hF ((measurable_const.sub hins).mul hχgm) bO
      have k₁ : (∫ z, χ n z * inside m z * (binaryDensity g z * cap (binaryDensity u z/binaryDensity g z) * gainL γ φ z)) =
          ∫ z, inside m z * (χ n z * gainL γ φ z) * (binaryDensity g z * cap (binaryDensity u z/binaryDensity g z)) :=
        integral_congr_ae (ae_of_all _ fun z => by ring)
      have k₂ : (∫ z, χ n z * (1 - inside m z) * (binaryDensity g z * (binaryDensity u z/binaryDensity g z) * gainL γ φ z)) =
          ∫ z, (1 - inside m z) * (χ n z * gainL γ φ z) * binaryDensity u z := by
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        have := (hGp z).ne'
        simp only
        field_simp
      have k₃ : (∫ z, (inside m z * (binaryDensity g z * cap (binaryDensity u z/binaryDensity g z)) +
          (1 - inside m z) * binaryDensity u z) * (χ n z * gainL γ φ z)) =
          (∫ z, inside m z * (χ n z * gainL γ φ z) * (binaryDensity g z * cap (binaryDensity u z/binaryDensity g z))) +
          ∫ z, (1 - inside m z) * (χ n z * gainL γ φ z) * binaryDensity u z := by
        rw [← integral_add j₁ j₂]
        exact integral_congr_ae (ae_of_all _ fun z => by ring)
      rw [k₁] at e₁
      rw [k₂] at e₂
      rw [k₃]
      linarith
    obtain ⟨B,hB⟩ := hχg n
    have hlim : Tendsto (fun m => ∫ z, (inside m z * (binaryDensity g z * cap (binaryDensity u z/binaryDensity g z)) +
          (1 - inside m z) * binaryDensity u z) * (χ n z * gainL γ φ z)) atTop
        (𝓝 (∫ z, χ n z * (kept u g z * gainL γ φ z))) := by
      refine tendsto_integral_of_dominated_convergence (fun z => B * binaryDensity u z) (fun m => ?_)
        (hF.const_mul B) (fun m => ae_of_all _ fun z => ?_) (ae_of_all _ fun z => ?_)
      · exact ((((inside_smooth m).continuous.measurable.mul (hGc.measurable.mul
          (cap_smooth.continuous.measurable.comp (hFm.div hGc.measurable)))).add
          ((measurable_const.sub (inside_smooth m).continuous.measurable).mul hFm)).mul
          ((x₁ n).continuous.measurable.mul hgm)).aestronglyMeasurable
      · obtain ⟨c₁,c₂,_⟩ := cap_bounds (div_nonneg (binary_nn hu z) (hGp z).le)
        obtain ⟨t₁,t₂⟩ := inside_mem m z
        have hFn := binary_nn hu z
        have c₃ : binaryDensity g z * cap (binaryDensity u z/binaryDensity g z) ≤ binaryDensity u z := by
          refine (mul_le_mul_of_nonneg_left c₂ (hGp z).le).trans (le_of_eq ?_)
          have := (hGp z).ne'
          field_simp
        have c₄ : 0 ≤ binaryDensity g z * cap (binaryDensity u z/binaryDensity g z) := mul_nonneg (hGp z).le c₁
        have c₅ : 0 ≤ inside m z * (binaryDensity g z * cap (binaryDensity u z/binaryDensity g z)) +
            (1 - inside m z) * binaryDensity u z := add_nonneg (mul_nonneg t₁ c₄) (mul_nonneg (sub_nonneg.mpr t₂) hFn)
        have c₆ : inside m z * (binaryDensity g z * cap (binaryDensity u z/binaryDensity g z)) +
            (1 - inside m z) * binaryDensity u z ≤ binaryDensity u z := by
          have := mul_le_mul_of_nonneg_left c₃ t₁
          linarith
        rw [norm_mul,Real.norm_of_nonneg c₅,Real.norm_eq_abs,mul_comm]
        exact mul_le_mul (hB z) c₆ c₅ ((abs_nonneg _).trans (hB z))
      · have h₁ := ((((inside_limit z).mul_const (binaryDensity g z * cap (binaryDensity u z/binaryDensity g z))).add
          (((inside_limit z).const_sub 1).mul_const (binaryDensity u z))).mul_const (χ n z * gainL γ φ z))
        refine h₁.trans (le_of_eq ?_)
        congr 1
        unfold kept
        split_ifs <;> ring
    exact ge_of_tendsto' ((hlim.div_const 4).add_const _) step
  have lim₁ : Tendsto (fun n => ∫ z, χ n z * (‖z.2‖^γ * P z)) atTop (𝓝 (∫ z : Pair, ‖z.2‖^γ * P z)) :=
    integral_radial_limit iP x₁ x₄ x₅
  have ikg : Integrable (fun z => kept u g z * gainL γ φ z) := by
    refine (hk.const_mul Q).mono' (hkm.mul hgm).aestronglyMeasurable (pair_norm_pos.mono fun z hz => ?_)
    have h₁ := (kept_bounds hu hgp z).1
    rw [norm_mul,Real.norm_of_nonneg h₁,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (hgb z hz) h₁).trans (le_of_eq (by ring))
  have lim₂ := integral_radial_limit ikg x₁ x₄ x₅
  have := le_of_tendsto_of_tendsto' lim₁ ((lim₂.div_const 4).add_const _) cut
  linarith

/-- The comparison state has no gain in the mean. -/
theorem gainL_mean (hl : -4 ≤ γ) (hg : γ < 0) (hM : ExactMaxwellian M) (hφ : Mild φ R) (hφb : ∀ v, |φ v| ≤ R) :
    (∫ z, binaryDensity (tilt M φ) z * gainL γ φ z) = 0 := by
  obtain ⟨A,a₀,hA,ha₀,hMm,hMp,hMl⟩ := exact_below hM
  have hφs := hφ.smooth
  have hBel : Below (A*Real.exp R) a₀ (tilt M φ) := tilt_below hA hMm hMp hMl hφs.continuous.measurable (ae_of_all _ hφb)
  have hw := pair_weight (γ := γ) (mul_pos hA (Real.exp_pos R)) ha₀ hl hg hBel
  have hGp := binary_pos hBel.pos
  have hGs := tilt_smooth hM hφs
  obtain ⟨χ,x₁,x₂,x₃,x₄,x₅,x₆⟩ := radial_test_family
  have i₁ : Integrable (fun z => binaryDensity (tilt M φ) z * gainL γ φ z) := by
    refine (hw.const_mul (12*(R+R^2))).mono' (hGs.continuous.measurable.mul (gainL_meas hφs γ)).aestronglyMeasurable
      (pair_norm_pos.mono fun z hz => ?_)
    rw [norm_mul,Real.norm_of_nonneg (hGp z).le,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (gainL_bound γ hφ z hz) (hGp z).le).trans (le_of_eq (by ring))
  have hz (n : ℕ) : (∫ z, χ n z * (binaryDensity (tilt M φ) z * gainL γ φ z)) = 0 := by
    have hJ : OffTest (cutField γ φ (χ n)) := cutField_test hφs (x₁ n) (x₂ n) (x₃ n)
    have h₁ := rotation_parts hGs hJ
    have j₁ : Integrable (fun z => ∑ i, rotationD (binaryDensity (tilt M φ)) z i * cutField γ φ (χ n) i z) :=
      integrable_finsetSum _ fun i _ => ((rotationD_cont hGs i).mul (hJ.smooth i).continuous).integrable_of_hasCompactSupport
        (hJ.compact i).mul_left
    have j₂ : Integrable (fun z => binaryDensity (tilt M φ) z * divX (cutField γ φ (χ n)) z) := by
      refine integrable_finsetSum (s := Finset.univ) (f := fun i z => binaryDensity (tilt M φ) z * rotationD (cutField γ φ (χ n) i) z i)
        (fun i _ => (hGs.continuous.mul (rotationD_cont (hJ.smooth i) i)).integrable_of_hasCompactSupport
          (rotationD_compact (hJ.compact i) i).mul_left) |>.congr (ae_of_all _ fun z => ?_)
      simp only [divX,Finset.mul_sum]
    have h₂ : (∫ z, χ n z * (binaryDensity (tilt M φ) z * gainL γ φ z)) =
        4*((∫ z, ∑ i, rotationD (binaryDensity (tilt M φ)) z i * cutField γ φ (χ n) i z) +
          ∫ z, binaryDensity (tilt M φ) z * divX (cutField γ φ (χ n)) z) := by
      rw [← integral_add j₁ j₂,← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      simp only [tilt_rotation hM hφs,divX_cut hφs (x₁ n) (x₂ n) (x₃ n) (x₆ n) z]
      unfold gainL
      rw [EuclideanSpace.norm_sq_eq]
      simp only [cutField,Real.norm_eq_abs,sq_abs,Fin.sum_univ_three]
      ring
    rw [h₂,h₁]
    ring
  have := integral_radial_limit i₁ x₁ x₄ x₅
  simp only [hz] at this
  exact (tendsto_nhds_unique this tendsto_const_nhds)

end Unique

end Kinetic
end
