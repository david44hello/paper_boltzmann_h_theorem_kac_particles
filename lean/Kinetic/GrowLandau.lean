module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.GrowBoltz
public import Kinetic.UniqueLevel

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic

namespace Grow

open Unique Weak Graze Tail

variable {γ : ℝ} {φ M u : Density} {B A m : ℝ} {κ q : ℕ}

/-- The gain of the Landau equation with a weight that grows. -/
theorem gainL_grow (B : ℝ) (κ : ℕ) : ∃ Q, 0 ≤ Q ∧ ∀ φ, Rise φ B κ → ∀ γ, ∀ z : Pair, 0 < ‖z.2‖ →
    |gainL γ φ z| ≤ Q*(size z^(2*κ+2)*‖z.2‖^(γ+2)) := by
  obtain ⟨D,hD,h⟩ := rise_landau κ
  refine ⟨12*(D*|B|+(D*|B|)^2),by positivity,fun φ hφ γ z hz => ?_⟩
  have hB := hφ.nn
  rw [abs_of_nonneg hB]
  refine ((h φ B hφ z).2 γ hz).trans ?_
  obtain ⟨z₁,_,z₃⟩ := size_split z κ
  have a₁ := mul_le_mul_of_nonneg_left z₃ (by positivity : 0 ≤ D*B)
  have a₂ := mul_le_mul_of_nonneg_left z₁ (by positivity : 0 ≤ (D*B)^2)
  have hp : 0 ≤ ‖z.2‖^(γ+2) := Real.rpow_nonneg (norm_nonneg _) _
  have a₃ : D*B*size z^κ+(D*B*size z^κ)^2 ≤ (D*B+(D*B)^2)*size z^(2*κ+2) := by
    have : (D*B*size z^κ)^2 = (D*B)^2*(size z^κ)^2 := by ring
    rw [this]
    linarith
  have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a₃ (by norm_num : (0:ℝ) ≤ 12)) hp
  exact this.trans (le_of_eq (by ring))

/-- A smooth cut that tends to the indicator of the close pairs. -/
def nearCut (q m : ℕ) (z : Pair) : ℝ := Real.smoothTransition (m*(1-room q z))

theorem nearCut_smooth (q m : ℕ) : ContDiff ℝ ∞ (nearCut q m) := by
  have h₁ : ContDiff ℝ ∞ (room q) := by
    unfold room
    exact ((contDiff_const.add ((contDiff_norm_sq ℝ).comp contDiff_fst)).pow _).mul ((contDiff_norm_sq ℝ).comp contDiff_snd)
  exact Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub h₁))
theorem nearCut_mem (q m : ℕ) (z : Pair) : 0 ≤ nearCut q m z ∧ nearCut q m z ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
theorem nearCut_out (m : ℕ) {z : Pair} (h : ¬ room q z < 1) : nearCut q m z = 0 := by
  refine Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg m) ?_)
  linarith [not_lt.mp h]
theorem nearCut_limit (q : ℕ) (z : Pair) : Tendsto (fun m => nearCut q m z) atTop (𝓝 (if room q z < 1 then 1 else 0)) := by
  split_ifs with h
  · have hp : 0 < 1-room q z := by linarith
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (1/(1-room q z))] with m hm
    refine (Real.smoothTransition.one_of_one_le ?_).symm
    rwa [div_le_iff₀ hp] at hm
  · simp only [nearCut_out _ h]
    exact tendsto_const_nhds
theorem nearCut_radial (q m : ℕ) (c k l : Vel) (h : ‖l‖ = ‖k‖) : nearCut q m (c,l) = nearCut q m (c,k) := by
  simp only [nearCut,room,h]

/-- The estimate at one time for the Landau equation. -/
theorem level_growL (hl : -4 ≤ γ) (hg : γ < 0) (B A m : ℝ) (hA : 0 < A) (κ : ℕ) : ∃ C, 0 ≤ C ∧
    ∀ M φ u : Density, ExactMaxwellian M → Rise φ B κ → (∃ B', Mild φ B') →
    Held A m (18*(2*κ+2)) (tilt M φ) → Load m (18*(2*κ+2)) u → productionL γ u < ⊤ →
    -(productionL γ u).toReal - pairingL γ φ u ≤
      (∫ z : Pair, keptQ (2*κ+2) u (tilt M φ) z * gainL γ φ z)/2 +
        C * (∫ z, size z^(2*κ+2)*denseQ (2*κ+2) u (tilt M φ) z) := by
  obtain ⟨C₀,hC₀,hpoint⟩ := landau_point_cap
  obtain ⟨L₁,hL₁,hcd⟩ := cap_deriv_bound
  obtain ⟨D₀,hD₀,hrise⟩ := rise_landau κ
  obtain ⟨Q,hQ,hgain⟩ := gainL_grow B κ
  have hclip : ∀ p q, |cap p - cap q| ≤ L₁*|p-q| := fun p q => by
    have := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := cap) (s := univ) (C := L₁)
      (fun x _ => (cap_smooth.differentiable (by simp)).differentiableAt) (fun x _ => hcd x) convex_univ
      (mem_univ q) (mem_univ p)
    simpa only [Real.norm_eq_abs] using this
  refine ⟨2*(C₀*(4*(D₀*B)^2)),by positivity,fun M φ u hM hφ hmild hgH hu' hD => ?_⟩
  set q := 2*κ+2
  have hu : Admissible u := hu'.admissible (by omega)
  obtain ⟨B',hB'⟩ := hmild
  have hφs := hφ.smooth
  have hB := hφ.nn
  have hgp := hgH.pos
  have hk := (keptQ_int hl hg (by omega) hA hgH hu').1
  have hN := denseQ_int (q := q) (by omega) hu' hgH.meas hgp
  have hG := gradient_of_finite hD
  obtain ⟨iD,eD⟩ := landau_real hu hD
  have hGp := binary_pos hgp
  have hGc := (tilt_smooth hM hφs).continuous
  have hgm := gainL_meas hφs γ
  set g := tilt M φ
  have hF : Integrable (binaryDensity u) := binary_integrable hu.2.2.1
  have hFm := binary_measurable hu.1
  have ham := selected_meas hu.1
  have hTm := Weak.testL_meas hφs
  let P (z : Pair) := -(‖selected u z‖^2/binaryDensity u z) + inner ℝ (selected u z) (testL φ z)
  have iI : Integrable (fun z : Pair => inner ℝ ((-(‖z.2‖ ^ γ)) • selected u z) (testL φ z)) := by
    have hpm : Measurable (fun z : Pair => ‖z.2‖ ^ γ) := by fun_prop
    exact (landau_majorant hl hg B' hu hD hB'.nn).mono' ((hpm.neg.smul ham).inner hTm).aestronglyMeasurable
      (ae_of_all _ (flux_le hB' γ u))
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
  have hkm := keptQ_meas (q := q) hu.1 hgH.meas (u := u) (g := g)
  -- the estimate with one cut
  have cut (n : ℕ) : (∫ z, χ n z * (‖z.2‖^γ * P z)) ≤
      (∫ z, χ n z * (keptQ q u g z * gainL γ φ z))/4 + C₀*(4*(D₀*B)^2) * ∫ z, size z^q*denseQ q u g z := by
    have step (m : ℕ) : (∫ z, χ n z * (‖z.2‖^γ * P z)) ≤
        (∫ z, (nearCut q m z * (binaryDensity g z * cap (binaryDensity u z/binaryDensity g z)) +
          (1 - nearCut q m z) * binaryDensity u z) * (χ n z * gainL γ φ z))/4 +
          C₀*(4*(D₀*B)^2) * ∫ z, size z^q*denseQ q u g z := by
      have a₁ : ContDiff ℝ ∞ fun z => χ n z * nearCut q m z := (x₁ n).mul (nearCut_smooth q m)
      have a₂ : ContDiff ℝ ∞ fun z => χ n z * (1 - nearCut q m z) := (x₁ n).mul (contDiff_const.sub (nearCut_smooth q m))
      obtain ⟨i₁,e₁⟩ := chain_cut (γ := γ) cap_smooth (by linarith) hcd hclip (cap_eq (by norm_num)) hM hφs hu hD a₁
        (x₂ n).mul_right ((tsupport_mul_subset_left (f := χ n) (g := nearCut q m)).trans (x₃ n))
        (radial_compl (x₆ n) (nearCut_radial q m))
      obtain ⟨i₂,e₂⟩ := chain_cut (γ := γ) (h := fun p => p) (L := 1) contDiff_id zero_le_one (fun p => by simp)
        (fun p q => by simp) rfl hM hφs hu hD a₂
        (x₂ n).mul_right ((tsupport_mul_subset_left (f := χ n) (g := fun z => 1 - nearCut q m z)).trans (x₃ n))
        (fun c k l hc => by simp only [x₆ n c k l hc,nearCut_radial q m c k l hc])
      have iχP : Integrable (fun z => χ n z * (‖z.2‖^γ * P z)) := pair_bounded_int iP (x₁ n).continuous.measurable
        (C := 1) fun z => abs_le.mpr ⟨by linarith [(x₄ n z).1],(x₄ n z).2⟩
      have hle : ∀ᵐ z : Pair, χ n z * (‖z.2‖^γ * P z) ≤
          (χ n z * nearCut q m z * (‖z.2‖^γ * -(deriv cap (binaryDensity u z/binaryDensity g z) *
            inner ℝ (selected u z - binaryDensity u z • testL φ z) (testL φ z))) +
          χ n z * (1 - nearCut q m z) * (‖z.2‖^γ * -(deriv (fun p => p) (binaryDensity u z/binaryDensity g z) *
            inner ℝ (selected u z - binaryDensity u z • testL φ z) (testL φ z)))) +
          C₀*(4*(D₀*B)^2) * (size z^q*denseQ q u g z) := by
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
        have hθ := nearCut_mem q m z
        have hkg : 0 ≤ ‖z.2‖^γ := Real.rpow_nonneg (norm_nonneg _) _
        have hs0 : 0 ≤ size z^q := pow_nonneg (by linarith [size_one z]) _
        have hdn₀ : 0 ≤ size z^q*denseQ q u g z := mul_nonneg hs0 (denseQ_bounds hu.2.1 hgp z).1
        have b₃ : nearCut q m z * (‖z.2‖^γ * (C₀ * ‖testL φ z‖^2 * max (binaryDensity u z - 8*binaryDensity g z) 0)) ≤
            C₀*(4*(D₀*B)^2) * (size z^q*denseQ q u g z) := by
          have hmx := le_max_right (binaryDensity u z - 8*binaryDensity g z) 0
          by_cases h1 : room q z < 1
          · have hk1 := room_small h1
            have hde : denseQ q u g z = max (binaryDensity u z - 8*binaryDensity g z) 0 := if_pos h1
            rw [hde]
            have c₁ := pow_le_pow_left₀ (norm_nonneg _) (hrise φ B hφ z).1 2
            have c₂ : ‖z.2‖^γ * ‖testL φ z‖^2 ≤ 4*(D₀*B)^2*size z^q := by
              have c₃ : ‖z.2‖^γ * ‖z.2‖^4 ≤ 1 := by
                have : ‖z.2‖^γ * ‖z.2‖^4 = ‖z.2‖^(γ+4) := by rw [Real.rpow_add hpos,← Real.rpow_natCast _ 4]; norm_num
                rw [this]
                exact Real.rpow_le_one hpos.le hk1.le (by linarith)
              have c₄ := (size_split z κ).1
              calc ‖z.2‖^γ * ‖testL φ z‖^2 ≤ ‖z.2‖^γ * (2*(D₀*B*size z^κ)*(‖z.2‖ * min ‖z.2‖ 1))^2 :=
                    mul_le_mul_of_nonneg_left c₁ hkg
                _ = 4*(D₀*B)^2*(size z^κ)^2*(‖z.2‖^γ * ‖z.2‖^4) := by rw [min_eq_left hk1.le]; ring
                _ ≤ 4*(D₀*B)^2*(size z^κ)^2*1 := mul_le_mul_of_nonneg_left c₃ (by positivity)
                _ ≤ 4*(D₀*B)^2*size z^q*1 := by gcongr
                _ = _ := mul_one _
            have c₄ := mul_le_mul_of_nonneg_right c₂ (mul_nonneg hC₀ hmx)
            have c₅ : 0 ≤ ‖z.2‖^γ * (C₀ * ‖testL φ z‖^2 * max (binaryDensity u z - 8*binaryDensity g z) 0) := by positivity
            have c₆ := mul_le_of_le_one_left c₅ hθ.2
            linarith
          · rw [nearCut_out m h1,zero_mul]
            exact mul_nonneg (by positivity) hdn₀
        have hdn : 0 ≤ C₀*(4*(D₀*B)^2) * (size z^q*denseQ q u g z) := mul_nonneg (by positivity) hdn₀
        have b₄ := mul_le_mul_of_nonneg_left b₁ (mul_nonneg (mul_nonneg hχ.1 hθ.1) hkg)
        have b₅ := mul_le_mul_of_nonneg_left b₂ (mul_nonneg (mul_nonneg hχ.1 (sub_nonneg.mpr hθ.2)) hkg)
        have b₆ := mul_le_mul_of_nonneg_left b₃ hχ.1
        have b₇ := mul_le_of_le_one_left hdn hχ.2
        have hid : deriv (fun p : ℝ => p) (binaryDensity u z/binaryDensity g z) = 1 := deriv_id _
        rw [hid]
        change χ n z * (‖z.2‖^γ * P z) ≤ _
        change χ n z * nearCut q m z * ‖z.2‖^γ * P z ≤ _ at b₄
        linarith
      have h₁ := integral_mono_ae iχP ((i₁.add i₂).add (hN.const_mul (C₀*(4*(D₀*B)^2)))) hle
      have h₂ := integral_add (i₁.add i₂) (hN.const_mul (C₀*(4*(D₀*B)^2)))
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
      have hins : Measurable (nearCut q m) := (nearCut_smooth q m).continuous.measurable
      have bI (z) : |nearCut q m z * (χ n z * gainL γ φ z)| ≤ B := by
        rw [abs_mul,abs_of_nonneg (nearCut_mem q m z).1]
        exact (mul_le_of_le_one_left (abs_nonneg _) (nearCut_mem q m z).2).trans (hB z)
      have bO (z) : |(1 - nearCut q m z) * (χ n z * gainL γ φ z)| ≤ B := by
        rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (nearCut_mem q m z).2)]
        exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [(nearCut_mem q m z).1])).trans (hB z)
      have hχgm : Measurable fun z => χ n z * gainL γ φ z := (x₁ n).continuous.measurable.mul hgm
      have j₁ : Integrable fun z => nearCut q m z * (χ n z * gainL γ φ z) *
          (binaryDensity g z * cap (binaryDensity u z/binaryDensity g z)) := pair_bounded_int hci (hins.mul hχgm) bI
      have j₂ : Integrable fun z => (1 - nearCut q m z) * (χ n z * gainL γ φ z) * binaryDensity u z :=
        pair_bounded_int hF ((measurable_const.sub hins).mul hχgm) bO
      have k₁ : (∫ z, χ n z * nearCut q m z * (binaryDensity g z * cap (binaryDensity u z/binaryDensity g z) * gainL γ φ z)) =
          ∫ z, nearCut q m z * (χ n z * gainL γ φ z) * (binaryDensity g z * cap (binaryDensity u z/binaryDensity g z)) :=
        integral_congr_ae (ae_of_all _ fun z => by ring)
      have k₂ : (∫ z, χ n z * (1 - nearCut q m z) * (binaryDensity g z * (binaryDensity u z/binaryDensity g z) * gainL γ φ z)) =
          ∫ z, (1 - nearCut q m z) * (χ n z * gainL γ φ z) * binaryDensity u z := by
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        have := (hGp z).ne'
        simp only
        field_simp
      have k₃ : (∫ z, (nearCut q m z * (binaryDensity g z * cap (binaryDensity u z/binaryDensity g z)) +
          (1 - nearCut q m z) * binaryDensity u z) * (χ n z * gainL γ φ z)) =
          (∫ z, nearCut q m z * (χ n z * gainL γ φ z) * (binaryDensity g z * cap (binaryDensity u z/binaryDensity g z))) +
          ∫ z, (1 - nearCut q m z) * (χ n z * gainL γ φ z) * binaryDensity u z := by
        rw [← integral_add j₁ j₂]
        exact integral_congr_ae (ae_of_all _ fun z => by ring)
      rw [k₁] at e₁
      rw [k₂] at e₂
      rw [k₃]
      linarith
    obtain ⟨B,hB⟩ := hχg n
    have hlim : Tendsto (fun m => ∫ z, (nearCut q m z * (binaryDensity g z * cap (binaryDensity u z/binaryDensity g z)) +
          (1 - nearCut q m z) * binaryDensity u z) * (χ n z * gainL γ φ z)) atTop
        (𝓝 (∫ z, χ n z * (keptQ q u g z * gainL γ φ z))) := by
      refine tendsto_integral_of_dominated_convergence (fun z => B * binaryDensity u z) (fun m => ?_)
        (hF.const_mul B) (fun m => ae_of_all _ fun z => ?_) (ae_of_all _ fun z => ?_)
      · exact ((((nearCut_smooth q m).continuous.measurable.mul (hGc.measurable.mul
          (cap_smooth.continuous.measurable.comp (hFm.div hGc.measurable)))).add
          ((measurable_const.sub (nearCut_smooth q m).continuous.measurable).mul hFm)).mul
          ((x₁ n).continuous.measurable.mul hgm)).aestronglyMeasurable
      · obtain ⟨c₁,c₂,_⟩ := cap_bounds (div_nonneg (binary_nn hu z) (hGp z).le)
        obtain ⟨t₁,t₂⟩ := nearCut_mem q m z
        have hFn := binary_nn hu z
        have c₃ : binaryDensity g z * cap (binaryDensity u z/binaryDensity g z) ≤ binaryDensity u z := by
          refine (mul_le_mul_of_nonneg_left c₂ (hGp z).le).trans (le_of_eq ?_)
          have := (hGp z).ne'
          field_simp
        have c₄ : 0 ≤ binaryDensity g z * cap (binaryDensity u z/binaryDensity g z) := mul_nonneg (hGp z).le c₁
        have c₅ : 0 ≤ nearCut q m z * (binaryDensity g z * cap (binaryDensity u z/binaryDensity g z)) +
            (1 - nearCut q m z) * binaryDensity u z := add_nonneg (mul_nonneg t₁ c₄) (mul_nonneg (sub_nonneg.mpr t₂) hFn)
        have c₆ : nearCut q m z * (binaryDensity g z * cap (binaryDensity u z/binaryDensity g z)) +
            (1 - nearCut q m z) * binaryDensity u z ≤ binaryDensity u z := by
          have := mul_le_mul_of_nonneg_left c₃ t₁
          linarith
        rw [norm_mul,Real.norm_of_nonneg c₅,Real.norm_eq_abs,mul_comm]
        exact mul_le_mul (hB z) c₆ c₅ ((abs_nonneg _).trans (hB z))
      · have h₁ := ((((nearCut_limit q z).mul_const (binaryDensity g z * cap (binaryDensity u z/binaryDensity g z))).add
          (((nearCut_limit q z).const_sub 1).mul_const (binaryDensity u z))).mul_const (χ n z * gainL γ φ z))
        refine h₁.trans (le_of_eq ?_)
        congr 1
        unfold keptQ
        split_ifs <;> ring
    exact ge_of_tendsto' ((hlim.div_const 4).add_const _) step
  have lim₁ : Tendsto (fun n => ∫ z, χ n z * (‖z.2‖^γ * P z)) atTop (𝓝 (∫ z : Pair, ‖z.2‖^γ * P z)) :=
    integral_radial_limit iP x₁ x₄ x₅
  have ikg : Integrable (fun z => keptQ q u g z * gainL γ φ z) := by
    refine (hk.const_mul Q).mono' (hkm.mul hgm).aestronglyMeasurable (pair_norm_pos.mono fun z hz => ?_)
    have h₁ := (keptQ_bounds (q := q) hu.2.1 hgp z).1
    rw [norm_mul,Real.norm_of_nonneg h₁,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (hgain φ hφ γ z hz) h₁).trans (le_of_eq (by ring))
  have lim₂ := integral_radial_limit ikg x₁ x₄ x₅
  have := le_of_tendsto_of_tendsto' lim₁ ((lim₂.div_const 4).add_const _) cut
  linarith

end Grow

end Kinetic
end
