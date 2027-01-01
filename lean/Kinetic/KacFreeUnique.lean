module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacFreeMomentum

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac.Free
open Weak
open Hard (forth back forth_meas forth_nn jump_measurable jump_four hard_meas)

variable {γ A : ℝ} {b : ℝ → ℝ} {f₀ : Density} {f g : Path} {φ : Density}

/-- The equation tested with a bounded measurable function. -/
theorem path_test (h : Ample γ b A) (h0 : ProbState f₀) (hf : conservative (power γ b) f₀ f)
    (hφ : Measurable φ) {c : ℝ} (hc : ∀ v, |φ v| ≤ c) {t : ℝ} (ht : 0 ≤ t) :
    (∫ v, φ v * f t v) - (∫ v, φ v * f₀ v) = ∫ s in Ioc 0 t, (∫ z, forth γ b (f s) z * jump φ z ∂collisionLaw) / 2 ∧
    Integrable (fun s => (∫ z, forth γ b (f s) z * jump φ z ∂collisionLaw) / 2) (volume.restrict (Ioc 0 t)) := by
  let M := 1 + energy f₀
  obtain ⟨hd,hfm,hst,heq⟩ := hf
  have hs (t : ℝ) (ht : t ≥ 0) : Admissible (f t) ∧ mass (f t) + energy (f t) ≤ M := by
    obtain ⟨a₁,a₂,a₃,_⟩ := hst t ht
    exact ⟨a₁,by rw [a₂]; linarith⟩
  have hj := hard_path h hfm hs t
  have hjs : Integrable (fun p : ℝ × Vel => φ p.2 * hardQ (power γ b) (f p.1) p.2) ((volume.restrict (Ioc 0 t)).prod volume) :=
    hj.bdd_mul (c := c) (hφ.comp measurable_snd).aestronglyMeasurable (ae_of_all _ fun p => hc _)
  have he : (fun s => ∫ v, φ v * hardQ (power γ b) (f s) v) =ᵐ[volume.restrict (Ioc 0 t)]
      fun s => (∫ z, forth γ b (f s) z * jump φ z ∂collisionLaw) / 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs'
    exact (hard_test h (hs s hs'.1.le).1 hφ hc).2
  refine ⟨?_,hjs.integral_prod_left.congr he⟩
  have hz : (∫ v, φ v * f₀ v) = ∫ v, φ v * f 0 v :=
    integral_congr_ae (hd.mono fun v hv => by simp only [hv])
  rw [hz,← integral_sub (bounded_int (hs t ht).1.2.2.1 hφ hc) (bounded_int (hs 0 le_rfl).1.2.2.1 hφ hc),
    ← integral_congr_ae he,integral_integral_swap (f := fun s v => φ v * hardQ (power γ b) (f s) v) hjs]
  refine integral_congr_ae ?_
  filter_upwards [heq t ht] with v hv
  simp only [integral_const_mul]
  rw [← hv.2]
  ring

/-- The mean of the rate over the directions, for a weight of the pair. -/
theorem rate_weight (h : Ample 0 b A) {w : Pair → ℝ} (hw : Measurable w) (h0 : ∀ p, 0 ≤ w p) :
    (∫⁻ z, ENNReal.ofReal (rateAt (power 0 b) z * w z.1) ∂collisionLaw) ≤ ENNReal.ofReal A * ∫⁻ p : Pair, ENNReal.ofReal (w p) := by
  let := sphere_prob
  have hm : Measurable (fun z : Collision => ENNReal.ofReal (rateAt (power 0 b) z * w z.1)) :=
    ((rate_meas h.meas).mul (hw.comp measurable_fst)).ennreal_ofReal
  rw [collisionLaw,lintegral_prod _ hm.aemeasurable,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [pair_norm_pos] with p hp
  have e (σ : Direction) : ENNReal.ofReal (rateAt (power 0 b) (p,σ) * w p) =
      ENNReal.ofReal (w p) * ENNReal.ofReal (max 0 (b (angle p.2 σ))) := by
    rw [← ENNReal.ofReal_mul (h0 p)]
    congr 1
    change ‖p.2‖^(0:ℝ) * max 0 (b (angle p.2 σ)) * w p = _
    rw [Real.rpow_zero]
    ring
  simp only [e]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,mul_comm]
  exact mul_le_mul_left (h.total p.2 (norm_pos_iff.mp hp)) _

theorem pair_gap {g h : Density} (hg : Admissible g) (hh : Admissible h) (mg : mass g = 1) (mh : mass h = 1) :
    Integrable (fun p => |binaryDensity g p - binaryDensity h p|) ∧
    (∫ p, |binaryDensity g p - binaryDensity h p|) ≤ 2 * ∫ v, |g v - h v| := by
  have hi : Integrable (fun p => |binaryDensity g p - binaryDensity h p|) :=
    ((binary_integrable hg.2.2.1).sub (binary_integrable hh.2.2.1)).abs
  refine ⟨hi,?_⟩
  have h₁ : (∫ p, |binaryDensity g p - binaryDensity h p|) = ∫ p : Pair, |g p.1 * g p.2 - h p.1 * h p.2| :=
    coordinate_volume.integral_comp' (fun p : Pair => |g p.1 * g p.2 - h p.1 * h p.2|)
  have hd : Integrable (fun v => |g v - h v|) := (hg.2.2.1.sub hh.2.2.1).abs
  have i₁ : Integrable (fun p : Pair => |g p.1 - h p.1| * g p.2) := hd.mul_prod hg.2.2.1
  have i₂ : Integrable (fun p : Pair => h p.1 * |g p.2 - h p.2|) := hh.2.2.1.mul_prod hd
  rw [h₁]
  calc _ ≤ ∫ p : Pair, (|g p.1 - h p.1| * g p.2 + h p.1 * |g p.2 - h p.2|) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (i₁.add i₂) (ae_of_all _ fun p => ?_)
        change |g p.1 * g p.2 - h p.1 * h p.2| ≤ |g p.1 - h p.1| * g p.2 + h p.1 * |g p.2 - h p.2|
        have e : g p.1 * g p.2 - h p.1 * h p.2 = (g p.1 - h p.1) * g p.2 + h p.1 * (g p.2 - h p.2) := by ring
        rw [e]
        refine (abs_add_le _ _).trans (le_of_eq ?_)
        rw [abs_mul,abs_mul,abs_of_nonneg (hg.2.1 _),abs_of_nonneg (hh.2.1 _)]
    _ = (∫ v, |g v - h v|) * mass g + mass h * ∫ v, |g v - h v| := by
        have e₁ : (∫ p : Pair, |g p.1 - h p.1| * g p.2) = (∫ v, |g v - h v|) * mass g :=
          integral_prod_mul (fun v => |g v - h v|) g
        have e₂ : (∫ p : Pair, h p.1 * |g p.2 - h p.2|) = mass h * ∫ v, |g v - h v| :=
          integral_prod_mul h (fun v => |g v - h v|)
        rw [integral_add i₁ i₂,e₁,e₂]
    _ = _ := by rw [mg,mh]; ring

/-- The tested collision operator for Maxwell molecules is Lipschitz. -/
theorem flat_gap (h : Ample 0 b A) {g h' : Density} (hg : Admissible g) (hh : Admissible h') (mg : mass g = 1)
    (mh : mass h' = 1) (hφ : Measurable φ) (hc : ∀ v, |φ v| ≤ 1) :
    |(∫ z, forth 0 b g z * jump φ z ∂collisionLaw) / 2 - (∫ z, forth 0 b h' z * jump φ z ∂collisionLaw) / 2| ≤
      4*A * ∫ v, |g v - h' v| := by
  have i₁ := (pairing_half h hg hφ hc).1
  have i₂ := (pairing_half h hh hφ hc).1
  let w (p : Pair) := |binaryDensity g p - binaryDensity h' p|
  have hw : Measurable w := ((binary_measurable hg.1).sub (binary_measurable hh.1)).abs
  obtain ⟨j₁,j₂⟩ := pair_gap hg hh mg mh
  let W (z : Collision) := rateAt (power 0 b) z * w z.1
  have hWm : Measurable W := (rate_meas h.meas).mul (hw.comp measurable_fst)
  have hW0 (z) : 0 ≤ W z := mul_nonneg (rate_nonneg _ _ _) (abs_nonneg _)
  have hle : (∫⁻ z, ENNReal.ofReal (W z) ∂collisionLaw) ≤ ENNReal.ofReal (A * (2 * ∫ v, |g v - h' v|)) := by
    refine (rate_weight h hw (fun _ => abs_nonneg _)).trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal j₁ (ae_of_all _ fun _ => abs_nonneg _),← ENNReal.ofReal_mul h.nn]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left j₂ h.nn)
  have hWi : Integrable W collisionLaw := by
    refine ⟨hWm.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hW0)]
    exact hle.trans_lt ENNReal.ofReal_lt_top
  have hWt : (∫ z, W z ∂collisionLaw) ≤ A * (2 * ∫ v, |g v - h' v|) := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hW0) hWm.aestronglyMeasurable]
    have hnn : 0 ≤ A * (2 * ∫ v, |g v - h' v|) :=
      mul_nonneg h.nn (mul_nonneg (by norm_num) (integral_nonneg fun _ => abs_nonneg _))
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans (ENNReal.toReal_ofReal hnn).le
  rw [← sub_div,← integral_sub i₁ i₂]
  have hb : |∫ z, (forth 0 b g z * jump φ z - forth 0 b h' z * jump φ z) ∂collisionLaw| ≤ ∫ z, 4 * W z ∂collisionLaw := by
    refine norm_integral_le_of_norm_le (f := fun z => forth 0 b g z * jump φ z - forth 0 b h' z * jump φ z)
      (hWi.const_mul 4) (ae_of_all _ fun z => ?_)
    have e : forth 0 b g z * jump φ z - forth 0 b h' z * jump φ z =
        rateAt (power 0 b) z * (binaryDensity g z.1 - binaryDensity h' z.1) * jump φ z := by
      change rateAt (power 0 b) z * binaryDensity g z.1 * jump φ z - rateAt (power 0 b) z * binaryDensity h' z.1 * jump φ z = _
      ring
    rw [e,norm_mul,norm_mul,Real.norm_of_nonneg (rate_nonneg _ _ _)]
    have hj := jump_four hc z
    rw [mul_one] at hj
    calc _ ≤ rateAt (power 0 b) z * |binaryDensity g z.1 - binaryDensity h' z.1| * 4 :=
          mul_le_mul_of_nonneg_left hj (hW0 z)
      _ = _ := by change _ = 4 * (rateAt (power 0 b) z * |binaryDensity g z.1 - binaryDensity h' z.1|); ring
  rw [integral_const_mul] at hb
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith

/-- For Maxwell molecules the conservative solution is unique. -/
theorem unique_flat (h : Ample 0 b A) (h0 : ProbState f₀) (hf : conservative (power 0 b) f₀ f)
    (hg : conservative (power 0 b) f₀ g) : ∀ t ≥ 0, f t =ᵐ[volume] g t := by
  let u (t : ℝ) := ∫ v, |f t v - g t v|
  let L := 4*A
  have hL : 0 ≤ L := by have := h.nn; positivity
  have hsf (t : ℝ) (ht : t ≥ 0) := hf.2.2.1 t ht
  have hsg (t : ℝ) (ht : t ≥ 0) := hg.2.2.1 t ht
  have hu0 (t) : 0 ≤ u t := integral_nonneg fun _ => abs_nonneg _
  have hu2 (t : ℝ) (ht : t ≥ 0) : u t ≤ 2 := by
    obtain ⟨a₁,a₂,_⟩ := hsf t ht
    obtain ⟨b₁,b₂,_⟩ := hsg t ht
    calc u t ≤ ∫ v, (f t v + g t v) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (a₁.2.2.1.add b₁.2.2.1) (ae_of_all _ fun v => ?_)
          exact (abs_sub _ _).trans (by rw [abs_of_nonneg (a₁.2.1 v),abs_of_nonneg (b₁.2.1 v)])
      _ = mass (f t) + mass (g t) := integral_add a₁.2.2.1 b₁.2.2.1
      _ = 2 := by rw [a₂,b₂]; norm_num
  have hum : Measurable u := by
    have : Measurable (fun p : ℝ × Vel => |f p.1 p.2 - g p.1 p.2|) := (hf.2.1.sub hg.2.1).abs
    exact (this.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  have hui (t : ℝ) : Integrable u (volume.restrict (Ioc 0 t)) := by
    refine (integrable_const (2:ℝ)).mono' hum.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Real.norm_of_nonneg (hu0 s)]
    exact hu2 s hs.1.le
  have hstep (t : ℝ) (ht : 0 ≤ t) : u t ≤ ∫ s in Ioc 0 t, L * u s := by
    let φ (v : Vel) : ℝ := if g t v ≤ f t v then 1 else -1
    have hφ : Measurable φ := Measurable.ite (measurableSet_le (hsg t ht).1.1 (hsf t ht).1.1) measurable_const measurable_const
    have h1 (v) : |φ v| ≤ 1 := by unfold φ; split_ifs <;> simp
    obtain ⟨a₁,a₂⟩ := path_test h h0 hf hφ h1 ht
    obtain ⟨b₁,b₂⟩ := path_test h h0 hg hφ h1 ht
    have e₁ : u t = (∫ v, φ v * f t v) - ∫ v, φ v * g t v := by
      rw [← integral_sub (bounded_int (hsf t ht).1.2.2.1 hφ h1) (bounded_int (hsg t ht).1.2.2.1 hφ h1)]
      refine integral_congr_ae (ae_of_all _ fun v => ?_)
      simp only [φ]
      split_ifs with hc
      · rw [abs_of_nonneg (by linarith)]
        ring
      · rw [abs_of_neg (by linarith)]
        ring
    have e₂ : u t = ∫ s in Ioc 0 t, ((∫ z, forth 0 b (f s) z * jump φ z ∂collisionLaw) / 2 -
        (∫ z, forth 0 b (g s) z * jump φ z ∂collisionLaw) / 2) := by
      rw [integral_sub a₂ b₂,← a₁,← b₁,e₁]
      ring
    rw [e₂]
    refine integral_mono_ae (a₂.sub b₂) ((hui t).const_mul L) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have := flat_gap h (hsf s hs.1.le).1 (hsg s hs.1.le).1 (hsf s hs.1.le).2.1 (hsg s hs.1.le).2.1 hφ h1
    exact (le_abs_self _).trans this
  have hiter (n : ℕ) : ∀ t ≥ 0, u t ≤ 2 * ((L*t)^n / n.factorial) := by
    induction n with
    | zero => intro t ht; simpa using hu2 t ht
    | succ n ih =>
      intro t ht
      have hci : IntegrableOn (fun s : ℝ => L * (2 * ((L*s)^n / n.factorial))) (Ioc 0 t) :=
        (by fun_prop : Continuous fun s : ℝ => L * (2 * ((L*s)^n / n.factorial))).integrableOn_Ioc
      refine (hstep t ht).trans ((integral_mono_ae ((hui t).const_mul L) hci ?_).trans (le_of_eq ?_))
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact mul_le_mul_of_nonneg_left (ih s hs.1.le) hL
      · rw [← intervalIntegral.integral_of_le ht]
        have e (s : ℝ) : L * (2 * ((L*s)^n / n.factorial)) = (2 * L^(n+1) / n.factorial) * s^n := by
          rw [mul_pow,pow_succ]
          ring
        simp only [e]
        rw [intervalIntegral.integral_const_mul,integral_pow,Nat.factorial_succ]
        have : ((n.factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
        push_cast
        rw [mul_pow]
        field_simp
        ring
  intro t ht
  have hz : u t = 0 := by
    refine le_antisymm ?_ (hu0 t)
    have hl := (FloorSemiring.tendsto_pow_div_factorial_atTop (L*t)).const_mul 2
    rw [mul_zero] at hl
    exact ge_of_tendsto' hl fun n => hiter n t ht
  have hi : Integrable (fun v => |f t v - g t v|) := ((hsf t ht).1.2.2.1.sub (hsg t ht).1.2.2.1).abs
  have := (integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _) hi).mp hz
  filter_upwards [this] with v hv
  exact sub_eq_zero.mp (abs_eq_zero.mp hv)

/-- Uniqueness of the conservative solution for all kernels of Theorem 1.7. -/
theorem unique_free (hU : UniqueKept) (hh : Kinetic.Hard γ b) (h0 : ProbState f₀)
    (hf : conservative (power γ b) f₀ f) (hg : conservative (power γ b) f₀ g) : ∀ t ≥ 0, f t =ᵐ[volume] g t := by
  obtain ⟨A,hA⟩ := ample_of_hard hh
  rcases hh.1.eq_or_lt with hz|hz
  · subst hz
    exact unique_flat hA h0 hf hg
  · exact hU γ b hz hh f₀ h0 f g (kept_free hA h0 hf) (kept_free hA h0 hg)

end Kinetic.Kac.Free
end
