module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.WeakEntropyLower
public import Kinetic.Pinsker

@[expose] public section
noncomputable section
open MeasureTheory Filter Set InformationTheory
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic

namespace Weak

variable {M : ℝ} {κ : ℕ → ℝ} {g : ℕ → Density} {h : Density}

theorem scaled_kl {a q : ℝ} (hq : 0 < q) (ha : 0 ≤ a) :
    q * klFun (a/q) = a * Real.log a - a * Real.log q + q - a := by
  rcases ha.eq_or_lt with rfl|ha
  · simp [klFun]
  · rw [klFun,Real.log_div ha.ne' hq.ne']
    field_simp

/-- The defect of convexity at the midpoint controls the square of the distance. -/
theorem midpoint_gap {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a-b)^2 ≤ 16/3 * (a+b) * (a * Real.log a + b * Real.log b -
      2 * ((a+b)/2 * Real.log ((a+b)/2))) ∧
    0 ≤ a * Real.log a + b * Real.log b - 2 * ((a+b)/2 * Real.log ((a+b)/2)) := by
  rcases (add_nonneg ha hb).eq_or_lt with h|h
  · have h₁ : a = 0 := by linarith
    have h₂ : b = 0 := by linarith
    simp [h₁,h₂]
  set q := (a+b)/2 with hqd
  have hq : 0 < q := by positivity
  have h₁ := pk_point ha hq.le (fun h0 => absurd h0 hq.ne')
  have h₂ := scaled_kl hq ha
  have h₃ := scaled_kl hq hb
  have k₁ : 0 ≤ q * klFun (a/q) := mul_nonneg hq.le (klFun_nonneg (by positivity))
  have k₂ : 0 ≤ q * klFun (b/q) := mul_nonneg hq.le (klFun_nonneg (by positivity))
  have hs : a * Real.log a + b * Real.log b - 2 * (q * Real.log q) =
      q * klFun (a/q) + q * klFun (b/q) := by
    rw [h₂,h₃]
    have : a + b = 2*q := by rw [hqd]; ring
    linear_combination (Real.log q + 1) * this
  rw [hs]
  refine ⟨?_,add_nonneg k₁ k₂⟩
  have e : (a-b)^2 = 4 * (a-q)^2 := by rw [hqd]; ring
  rw [e]
  have h₄ : a + 2*q ≤ 2*(a+b) := by rw [hqd]; linarith
  have h₅ : 2/3 * (a+2*q) * (q * klFun (a/q)) ≤ 2/3 * (2*(a+b)) * (q * klFun (a/q)) := by gcongr
  have h₆ : 0 ≤ (a+b) * (q * klFun (b/q)) := mul_nonneg h.le k₂
  nlinarith

theorem abs_le_gap {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {η : ℝ} (hη : 0 < η) :
    |a-b| ≤ η * (a+b) + 4/(3*η) * (a * Real.log a + b * Real.log b -
      2 * ((a+b)/2 * Real.log ((a+b)/2))) := by
  obtain ⟨h₁,h₂⟩ := midpoint_gap ha hb
  set D := a * Real.log a + b * Real.log b - 2 * ((a+b)/2 * Real.log ((a+b)/2))
  have hab : 0 ≤ a+b := by positivity
  apply abs_le_of_sq_le_sq _ (by positivity)
  refine h₁.trans ?_
  have : 16/3 * (a+b) * D = 4 * (η*(a+b)) * (4/(3*η)*D) := by field_simp; ring
  rw [this]
  nlinarith [sq_nonneg (η*(a+b) - 4/(3*η)*D)]

/-- The mean of two densities. -/
def middle (f g : Density) (v : Vel) : ℝ := (f v + g v)/2

theorem middle_tame {f g : Density} (hf : Tame M κ f) (hg : Tame M κ g) : Tame M κ (middle f g) := by
  have hm := hf.adm
  have hn := hg.adm
  have i₁ : Integrable (middle f g) := (hm.2.2.1.add hn.2.2.1).div_const 2
  have i₂ : Integrable (fun v => ‖v‖^2 * middle f g v) := by
    refine ((hm.2.2.2.add hn.2.2.2).div_const 2).congr (ae_of_all _ fun v => ?_)
    simp only [Pi.add_apply,middle]
    ring
  have ha : Admissible (middle f g) :=
    ⟨(hm.1.add hn.1).div_const 2,fun v => by unfold middle; linarith [hm.2.1 v,hn.2.1 v],i₁,i₂⟩
  refine ⟨ha,?_,fun K => ?_⟩
  · have e₁ : mass (middle f g) = (mass f + mass g)/2 := by
      unfold mass middle
      rw [integral_div,integral_add hm.2.2.1 hn.2.2.1]
    have e₂ : energy (middle f g) = (energy f + energy g)/2 := by
      unfold energy
      rw [← integral_add hm.2.2.2 hn.2.2.2,← integral_div]
      refine integral_congr_ae (ae_of_all _ fun v => ?_)
      simp only [middle]
      ring
    rw [e₁,e₂]
    linarith [hf.bound,hg.bound]
  · have hK : (0:ℝ) ≤ K := Nat.cast_nonneg K
    refine (integral_mono (excess_int ha hK)
      (((excess_int hm hK).add (excess_int hn hK)).div_const 2) fun v => ?_).trans ?_
    · simp only [Pi.add_apply]
      refine max_le ?_ (by linarith [excess_nn K f v,excess_nn K g v])
      unfold middle
      linarith [le_excess K f v,le_excess K g v]
    · simp only [Pi.add_apply]
      rw [integral_div,integral_add (excess_int hm hK) (excess_int hn hK)]
      linarith [hf.high K,hg.high K]

theorem middle_entropy {f g : Density} (hf : Admissible f) (hg : Admissible g)
    (hfe : EntropyFinite f) (hge : EntropyFinite g) (hm : Admissible (middle f g)) :
    EntropyFinite (middle f g) := by
  have hi : Integrable (shiftedEntropy (middle f g)) := by
    have i₁ := (entropy_shift_integrable hf).mpr hfe
    have i₂ := (entropy_shift_integrable hg).mpr hge
    refine ((i₁.add i₂).div_const 2).mono' (shiftedEntropy_measurable hm.1).aestronglyMeasurable
      (ae_of_all _ fun v => ?_)
    rw [Real.norm_of_nonneg (shiftedEntropy_nonneg hm.2.1 v)]
    have := (midpoint_gap (hf.2.1 v) (hg.2.1 v)).2
    simp only [Pi.add_apply,shiftedEntropy,middle]
    linarith
  exact (entropy_shift_integrable hm).mp hi

/-- The lower bound of the entropy in the limit, in the form for real sequences. -/
theorem entropy_eventually (hκ : Tendsto κ atTop (𝓝 0)) (hg : ∀ n, Tame M κ (g n))
    (hh : Tame M κ h) (hw : WeakL1 g h) (hi : ∀ n, EntropyFinite (g n)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, entropy h - ε ≤ entropy (g n) := by
  by_contra hn
  rw [not_eventually] at hn
  obtain ⟨p,hp,hl⟩ := extraction_of_frequently_atTop hn
  have := (entropy_lower hκ (fun n => hg (p n)) hh (hw.comp hp) (fun n => hi (p n))
    (C := entropy h - ε) fun n => (not_le.mp (hl n)).le).2
  linarith

/-- Weak convergence with convergence of the entropy is strong. -/
theorem strong_of_entropy (hκ : Tendsto κ atTop (𝓝 0)) (hg : ∀ n, Tame M κ (g n))
    (hh : Tame M κ h) (hw : WeakL1 g h) (hi : ∀ n, EntropyFinite (g n)) (hfin : EntropyFinite h)
    (hu : ∀ ε > 0, ∀ᶠ n in atTop, entropy (g n) ≤ entropy h + ε) :
    Tendsto (fun n => ∫ v, |g n v - h v|) atTop (𝓝 0) := by
  have hM := hh.nn
  let q (n : ℕ) := middle (g n) h
  have hq (n) : Tame M κ (q n) := middle_tame (hg n) hh
  have hqi (n) : EntropyFinite (q n) := middle_entropy (hg n).adm hh.adm (hi n) hfin (hq n).adm
  have hqw : WeakL1 q h := by
    rintro φ hm ⟨C,hb⟩
    have ht := ((hw φ hm ⟨C,hb⟩).add_const (∫ v, φ v * h v)).div_const 2
    have e : ((∫ v, φ v * h v) + ∫ v, φ v * h v)/2 = ∫ v, φ v * h v := by ring
    rw [e] at ht
    refine ht.congr fun n => ?_
    rw [← integral_add (bounded_int (hg n).adm.2.2.1 hm hb) (bounded_int hh.adm.2.2.1 hm hb),
      ← integral_div]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    simp only [q,middle]
    ring
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η := ε/(4*(2*M+1))
  have hη : 0 < η := by positivity
  let ζ := ε * η / 16
  have hζ : 0 < ζ := by positivity
  filter_upwards [hu ζ hζ,entropy_eventually hκ hq hh hqw hqi hζ] with n h₁ h₂
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun v => abs_nonneg _)]
  have i₀ : Integrable (fun v => g n v + h v) := (hg n).adm.2.2.1.add hh.adm.2.2.1
  have i₁ : Integrable (fun v => g n v * Real.log (g n v) + h v * Real.log (h v)) :=
    Integrable.add (hi n) hfin
  have i₂ : Integrable (fun v => 2 * (q n v * Real.log (q n v))) := Integrable.const_mul (hqi n) 2
  have hle := integral_mono ((hg n).adm.2.2.1.sub hh.adm.2.2.1).abs
    ((i₀.const_mul η).add ((i₁.sub i₂).const_mul (4/(3*η))))
    fun v => abs_le_gap ((hg n).adm.2.1 v) (hh.adm.2.1 v) hη
  refine hle.trans_lt ?_
  have e₁ : (∫ v, η * (g n v + h v) + 4/(3*η) * (g n v * Real.log (g n v) + h v * Real.log (h v)
      - 2 * (q n v * Real.log (q n v)))) = η * (mass (g n) + mass h) +
        4/(3*η) * (entropy (g n) + entropy h - 2 * entropy (q n)) := by
    have a₁ := integral_add (i₀.const_mul η) ((i₁.sub i₂).const_mul (4/(3*η)))
    have a₂ := integral_sub i₁ i₂
    have a₃ : (∫ v, g n v * Real.log (g n v) + h v * Real.log (h v)) = entropy (g n) + entropy h :=
      integral_add (hi n) hfin
    have a₄ : (∫ v, g n v + h v) = mass (g n) + mass h :=
      integral_add (hg n).adm.2.2.1 hh.adm.2.2.1
    have a₅ : (∫ v, 2 * (q n v * Real.log (q n v))) = 2 * entropy (q n) := integral_const_mul _ _
    refine a₁.trans ?_
    rw [integral_const_mul,integral_const_mul,a₄]
    simp only [Pi.sub_apply]
    rw [a₂,a₃,a₅]
  refine (le_of_eq e₁).trans_lt ?_
  have m₁ := (hg n).mass_le
  have m₂ := hh.mass_le
  have b₁ : η * (mass (g n) + mass h) ≤ ε/4 := by
    calc η * (mass (g n) + mass h) ≤ η * (2*M+1) :=
          mul_le_mul_of_nonneg_left (by linarith) hη.le
      _ = ε/4 := by unfold η; field_simp
  have b₂ : 4/(3*η) * (entropy (g n) + entropy h - 2 * entropy (q n)) ≤ 4/(3*η) * (3*ζ) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have b₃ : 4/(3*η) * (3*ζ) = ε/4 := by unfold ζ; field_simp; norm_num
  linarith

end Weak

end Kinetic
end
