module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.NoCutTailLarge
public import Kinetic.KacHardDecay
public import Kinetic.Equilibrium

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.NoCut
open Weak Kinetic.Kac Kinetic.Kac.Hard Kinetic.Tail

variable {γ : ℝ} {b : ℝ → ℝ}

/-! ### A state with a small production has nearly the least entropy -/

/-- The energy of a density at large velocities. -/
def farHeat (n : ℕ) (g : Density) : ℝ≥0∞ := ∫⁻ v in {v : Vel | (n:ℝ) ≤ ‖v‖}, ENNReal.ofReal (‖v‖^2 * g v)

/-- Lemma 13.6 as a property of the kernel: small production gives strong convergence to a Maxwellian. -/
def Compacts (γ : ℝ) (b : ℝ → ℝ) : Prop :=
  ∀ (M : ℝ) (κ : ℕ → ℝ), Tendsto κ atTop (𝓝 0) → ∀ g : ℕ → Density, (∀ n, Tame M κ (g n)) → (∀ n, mass (g n) = 1) →
    Tendsto (fun n => productionB (power γ b) (g n)) atTop (𝓝 0) →
    ∃ p : ℕ → ℕ, StrictMono p ∧ ∃ (u : Vel) (θ : ℝ), 0 < θ ∧
      Tendsto (fun n => ∫ v, |g (p n) v - maxwellian 1 u θ v|) atTop (𝓝 0)

/-- The distance with the weight of the energy. -/
def warmGap (g M : Density) : ℝ≥0∞ := ∫⁻ v, ENNReal.ofReal ((1+‖v‖^2) * |g v - M v|)

theorem two_ofReal (x : ℝ) : (2:ℝ≥0∞) * ENNReal.ofReal x = ENNReal.ofReal (2*x) := by
  rw [ENNReal.ofReal_mul zero_le_two,ENNReal.ofReal_ofNat]

theorem far_set (n : ℕ) : MeasurableSet {v : Vel | (n:ℝ) ≤ ‖v‖} := measurableSet_le measurable_const measurable_norm

theorem far_vanish {M : Density} (hM : Admissible M) : Tendsto (fun n : ℕ => farHeat n M) atTop (𝓝 0) := by
  have h := (ENNReal.continuous_ofReal.tendsto 0).comp (outer_vanish hM)
  rw [ENNReal.ofReal_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le) fun n => ?_
  simp only [Function.comp_apply]
  rw [ofReal_integral_eq_lintegral_ofReal (outer_int hM n) (ae_of_all _ fun v => mul_nonneg (outer_nn _ v) (hM.2.1 v)),farHeat,
    ← lintegral_indicator (far_set n)]
  refine lintegral_mono fun v => ?_
  by_cases hv : (n:ℝ) ≤ ‖v‖
  · rw [indicator_of_mem (show v ∈ {v : Vel | (n:ℝ) ≤ ‖v‖} from hv),outer,if_pos hv]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) (hM.2.1 v))
  · rw [indicator_of_notMem (show v ∉ {v : Vel | (n:ℝ) ≤ ‖v‖} from hv)]
    exact bot_le

theorem gap_split {g M : Density} (hg : Admissible g) (hM : Admissible M) {n : ℕ} (hn : 1 ≤ n) :
    warmGap g M ≤ ENNReal.ofReal (1+(n:ℝ)^2) * ENNReal.ofReal (∫ v, |g v - M v|) + (2 * farHeat n g + 2 * farHeat n M) := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hi : Integrable fun v => |g v - M v| := (hg.2.2.1.sub hM.2.2.1).abs
  have m₁ : Measurable fun v => ENNReal.ofReal |g v - M v| := (hg.1.sub hM.1).abs.ennreal_ofReal
  have m₂ {k : Density} (hk : Admissible k) : Measurable ({v : Vel | (n:ℝ) ≤ ‖v‖}.indicator fun v => ENNReal.ofReal (‖v‖^2 * k v)) :=
    (((measurable_norm.pow_const 2).mul hk.1).ennreal_ofReal).indicator (far_set n)
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun v => abs_nonneg _),farHeat,farHeat,← lintegral_indicator (far_set n),
    ← lintegral_indicator (far_set n),← lintegral_const_mul _ m₁,← lintegral_const_mul _ (m₂ hg),← lintegral_const_mul _ (m₂ hM),
    ← lintegral_add_left ((m₂ hg).const_mul _),← lintegral_add_left (m₁.const_mul _)]
  refine lintegral_mono fun v => ?_
  have a := hg.2.1 v
  have b := hM.2.1 v
  by_cases hv : (n:ℝ) ≤ ‖v‖
  · rw [indicator_of_mem (show v ∈ {v : Vel | (n:ℝ) ≤ ‖v‖} from hv),indicator_of_mem (show v ∈ {v : Vel | (n:ℝ) ≤ ‖v‖} from hv)]
    refine le_trans ?_ le_add_self
    rw [← mul_add,← ENNReal.ofReal_add (by positivity) (by positivity),two_ofReal]
    refine ENNReal.ofReal_le_ofReal ?_
    have h₁ : 1 ≤ ‖v‖^2 := by nlinarith
    have h₂ : |g v - M v| ≤ g v + M v := abs_le.mpr ⟨by linarith,by linarith⟩
    calc (1+‖v‖^2) * |g v - M v| ≤ (2*‖v‖^2) * (g v + M v) := mul_le_mul (by linarith) h₂ (abs_nonneg _) (by positivity)
      _ = _ := by ring
  · refine le_trans ?_ le_self_add
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    have := pow_le_pow_left₀ (norm_nonneg v) (not_le.mp hv).le 2
    linarith

/-- Strong convergence and a common tail of the energy give convergence with the weight. -/
theorem gap_limit {g : ℕ → Density} {M : Density} (hg : ∀ n, Admissible (g n)) (hM : Admissible M) {η : ℕ → ℝ}
    (hη : Tendsto η atTop (𝓝 0)) (ht : ∀ n k, farHeat k (g n) ≤ ENNReal.ofReal (η k))
    (hl : Tendsto (fun n => ∫ v, |g n v - M v|) atTop (𝓝 0)) : Tendsto (fun n => warmGap (g n) M) atTop (𝓝 0) := by
  have hη' : Tendsto (fun k => 2 * ENNReal.ofReal (η k) + 2 * farHeat k M) atTop (𝓝 0) := by
    have h₁ := (ENNReal.continuous_ofReal.tendsto 0).comp hη
    rw [ENNReal.ofReal_zero] at h₁
    have h₂ := ENNReal.Tendsto.const_mul h₁ (Or.inr (by norm_num : (2:ℝ≥0∞) ≠ ⊤))
    have h₃ := ENNReal.Tendsto.const_mul (far_vanish hM) (Or.inr (by norm_num : (2:ℝ≥0∞) ≠ ⊤))
    have := h₂.add h₃
    rwa [mul_zero,add_zero] at this
  rw [ENNReal.tendsto_nhds_zero] at hη' ⊢
  intro ε hε
  have h2 : 0 < ε/2 := ENNReal.half_pos hε.ne'
  obtain ⟨k,hk,hk1⟩ := ((hη' (ε/2) h2).and (eventually_ge_atTop 1)).exists
  have h₁ : Tendsto (fun n => ENNReal.ofReal (1+(k:ℝ)^2) * ENNReal.ofReal (∫ v, |g n v - M v|)) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul ((ENNReal.continuous_ofReal.tendsto 0).comp hl) (Or.inr (ENNReal.ofReal_ne_top (r := 1+(k:ℝ)^2)))
    rwa [ENNReal.ofReal_zero,mul_zero] at this
  rw [ENNReal.tendsto_nhds_zero] at h₁
  filter_upwards [h₁ (ε/2) h2] with n hn
  calc warmGap (g n) M ≤ _ := gap_split (hg n) hM hk1
    _ ≤ ε/2 + (2 * ENNReal.ofReal (η k) + 2 * farHeat k M) := by
        gcongr
        exact ht n k
    _ ≤ ε/2 + ε/2 := by gcongr
    _ = ε := ENNReal.add_halves ε

/-- A function below the weight has nearly the same mean under both densities. -/
theorem gap_mean {g M : Density} (hg : Admissible g) (hM : Admissible M) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : Vel → F} {L : ℝ} (hφ : ∀ v, ‖φ v‖ ≤ L * (1+‖v‖^2)) (i₁ : Integrable fun v => g v • φ v) (i₂ : Integrable fun v => M v • φ v) :
    ‖(∫ v, g v • φ v) - ∫ v, M v • φ v‖ ≤ L * (warmGap g M).toReal := by
  have i₃ : Integrable fun v => (1+‖v‖^2) * |g v - M v| := by
    have h₁ : Integrable fun v => |(1+‖v‖^2) * (g v - M v)| := by
      refine (((hg.2.2.1.sub hM.2.2.1).add (hg.2.2.2.sub hM.2.2.2)).congr (ae_of_all _ fun v => ?_)).abs
      simp only [Pi.add_apply,Pi.sub_apply]
      ring
    refine h₁.congr (ae_of_all _ fun v => ?_)
    simp only
    rw [abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 1+‖v‖^2)]
  have e : (warmGap g M).toReal = ∫ v, (1+‖v‖^2) * |g v - M v| := by
    rw [warmGap,integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun v => by positivity) i₃.aestronglyMeasurable]
  rw [e,← integral_sub i₁ i₂,← integral_const_mul]
  refine norm_integral_le_of_norm_le (i₃.const_mul L) (ae_of_all _ fun v => ?_)
  rw [← sub_smul,norm_smul,Real.norm_eq_abs]
  calc |g v - M v| * ‖φ v‖ ≤ |g v - M v| * (L * (1+‖v‖^2)) := mul_le_mul_of_nonneg_left (hφ v) (abs_nonneg _)
    _ = _ := by ring

/-- The relative entropy of a density with the mass one, whatever its other moments are. -/
theorem relative_any {u : Vel} {θ : ℝ} (hθ : 0 < θ) {f : Density} (hf : Admissible f) (hi : EntropyFinite f) (h1 : mass f = 1) :
    Integrable (fun v => f v * Real.log (maxwellian 1 u θ v)) ∧
    (∫⁻ v, relativePoint (f v) (maxwellian 1 u θ v)) =
      ENNReal.ofReal (entropy f - ∫ v, f v * Real.log (maxwellian 1 u θ v)) := by
  obtain ⟨hM,hM1,hp⟩ := maxwell_state u hθ
  let c := Real.log (1 * (2 * Real.pi * θ) ^ (-3/2 : ℝ))
  have h₁ : Integrable fun v => f v * Real.log (maxwellian 1 u θ v) := by
    have i₁ := hf.2.2.1.const_mul c
    have i₂ := (around_int u hf).1.div_const (2*θ)
    refine (i₁.sub i₂).congr (ae_of_all _ fun v => ?_)
    simp only [Pi.sub_apply]
    rw [maxwell_log u one_pos hθ]
    ring
  refine ⟨h₁,?_⟩
  let F (v : Vel) := maxwellian 1 u θ v * InformationTheory.klFun (f v / maxwellian 1 u θ v)
  have hF0 (v) : 0 ≤ F v := mul_nonneg (hp v).le (InformationTheory.klFun_nonneg (div_nonneg (hf.2.1 v) (hp v).le))
  have e (v) : F v = f v * Real.log (f v) - f v * Real.log (maxwellian 1 u θ v) - f v + maxwellian 1 u θ v := by
    have hm := (hp v).ne'
    simp only [F,InformationTheory.klFun]
    by_cases h0 : f v = 0
    · simp [h0]
    · rw [Real.log_div h0 hm]
      field_simp
      ring
  have j₁ : Integrable (fun v => f v * Real.log (f v) - f v * Real.log (maxwellian 1 u θ v)) := Integrable.sub hi h₁
  have j₂ : Integrable (fun v => f v * Real.log (f v) - f v * Real.log (maxwellian 1 u θ v) - f v) := j₁.sub hf.2.2.1
  have hFi : Integrable F := (j₂.add hM.2.2.1).congr (ae_of_all _ fun v => (e v).symm)
  have hI : (∫ v, F v) = entropy f - ∫ v, f v * Real.log (maxwellian 1 u θ v) := by
    simp_rw [e]
    rw [integral_add j₂ hM.2.2.1,integral_sub j₁ hf.2.2.1,integral_sub hi h₁]
    have h₃ : (∫ v, f v) = ∫ v, maxwellian 1 u θ v := h1.trans hM1.symm
    rw [h₃]
    change entropy f - _ - _ + _ = _
    ring
  rw [← hI,ofReal_integral_eq_lintegral_ofReal hFi (ae_of_all _ hF0)]
  refine lintegral_congr fun v => ?_
  rw [relativePoint,if_neg (hp v).ne']

/-- A state with a small production and a given tail of the energy has nearly the least entropy. -/
theorem static_core (hC : Compacts γ b) (hγ : 0 ≤ γ) (hb : Angular b) (ha : 0 < angularMoment b 2) {ε : ℝ} (hε : 0 < ε) (E H : ℝ)
    {η : ℕ → ℝ} (hη : Tendsto η atTop (𝓝 0)) : ∃ δ > (0:ℝ), ∀ g, BoundedData E H g → (∀ n, farHeat n g ≤ ENNReal.ofReal (η n)) →
      productionB (power γ b) g ≤ ENNReal.ofReal δ → entropy g ≤ entropy (associated g) + ε := by
  by_contra! hn
  choose g hg ht hd hbad using fun n : ℕ => hn (1/((n:ℝ)+1)) (by positivity)
  have hMb (n) : mass (g n) + energy (g n) ≤ 1+E := by rw [(hg n).1.2.1]; linarith [(hg n).2.1]
  have hD : Tendsto (fun n => productionB (power γ b) (g n)) atTop (𝓝 0) := by
    have h := (ENNReal.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    rw [ENNReal.ofReal_zero] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le) hd
  obtain ⟨p,hp,u,θ,hθ,hl⟩ := hC (1+E) _ (entropyLevel_limit (1+E) H) g
    (fun n => tame_of_entropy (hg n).1.1 (hMb n) (hg n).1.2.2 (hg n).2.2) (fun n => (hg n).1.2.1) hD
  let M := maxwellian 1 u θ
  obtain ⟨hM,hM1,hMp⟩ := maxwell_state u hθ
  let q (n : ℕ) := g (p n)
  have hq (n) : Admissible (q n) := (hg (p n)).1.1
  have hgap : Tendsto (fun n => warmGap (q n) M) atTop (𝓝 0) := gap_limit hq hM hη (fun n k => ht (p n) k) hl
  have hgr : Tendsto (fun n => (warmGap (q n) M).toReal) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hgap
    rwa [ENNReal.toReal_zero] at this
  have hlim {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : Vel → F} {L : ℝ} (hφ : ∀ v, ‖φ v‖ ≤ L * (1+‖v‖^2))
      (i₁ : ∀ n, Integrable fun v => q n v • φ v) (i₂ : Integrable fun v => M v • φ v) :
      Tendsto (fun n => ∫ v, q n v • φ v) atTop (𝓝 (∫ v, M v • φ v)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h := hgr.const_mul L
    rw [mul_zero] at h
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => gap_mean (hq n) hM hφ (i₁ n) i₂) h
  -- the moments converge
  have hEl : Tendsto (fun n => energy (q n)) atTop (𝓝 (energy M)) := by
    have e (k : Density) : energy k = ∫ v, k v • (‖v‖^2 : ℝ) := integral_congr_ae (ae_of_all _ fun v => by simp only [smul_eq_mul]; ring)
    simp only [e]
    have hi {k : Density} (hk : Admissible k) : Integrable fun v => k v • (‖v‖^2 : ℝ) :=
      hk.2.2.2.congr (ae_of_all _ fun v => by simp only [smul_eq_mul]; ring)
    exact hlim (L := 1) (fun v => by rw [Real.norm_of_nonneg (by positivity)]; linarith) (fun n => hi (hq n)) (hi hM)
  have hml : Tendsto (fun n => momentum (q n)) atTop (𝓝 (momentum M)) := by
    have hi {k : Density} (hk : Admissible k) : Integrable fun v => k v • v := by
      refine (first_int hk).mono' (hk.1.smul measurable_id).aestronglyMeasurable (ae_of_all _ fun v => ?_)
      rw [norm_smul,Real.norm_of_nonneg (hk.2.1 v),mul_comm]
    exact hlim (φ := fun v => v) (L := 1) (fun v => by nlinarith [sq_nonneg (‖v‖-1),sq_nonneg ‖v‖]) (fun n => hi (hq n)) (hi hM)
  have hheat : Tendsto (fun n => Kac.heat (q n)) atTop (𝓝 θ) := by
    obtain ⟨m₁,m₂,m₃⟩ := maxwell_moments u hθ hM
    have e : θ = (energy M - ‖momentum M‖^2)/3 := by
      rw [show energy M = _ from m₃,show momentum M = _ from m₂,one_smul]
      ring
    have h := (hEl.sub (hml.norm.pow 2)).div_const 3
    rw [← e] at h
    refine h.congr fun n => ?_
    unfold Kac.heat
    rw [(hg (p n)).1.2.1,div_one,inv_one,one_smul]
  have hleast : Tendsto (fun n => entropy (associated (q n))) atTop (𝓝 (entropy M)) := by
    have e (n) : entropy (associated (q n)) = Real.log (1 * (2 * Real.pi * Kac.heat (q n)) ^ (-3/2 : ℝ)) - 3/2 := by
      obtain ⟨w,hw,he,_⟩ := maxwell_of (hg (p n)).1
      rw [show associated (q n) = _ from he]
      exact maxwell_entropy w hw
    simp only [e]
    rw [show entropy M = _ from maxwell_entropy u hθ]
    have hpi := Real.pi_pos
    have h₁ : Tendsto (fun n => 2 * Real.pi * Kac.heat (q n)) atTop (𝓝 (2 * Real.pi * θ)) := hheat.const_mul _
    have h₂ : (2 * Real.pi * θ) ≠ 0 := by positivity
    have h₃ := ((h₁.rpow_const (p := (-3/2:ℝ)) (Or.inl h₂)).const_mul 1).log (by positivity)
    exact h₃.sub_const _
  -- the entropy
  obtain ⟨K,hK,C₁,hC₁,hlarge⟩ := large_values_all hγ hb ha (1+E) H
  obtain ⟨K',hK',C₂,hC₂,hthree⟩ := three_regions (N := ‖u‖^2+θ) hθ hK
  obtain ⟨L,hL,hsize⟩ := maxwell_size (N := ‖u‖^2+θ) hθ
  have hrel : Tendsto (fun n => ∫⁻ v, relativePoint (q n v) (M v)) atTop (𝓝 0) := by
    have h₁ : Tendsto (fun n => ENNReal.ofReal C₂ * warmGap (q n) M + ENNReal.ofReal C₁ * productionB (power γ b) (q n)) atTop (𝓝 0) := by
      have a₁ := ENNReal.Tendsto.const_mul hgap (Or.inr (ENNReal.ofReal_ne_top (r := C₂)))
      have a₂ := ENNReal.Tendsto.const_mul (hD.comp hp.tendsto_atTop) (Or.inr (ENNReal.ofReal_ne_top (r := C₁)))
      have := a₁.add a₂
      rwa [mul_zero,mul_zero,add_zero] at this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₁ (fun _ => bot_le) fun n => ?_
    refine (hthree u θ le_rfl le_rfl (q n) (hq n).1 (hq n).2.1).trans (add_le_add le_rfl ?_)
    refine le_trans (lintegral_mono_set fun v hv => ?_) (hlarge (q n) (hq n) (hg (p n)).1.2.1 (hMb _) (hg (p n)).1.2.2 (hg (p n)).2.2)
    exact lt_of_le_of_lt hK' hv
  have hlogM : Tendsto (fun n => ∫ v, q n v • Real.log (M v)) atTop (𝓝 (∫ v, M v • Real.log (M v))) :=
    hlim (fun v => (hsize u θ le_rfl le_rfl).1 v) (fun n => (relative_any hθ (hq n) (hg (p n)).1.2.2 (hg (p n)).1.2.1).1)
      (by
        have hs : SameMoments M (maxwellian 1 u θ) := ⟨rfl,rfl,rfl⟩
        exact (log_mean hθ hM hs).1)
  have hev : ∀ᶠ n in atTop, entropy (q n) ≤ entropy (associated (q n)) + ε := by
    have h3 : 0 < ε/4 := by positivity
    have b₁ : ∀ᶠ n in atTop, (∫⁻ v, relativePoint (q n v) (M v)) ≤ ENNReal.ofReal (ε/4) :=
      (ENNReal.tendsto_nhds_zero.mp hrel) _ (ENNReal.ofReal_pos.mpr h3)
    filter_upwards [b₁,hlogM.eventually (Metric.ball_mem_nhds _ h3),hleast.eventually (Metric.ball_mem_nhds _ h3)] with n c₁ c₂ c₃
    rw [(relative_any hθ (hq n) (hg (p n)).1.2.2 (hg (p n)).1.2.1).2] at c₁
    have c₄ := (ENNReal.ofReal_le_ofReal_iff h3.le).mp c₁
    rw [Real.dist_eq] at c₂ c₃
    have c₂' := abs_lt.mp c₂
    have c₃' := abs_lt.mp c₃
    have e₁ : (∫ v, M v • Real.log (M v)) = entropy M := rfl
    have e₂ : (∫ v, q n v • Real.log (M v)) = ∫ v, q n v * Real.log (maxwellian 1 u θ v) := rfl
    rw [e₁,e₂] at c₂'
    linarith [c₂'.1,c₂'.2,c₃'.1,c₃'.2]
  obtain ⟨n,hn⟩ := hev.exists
  exact absurd hn (not_le.mpr (hbad (p n)))

/-- A bound of the third moment gives a tail of the energy. -/
theorem third_tail {g : Density} (hg : Admissible g) {A : ℝ} (h : (∫⁻ v, ENNReal.ofReal (‖v‖^3 * g v)) ≤ ENNReal.ofReal A) (n : ℕ) :
    farHeat n g ≤ ENNReal.ofReal (if n = 0 then energy g else A/n) := by
  by_cases h0 : n = 0
  · rw [if_pos h0]
    unfold energy
    rw [ofReal_integral_eq_lintegral_ofReal hg.2.2.2 (ae_of_all _ fun v => mul_nonneg (sq_nonneg _) (hg.2.1 v))]
    exact setLIntegral_le_lintegral _ _
  · rw [if_neg h0]
    have hn : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero h0
    rw [ENNReal.ofReal_div_of_pos hn,ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hn).ne') (Or.inl ENNReal.ofReal_ne_top),
      farHeat,mul_comm,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine le_trans (setLIntegral_mono' (far_set n) fun v hv => ?_) ((setLIntegral_le_lintegral _ _).trans h)
    rw [← ENNReal.ofReal_mul hn.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have h₁ : (n:ℝ) ≤ ‖v‖ := hv
    have h₂ : 0 ≤ ‖v‖^2 * g v := mul_nonneg (sq_nonneg _) (hg.2.1 v)
    calc (n:ℝ) * (‖v‖^2 * g v) ≤ ‖v‖ * (‖v‖^2 * g v) := mul_le_mul_of_nonneg_right h₁ h₂
      _ = _ := by ring

theorem static_of (hC : Compacts γ b) (h : Steep γ b) : Static γ b := by
  intro ε hε E H A
  let η (n : ℕ) : ℝ := if n = 0 then E else A/n
  have hη : Tendsto η atTop (𝓝 0) := by
    refine (tendsto_const_div_atTop_nhds_zero_nat A).congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    simp only [η,if_neg hn]
  obtain ⟨δ,hδ,hh⟩ := static_core hC h.lo h.ang h.act hε E H hη
  refine ⟨δ,hδ,fun g hg h3 hd => hh g hg (fun n => (third_tail hg.1.1 h3 n).trans (ENNReal.ofReal_le_ofReal ?_)) hd⟩
  simp only [η]
  split_ifs
  · exact hg.2.1
  · exact le_rfl

end Kinetic.NoCut
end
