module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacFreeEnd
public import Kinetic.KacFreeOne
public import Kinetic.Pinsker
public import Kinetic.SubseqL1

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac.Free
open Weak

variable {γ c C : ℝ} {b : ℝ → ℝ} {f₀ : Density} {f : Path} {P : Ensemble}

/-- The entropy controls the distance from the Maxwellian with the same moments. -/
theorem near_maxwell {g : Density} (hg : ProbState g) :
    (∫ v, |g v - associated g v|)^2 ≤ 2 * (entropy g - entropy (associated g)) := by
  obtain ⟨u,hθ,he,hs,_⟩ := Hard.maxwell_of hg
  obtain ⟨g1,g2,g3⟩ := maxwell_state u hθ
  obtain ⟨h₁,h₂⟩ := Hard.relative_one hθ hg.1 hg.2.2 hs
  rw [he]
  have hp := pinsker (μ := (volume : Measure Vel)) (m := 1) hg.1.1 g1.1 hg.1.2.1 (fun v => (g3 v).le)
    (ae_of_all _ fun v h => absurd h (g3 v).ne') hg.1.2.2.1 g1.2.2.1 hg.2.1 g2
  have hrel (v) : ENNReal.ofReal (maxwellian 1 u (heat g) v * InformationTheory.klFun (g v / maxwellian 1 u (heat g) v)) =
      relativePoint (g v) (maxwellian 1 u (heat g) v) := by rw [relativePoint,if_neg (g3 v).ne']
  simp_rw [hrel] at hp
  rw [h₁,← ENNReal.ofReal_mul (by norm_num)] at hp
  have ha : Integrable (fun v => |g v - maxwellian 1 u (heat g) v|) := (hg.1.2.2.1.sub g1.2.2.1).abs
  have h0 : 0 ≤ ∫ v, |g v - maxwellian 1 u (heat g) v| := integral_nonneg fun _ => abs_nonneg _
  rw [← ofReal_integral_eq_lintegral_ofReal ha (ae_of_all _ fun _ => abs_nonneg _),← ENNReal.ofReal_pow h0,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num) h₂)] at hp
  simpa using hp

/-- Fatou's lemma for the last integral in the proof. -/
theorem lift_lower {r g : ℕ → Density} {h : Density} (hr : ∀ k, Measurable (r k)) (hg : ∀ k, Measurable (g k))
    (hh : ProbState h) (h₁ : ∀ᵐ v, Tendsto (fun k => r k v) atTop (𝓝 (h v))) (h₂ : ∀ᵐ v, Tendsto (fun k => g k v) atTop (𝓝 (h v))) :
    ENNReal.ofReal (entropy h + C * energy h - Real.log c) ≤
      liminf (fun k => ∫⁻ v, ENNReal.ofReal (r k v) * ENNReal.ofReal (lift c C (g k) v)) atTop := by
  have hi₁ : Integrable fun v => h v * Real.log (h v) := hh.2.2
  have hi₂ : Integrable fun v => C * (‖v‖^2 * h v) := hh.1.2.2.2.const_mul C
  have hi₃ : Integrable fun v => Real.log c * h v := hh.1.2.2.1.const_mul (Real.log c)
  have hi₁₂ : Integrable fun v => h v * Real.log (h v) + C * (‖v‖^2 * h v) := hi₁.add hi₂
  have e (v : Vel) : h v * lift c C h v = h v * Real.log (h v) + C * (‖v‖^2 * h v) - Real.log c * h v := by
    unfold lift
    ring
  have hi : Integrable fun v => h v * lift c C h v := by
    simp_rw [e]
    exact hi₁₂.sub hi₃
  have hI : (∫ v, h v * lift c C h v) = entropy h + C * energy h - Real.log c := by
    simp_rw [e]
    rw [integral_sub hi₁₂ hi₃,integral_add hi₁ hi₂,integral_const_mul,integral_const_mul]
    have : (∫ v, h v) = 1 := hh.2.1
    rw [this,mul_one]
    rfl
  have ha : ENNReal.ofReal (∫ v, h v * lift c C h v) ≤ ∫⁻ v, ENNReal.ofReal (h v * lift c C h v) := by
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi]
    exact (ENNReal.ofReal_le_ofReal (sub_le_self _ ENNReal.toReal_nonneg)).trans ENNReal.ofReal_toReal_le
  rw [← hI]
  refine ha.trans (le_trans ?_ (lintegral_liminf_le fun k => (hr k).ennreal_ofReal.mul (lift_meas c C (hg k)).ennreal_ofReal))
  refine lintegral_mono_ae ?_
  filter_upwards [h₁,h₂] with v v₁ v₂
  rcases (hh.1.2.1 v).eq_or_lt with hz|hz
  · rw [← hz,zero_mul,ENNReal.ofReal_zero]
    exact bot_le
  · have hl : Tendsto (fun k => lift c C (g k) v) atTop (𝓝 (lift c C h v)) :=
      (((Real.continuousAt_log hz.ne').tendsto.comp v₂).add_const _).sub_const _
    have ht := ENNReal.Tendsto.mul (ENNReal.tendsto_ofReal v₁) (Or.inl (ENNReal.ofReal_pos.mpr hz).ne')
      (ENNReal.tendsto_ofReal hl) (Or.inr ENNReal.ofReal_ne_top)
    rw [ht.liminf_eq,← ENNReal.ofReal_mul hz.le]

/-- The abstract form of the last step: a sum with a limit and a lower bound for one part. -/
theorem squeeze_part {x y : ℕ → ℝ≥0∞} {R : ℕ → ℝ} {R₀ ε : ℝ} (hε : 0 < ε) (h : ∀ k, x k + y k = ENNReal.ofReal (R k))
    (hR : Tendsto R atTop (𝓝 R₀)) (hy : ENNReal.ofReal R₀ ≤ liminf y atTop) : ∃ k, x k ≤ ENNReal.ofReal ε := by
  by_contra! hcon
  have h₁ (k) : ENNReal.ofReal ε + y k ≤ ENNReal.ofReal (R k) := by
    rw [← h k]
    exact add_le_add (hcon k).le le_rfl
  have hRt := ENNReal.tendsto_ofReal hR
  have h₂ : ENNReal.ofReal ε ≤ ENNReal.ofReal R₀ := ge_of_tendsto' hRt fun k => le_self_add.trans (h₁ k)
  have h₃ : liminf y atTop ≤ ENNReal.ofReal R₀ - ENNReal.ofReal ε := by
    have hs : Tendsto (fun k => ENNReal.ofReal (R k) - ENNReal.ofReal ε) atTop (𝓝 (ENNReal.ofReal R₀ - ENNReal.ofReal ε)) :=
      ENNReal.Tendsto.sub hRt tendsto_const_nhds (Or.inl ENNReal.ofReal_ne_top)
    rw [← hs.liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall fun k => ENNReal.le_sub_of_add_le_left ENNReal.ofReal_ne_top (h₁ k))
  have hε' : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.mpr hε).ne'
  have h₄ := ENNReal.sub_lt_self (a := ENNReal.ofReal R₀) ENNReal.ofReal_ne_top
    (fun h => hε' (le_antisymm (h ▸ h₂) bot_le)) hε'
  exact absurd (hy.trans h₃) (not_le.mpr h₄)

/-- Along each sequence of times the solution has a limit state, for a part of the sequence. -/
theorem time_limit (hh : Kinetic.Hard γ b) (h0 : ProbState f₀) (hf : Course γ b f₀ f)
    (hset : Tendsto (fun t => entropy (f t)) atTop (𝓝 (entropy (associated f₀)))) {t : ℕ → ℝ} (ht : ∀ k, 0 ≤ t k) :
    ∃ q : ℕ → ℕ, StrictMono q ∧ ∃ h : Density, ProbState h ∧ energy h = energy f₀ ∧
      Tendsto (fun k => ∫ v, |f (t (q k)) v - h v|) atTop (𝓝 0) ∧
      Tendsto (fun k => entropy (f (t (q k)))) atTop (𝓝 (entropy h)) := by
  obtain ⟨A,hA⟩ := ample_of_hard hh
  by_cases hinf : Tendsto t atTop atTop
  · have hent := hset.comp hinf
    obtain ⟨u,hθ,he,hs,_⟩ := Hard.maxwell_of h0
    obtain ⟨g1,g2,g3⟩ := maxwell_state u hθ
    have hfin : EntropyFinite (maxwellian 1 u (heat f₀)) := (Hard.log_mean hθ h0.1 hs).2.2
    refine ⟨id,strictMono_id,associated f₀,by rw [he]; exact ⟨g1,g2,hfin⟩,by rw [he]; exact hs.2.2.symm,?_,hent⟩
    have hsq : Tendsto (fun k => Real.sqrt (2 * (entropy (f (t k)) - entropy (associated f₀)))) atTop (𝓝 0) := by
      have h₁ := (((hent.sub_const (entropy (associated f₀))).const_mul 2)).sqrt
      rwa [sub_self,mul_zero,Real.sqrt_zero] at h₁
    refine squeeze_zero (fun k => integral_nonneg fun _ => abs_nonneg _) (fun k => ?_) hsq
    have := near_maxwell (hf.state (ht k))
    rw [hf.target hA h0 (ht k)] at this
    exact Real.le_sqrt_of_sq_le this
  · rw [tendsto_atTop] at hinf
    push_neg at hinf
    obtain ⟨β,hb⟩ := hinf
    have hfr : ∃ᶠ k in atTop, t k ≤ β := hb.mono fun k hk => le_of_lt (by simpa using hk)
    obtain ⟨q₁,hq₁,hb₁⟩ := extraction_of_frequently_atTop hfr
    obtain ⟨τ,hτb,q₂,hq₂,hτ⟩ := (isCompact_Icc (a := (0:ℝ)) (b := β)).tendsto_subseq (x := fun k => t (q₁ k))
      fun k => ⟨ht _,hb₁ k⟩
    have hτ' : Tendsto (fun k => t ((q₁ ∘ q₂) k)) atTop (𝓝[Ici 0] τ) :=
      tendsto_nhdsWithin_iff.mpr ⟨hτ,Eventually.of_forall fun k => ht _⟩
    exact ⟨q₁ ∘ q₂,hq₁.comp hq₂,f τ,hf.state hτb.1,energy_fixed hA h0 hf.sol τ hτb.1,
      (hf.sol.2.2.1 τ hτb.1).2.2.2.2.comp hτ',(entropy_cont hf.bal τ hτb.1).tendsto.comp hτ'⟩

/-- A solution with a Gaussian lower bound from a time on. -/
def Floored (f : Path) (t₀ : ℝ) : Prop :=
  ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ t ≥ t₀, ∀ᵐ v, c * Real.exp (-C*‖v‖^2) ≤ f t v

/-- The Gaussian lower bound for positive times. C. Mouhot, Quantitative lower bounds for the full Boltzmann equation,
Part I: Periodic boundary conditions, Comm. Partial Differential Equations 30 (2005), Theorem 5.1(ii). -/
def FloorLate : Prop :=
  ∀ (γ : ℝ) (b : ℝ → ℝ), Kinetic.Hard γ b → PositiveContinuous b → ∀ f₀, ProbState f₀ → ∀ f, conservative (power γ b) f₀ f →
    ∀ H : ℝ, (∀ t ≥ 0, EntropyFinite (f t) ∧ entropy (f t) ≤ H) →
      (∃ g : Density, Admissible g ∧ Tendsto (fun t => ∫ v, |f t v - g v|) atTop (𝓝 0)) → ∀ t₀ > 0, Floored f t₀

/-- The solution converges to the Maxwellian with the same moments. -/
theorem tends_maxwell (hh : Kinetic.Hard γ b) (B : Bed γ b f₀) (hf : conservative (power γ b) f₀ f) :
    Admissible (associated f₀) ∧ Tendsto (fun t => ∫ v, |f t v - associated f₀ v|) atTop (𝓝 0) := by
  obtain ⟨A,hA⟩ := ample_of_hard hh
  obtain ⟨u,hθ,he,_⟩ := Hard.maxwell_of B.state
  refine ⟨by rw [he]; exact (maxwell_state u hθ).1,?_⟩
  have hsq : Tendsto (fun t => Real.sqrt (2 * (entropy (f t) - entropy (associated f₀)))) atTop (𝓝 0) := by
    have h₁ := (((B.settle f hf).sub_const (entropy (associated f₀))).const_mul 2).sqrt
    rwa [sub_self,mul_zero,Real.sqrt_zero] at h₁
  refine squeeze_zero' (Eventually.of_forall fun t => integral_nonneg fun _ => abs_nonneg _) ?_ hsq
  filter_upwards [eventually_ge_atTop 0] with t ht
  have := near_maxwell ((B.course f hf).state ht)
  rw [(B.course f hf).target hA B.state ht] at this
  exact Real.le_sqrt_of_sq_le this

/-- Theorem 1.7(c) from the Gaussian lower bound. -/
theorem strong_free (hh : Kinetic.Hard γ b) (B : Bed γ b f₀) (hI : Initial f₀ P) (hM : Master (fun _ => power γ b) P)
    (hf : conservative (power γ b) f₀ f) (hc : Chaos P f ⊤) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (hl : Floored f t₀) : StrongRelative P f t₀ := by
  intro ε hε
  by_contra hcon
  have hcr := B.course f hf
  obtain ⟨c,hc0,C,_,hlow⟩ := hl
  have hfreq : ∃ᶠ N in atTop, 2 ≤ N ∧ ∃ t ≥ t₀, ENNReal.ofReal ε < relativeN (P N t) (f t) := by
    refine ((not_eventually.mp hcon).and_eventually (eventually_ge_atTop 2)).mono fun N hN => ⟨hN.2,?_⟩
    have := hN.1
    push_neg at this
    exact this
  obtain ⟨m,hm,hmb⟩ := extraction_of_frequently_atTop hfreq
  choose hm2 t ht hbad using hmb
  have ht0 (k) : 0 ≤ t k := ht₀.trans (ht k)
  obtain ⟨q,hq,h,hhS,hhE,hhL,hhH⟩ := time_limit hh hI.1 hcr (B.settle f hf) ht0
  -- the densities of one particle
  have hsym (k : ℕ) : SymmetricProb (P (m k) (t k)) := sym_ensemble hh hI hM _ (hm2 k) _ (ht0 k)
  have hex (k : ℕ) : ∃ r : Density, Measurable r ∧ (∀ v, 0 ≤ r v) ∧ Integrable r ∧
      marginalDist 1 (P (m k) (t k)) (f (t k)) = (∫ v, |r v - f (t k) v|) ∧
      relativeN (P (m k) (t k)) (f (t k)) + (∫⁻ v, ENNReal.ofReal (r v) * ENNReal.ofReal (lift c C (f (t k)) v)) =
        ENNReal.ofReal (entropyN (P (m k) (t k)) + C * energyN (P (m k) (t k)) - Real.log c) := by
    obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le' (hm2 k)
    have hS := hsym k
    have hF := finite_ensemble hh hI hM _ (hm2 k) _ (ht0 k)
    generalize P (m k) (t k) = Q at hS hF ⊢
    revert Q
    rw [hn]
    intro Q hS hF
    obtain ⟨r,r₁,r₂,r₃,r₄,r₅⟩ := one_density hS
    exact ⟨r,r₁,r₂,r₃,r₅ _,relative_split hS hF (hcr.state (ht0 k)).1 (hcr.state (ht0 k)).2.1 hc0 (hlow _ (ht k)) r₄⟩
  choose r r₁ r₂ r₃ r₄ r₅ using hex
  -- the limits of the two densities
  have hmarg : Tendsto (fun k => ∫ v, |r k v - f (t k) v|) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨K,hK⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp (hc.2.2.2 1 one_pos) δ hδ)
    refine ⟨K,fun k hk => ?_⟩
    have h₁ := hK (m k) (hk.trans (hm.id_le k)) (t k) ⟨ht0 k,le_top⟩
    rw [Real.dist_eq,zero_sub,abs_neg] at h₁
    rw [Real.dist_eq,sub_zero,← r₄ k]
    have h₂ : 0 ≤ marginalDist 1 (P (m k) (t k)) (f (t k)) := integral_nonneg fun _ => abs_nonneg _
    rw [abs_of_nonneg h₂]
    have h₃ := (le_abs_self _).trans_lt h₁
    linarith [abs_nonneg (entropyN (P (m k) (t k)) - entropy (f (t k)))]
  have hentm : Tendsto (fun k => entropyN (P (m k) (t k)) - entropy (f (t k))) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨K,hK⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp (hc.2.2.2 1 one_pos) δ hδ)
    refine ⟨K,fun k hk => ?_⟩
    have h₁ := hK (m k) (hk.trans (hm.id_le k)) (t k) ⟨ht0 k,le_top⟩
    rw [Real.dist_eq,zero_sub,abs_neg] at h₁
    have h₂ : 0 ≤ marginalDist 1 (P (m k) (t k)) (f (t k)) := integral_nonneg fun _ => abs_nonneg _
    have h₃ := (le_abs_self _).trans_lt h₁
    rw [Real.dist_eq,sub_zero]
    linarith
  have hfI (k) : Integrable (f (t k)) := (hcr.state (ht0 k)).1.2.2.1
  have hrh : Tendsto (fun k => ∫ v, |r (q k) v - h v|) atTop (𝓝 0) := by
    have h₁ := (hmarg.comp hq.tendsto_atTop).add hhL
    rw [add_zero] at h₁
    refine squeeze_zero (fun k => integral_nonneg fun _ => abs_nonneg _) (fun k => ?_) h₁
    have i₁ : Integrable fun v => |r (q k) v - f (t (q k)) v| := ((r₃ _).sub (hfI _)).abs
    have i₂ : Integrable fun v => |f (t (q k)) v - h v| := ((hfI _).sub hhS.1.2.2.1).abs
    simp only [Function.comp_apply]
    rw [← integral_add i₁ i₂]
    exact integral_mono ((r₃ _).sub hhS.1.2.2.1).abs (i₁.add i₂) fun v => abs_sub_le _ _ _
  obtain ⟨p₁,hp₁,hae₁⟩ := l1_ae_subseq (fun k => r₃ (q k)) hhS.1.2.2.1 hrh
  obtain ⟨p₂,hp₂,hae₂⟩ := l1_ae_subseq (fun k => hfI (q (p₁ k))) hhS.1.2.2.1 (hhL.comp hp₁.tendsto_atTop)
  let s (k : ℕ) := q (p₁ (p₂ k))
  have hs : Tendsto s atTop atTop := (hq.comp (hp₁.comp hp₂)).tendsto_atTop
  have hlim := lift_lower (c := c) (C := C) (r := fun k => r (s k)) (g := fun k => f (t (s k))) (fun k => r₁ _)
    (fun k => (hcr.state (ht0 _)).1.1) hhS (hae₁.mono fun v hv => hv.comp hp₂.tendsto_atTop) hae₂
  -- the first two terms
  have henergy : Tendsto (fun k => energyN (P (m k) (t k))) atTop (𝓝 (energy f₀)) := by
    refine (hI.2.2.2.1.comp hm.tendsto_atTop).congr fun k => ?_
    obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le' (hm2 k)
    obtain ⟨u,θ,hθ,-⟩ := associated_state hI.1
    have h₁ := (herd_energy (herd_ensemble (u := u) hh hI hM hθ n) (hI.2.1 (n+2) (by omega)).2.1 (ht0 k)).2
    simp only [Function.comp_apply]
    rw [hn]
    exact h₁.symm
  have hR : Tendsto (fun k => entropyN (P (m (s k)) (t (s k))) + C * energyN (P (m (s k)) (t (s k))) - Real.log c) atTop
      (𝓝 (entropy h + C * energy h - Real.log c)) := by
    have h₁ := (hentm.comp hs).add (hhH.comp (hp₁.comp hp₂).tendsto_atTop)
    rw [zero_add] at h₁
    have h₂ := (henergy.comp hs).const_mul C
    rw [hhE]
    refine ((h₁.add h₂).sub_const (Real.log c)).congr fun k => ?_
    simp only [Function.comp_apply,s]
    ring
  obtain ⟨k,hk⟩ := squeeze_part hε (fun k => r₅ (s k)) hR hlim
  exact absurd hk (not_le.mpr (hbad (s k)))

end Kinetic.Kac.Free
end
