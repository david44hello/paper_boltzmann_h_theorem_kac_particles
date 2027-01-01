module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacFreeUnique
public import Kinetic.NoCutTail
public import Kinetic.KacChaosAlong

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac.Free
open Weak
open Hard (maxwell_of maxwell_entropy)
open NoCut (farHeat third_tail static_tail least_entropy same_associated)

variable {γ A E H : ℝ} {b : ℝ → ℝ} {f₀ : Density} {f : Path}

/-- A conservative solution with the entropy identity. -/
structure Course (γ : ℝ) (b : ℝ → ℝ) (f₀ : Density) (f : Path) : Prop where
  sol : conservative (power γ b) f₀ f
  bal : ∀ T > 0, Balance f (productionB (power γ b) ∘ f) T

/-- For Maxwell molecules no energy escapes to large velocities, uniformly in the time. -/
def WarmFree (b : ℝ → ℝ) : Prop :=
  ∀ f₀, ProbState f₀ → ∀ f, Course 0 b f₀ f →
    ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧ ∀ t ≥ 0, ∀ n : ℕ, farHeat n (f t) ≤ ENNReal.ofReal (η n)

theorem Course.state (h : Course γ b f₀ f) {t : ℝ} (ht : 0 ≤ t) : ProbState (f t) := by
  obtain ⟨a₁,a₂,_⟩ := h.sol.2.2.1 t ht
  exact ⟨a₁,a₂,(h.bal (t+1) (by linarith)).1 t ⟨ht,by linarith⟩⟩

theorem Course.target (hA : Ample γ b A) (h0 : ProbState f₀) (h : Course γ b f₀ f) {t : ℝ} (ht : 0 ≤ t) :
    associated (f t) = associated f₀ :=
  same_associated ((h.state ht).2.1.trans h0.2.1.symm) (momentum_fixed hA h0 h.sol t ht) (energy_fixed hA h0 h.sol t ht)

theorem Course.start (h : Course γ b f₀ f) : entropy (f 0) = entropy f₀ :=
  integral_congr_ae (h.sol.1.mono fun v hv => by simp only [hv])

theorem Course.chain (h : Course γ b f₀ f) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    total (productionB (power γ b) ∘ f) s t < ⊤ ∧
      entropy (f t) + (total (productionB (power γ b) ∘ f) s t).toReal = entropy (f s) :=
  (h.bal (t+1) (by linarith)).2 s t hs hst (by linarith)

theorem Course.decrease (h : Course γ b f₀ f) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : entropy (f t) ≤ entropy (f s) := by
  have h₁ := (h.chain hs hst).2
  have h₂ := ENNReal.toReal_nonneg (a := total (productionB (power γ b) ∘ f) s t)
  linarith

theorem Course.least (hA : Ample γ b A) (h0 : ProbState f₀) (h : Course γ b f₀ f) {t : ℝ} (ht : 0 ≤ t) :
    entropy (associated f₀) ≤ entropy (f t) := by
  have := least_entropy (h.state ht)
  rwa [h.target hA h0 ht] at this

/-- The least entropy is bounded below by the energy. -/
theorem entropy_floor (E : ℝ) : ∃ L : ℝ, ∀ g, ProbState g → energy g ≤ E → -L ≤ entropy (associated g) := by
  have hp := Real.pi_pos
  refine ⟨3/2 * Real.log (2*Real.pi*E) + 3/2,fun g hg hE => ?_⟩
  obtain ⟨u,hθ,he,_,hn⟩ := maxwell_of hg
  have h₁ : heat g ≤ E := by nlinarith [sq_nonneg ‖u‖]
  have h₂ : Real.log (2*Real.pi*heat g) ≤ Real.log (2*Real.pi*E) :=
    Real.log_le_log (by positivity) (by gcongr)
  rw [he,maxwell_entropy u hθ,one_mul,Real.log_rpow (by positivity)]
  linarith

/-- After a time that depends only on the bounds the entropy is nearly the least one. -/
theorem reach (hh : Kinetic.Hard γ b) (E H : ℝ) {η : ℕ → ℝ} (hη : Tendsto η atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ T ≥ (0:ℝ), ∀ f₀, BoundedData E H f₀ → ∀ f, Course γ b f₀ f →
      (∀ t ≥ 1, ∀ n : ℕ, farHeat n (f t) ≤ ENNReal.ofReal (η n)) →
      ∀ t ≥ T, entropy (f t) ≤ entropy (associated f₀) + ε := by
  obtain ⟨A,hA⟩ := ample_of_hard hh
  obtain ⟨δ,hδ,hs⟩ := static_tail hh.1 hh.2.2.1 hh.2.2.2.1 hε E H hη
  obtain ⟨L,hL⟩ := entropy_floor E
  let C := max 0 (H + L)
  let l := (C+1)/δ
  have hC : 0 ≤ C := le_max_left _ _
  have hl : 0 < l := by positivity
  refine ⟨1+l,by linarith,fun f₀ h0 f hf ht t htT => ?_⟩
  obtain ⟨hP,hE,hH⟩ := h0
  have hdata (s : ℝ) (hs : 0 ≤ s) : BoundedData E H (f s) :=
    ⟨hf.state hs,(energy_fixed hA hP hf.sol s hs).le.trans hE,(hf.decrease le_rfl hs).trans (hf.start.le.trans hH)⟩
  have hex : ∃ τ ∈ Ioc (1:ℝ) (1+l), productionB (power γ b) (f τ) ≤ ENNReal.ofReal δ := by
    by_contra! hcon
    obtain ⟨c₁,c₂⟩ := hf.chain zero_le_one (show (1:ℝ) ≤ 1+l by linarith)
    have h₁ : ENNReal.ofReal δ * ENNReal.ofReal l ≤ total (productionB (power γ b) ∘ f) 1 (1+l) := by
      have h₂ : (∫⁻ _ in Ioc (1:ℝ) (1+l), ENNReal.ofReal δ) = ENNReal.ofReal δ * ENNReal.ofReal l := by
        rw [setLIntegral_const,Real.volume_Ioc]
        congr 2
        ring
      rw [← h₂]
      exact setLIntegral_mono' measurableSet_Ioc fun τ hτ => (hcon τ hτ).le
    rw [← ENNReal.ofReal_mul hδ.le] at h₁
    have h₃ := ENNReal.toReal_mono c₁.ne h₁
    rw [ENNReal.toReal_ofReal (by positivity)] at h₃
    have h₄ : δ * l = C+1 := by unfold l; field_simp
    have h₅ := hf.least hA hP (show (0:ℝ) ≤ 1+l by linarith)
    have h₆ := hL f₀ hP hE
    have h₇ := (hdata 1 zero_le_one).2.2
    have h₈ := le_max_right 0 (H+L)
    linarith
  obtain ⟨τ,hτ,hd⟩ := hex
  have hτ0 : 0 ≤ τ := by linarith [hτ.1]
  have := hs (f τ) (hdata τ hτ0) (ht τ hτ.1.le) hd
  rw [hf.target hA hP hτ0] at this
  exact (hf.decrease hτ0 (hτ.2.trans htT)).trans this

/-- Proposition 13.7. For positive exponents one time is enough for all initial states with the same bounds. -/
theorem late_uniform (hM : MomentsKept) (hh : Kinetic.Hard γ b) (hγ : 0 < γ) (E H : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T ≥ (0:ℝ), ∀ f₀, BoundedData E H f₀ → ∀ f, Course γ b f₀ f → ∀ t ≥ T, entropy (f t) ≤ entropy (associated f₀) + ε := by
  obtain ⟨A,hA⟩ := ample_of_hard hh
  obtain ⟨C,hC⟩ := hM γ b hγ hh E 3 1 one_pos
  let η (n : ℕ) : ℝ := if n = 0 then E else C/n
  have hη : Tendsto η atTop (𝓝 0) := by
    refine (tendsto_const_div_atTop_nhds_zero_nat C).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [η]
    rw [if_neg (by omega)]
  obtain ⟨T,hT,h⟩ := reach hh E H hη hε
  refine ⟨T,hT,fun f₀ h0 f hf => h f₀ h0 f hf fun t ht n => ?_⟩
  have ht0 : 0 ≤ t := by linarith
  refine (third_tail (hf.state ht0).1 (hC f₀ h0.1 h0.2.1 f (kept_free hA h0.1 hf.sol) t ht) n).trans (ENNReal.ofReal_le_ofReal ?_)
  simp only [η]
  split_ifs
  · exact (energy_fixed hA h0.1 hf.sol t ht0).le.trans h0.2.1
  · exact le_rfl

/-- One solution. -/
theorem late (hM : MomentsKept) (hW : γ = 0 → WarmFree b) (hh : Kinetic.Hard γ b) (h0 : ProbState f₀) (hf : Course γ b f₀ f)
    {ε : ℝ} (hε : 0 < ε) : ∃ T ≥ (0:ℝ), ∀ t ≥ T, entropy (f t) ≤ entropy (associated f₀) + ε := by
  rcases hh.1.eq_or_lt with hz|hz
  · subst hz
    obtain ⟨η,hη,hw⟩ := hW rfl f₀ h0 f hf
    obtain ⟨T,hT,h⟩ := reach hh (energy f₀) (entropy f₀) hη hε
    exact ⟨T,hT,h f₀ ⟨h0,le_rfl,le_rfl⟩ f hf fun t ht => hw t (by linarith)⟩
  · obtain ⟨T,hT,h⟩ := late_uniform hM hh hz (energy f₀) (entropy f₀) hε
    exact ⟨T,hT,h f₀ ⟨h0,le_rfl,le_rfl⟩ f hf⟩

/-- The limit in Proposition 13.3. The entropy tends to its minimum. -/
theorem settle_free (hM : MomentsKept) (hW : γ = 0 → WarmFree b) (hh : Kinetic.Hard γ b) (h0 : ProbState f₀) (hf : Course γ b f₀ f) :
    Tendsto (fun t => entropy (f t)) atTop (𝓝 (entropy (associated f₀))) := by
  obtain ⟨A,hA⟩ := ample_of_hard hh
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T,hT,h⟩ := late hM hW hh h0 hf (half_pos hε)
  refine ⟨T,fun t ht => ?_⟩
  have h₁ := h t ht
  have h₂ := hf.least hA h0 (hT.trans ht)
  rw [Real.dist_eq,abs_of_nonneg (by linarith)]
  linarith

/-- The entropy identity makes the entropy continuous in time. -/
theorem entropy_cont {f : Path} {d : ℝ → ℝ≥0∞} (hbal : ∀ T > 0, Balance f d T) :
    ContinuousOn (fun t => entropy (f t)) (Ici 0) := by
  intro s hs
  have hs0 : 0 ≤ s := hs
  let T := s+1
  have hT : 0 < T := by simp only [T]; linarith
  have hfin : (∫⁻ τ in Ioc 0 T, d τ) ≠ ⊤ := ((hbal T hT).2 0 T le_rfl hT.le le_rfl).1.ne
  have hz : Tendsto (fun t => ∫⁻ τ in uIoc s t, d τ ∂volume.restrict (Ioc 0 T)) (𝓝[Ici 0] s) (𝓝 0) := by
    refine tendsto_setLIntegral_zero hfin ?_
    have h₁ : Tendsto (fun t => ENNReal.ofReal |t-s|) (𝓝[Ici 0] s) (𝓝 0) := by
      have h₂ : Continuous fun t : ℝ => ENNReal.ofReal |t-s| :=
        ENNReal.continuous_ofReal.comp (by fun_prop : Continuous fun t : ℝ => |t-s|)
      have h₃ := h₂.tendsto s
      simp only [sub_self,abs_zero,ENNReal.ofReal_zero] at h₃
      exact h₃.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₁ (fun _ => bot_le) fun t => ?_
    refine (Measure.restrict_apply_le _ _).trans (le_of_eq ?_)
    rw [Real.volume_uIoc]
  have hz' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hz
  rw [ContinuousWithinAt,tendsto_iff_dist_tendsto_zero]
  refine hz'.congr' ?_
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds (show s < T by simp only [T]; linarith))] with t ht htT
  have ht0 : 0 ≤ t := ht
  have htT' : t ≤ T := le_of_lt htT
  have hsT : s ≤ T := by simp only [T]; linarith
  simp only [Function.comp_apply,Real.dist_eq]
  have hsub {a c : ℝ} (ha : 0 ≤ a) (hc : c ≤ T) : (∫⁻ τ in Ioc a c, d τ ∂volume.restrict (Ioc 0 T)) = total d a c := by
    rw [Measure.restrict_restrict measurableSet_Ioc,inter_eq_left.mpr (Ioc_subset_Ioc ha hc)]
    rfl
  rcases le_total s t with h | h
  · rw [uIoc_of_le h,hsub hs0 htT']
    have := ((hbal T hT).2 s t hs0 h htT').2
    have h₁ : 0 ≤ (total d s t).toReal := ENNReal.toReal_nonneg
    rw [abs_sub_comm,abs_of_nonneg (by linarith)]
    linarith
  · rw [uIoc_of_ge h,hsub ht0 hsT]
    have := ((hbal T hT).2 t s ht0 h hsT).2
    have h₁ : 0 ≤ (total d t s).toReal := ENNReal.toReal_nonneg
    rw [abs_of_nonneg (by linarith)]
    linarith

/-- What the propagation of chaos uses about the solution. -/
theorem tract_free (hM : MomentsKept) (hW : γ = 0 → WarmFree b) (hh : Kinetic.Hard γ b) (h0 : ProbState f₀) (hf : Course γ b f₀ f)
    {u : Vel} {θ : ℝ} (hθ : 0 < θ) (hg : associated f₀ = maxwellian 1 u θ) : Tract (maxwellian 1 u θ) f := by
  obtain ⟨A,hA⟩ := ample_of_hard hh
  refine ⟨fun t ht => (hf.state ht).1,fun t ht => (hf.state ht).2.1,fun t ht => (hf.state ht).2.2,fun t ht => ?_,
    entropy_cont hf.bal,?_⟩
  · have hs : SameMoments (f t) (maxwellian 1 u θ) := by
      obtain ⟨u',_,he,hs',_⟩ := maxwell_of (hf.state ht)
      rw [hf.target hA h0 ht,hg] at he
      rwa [← he] at hs'
    exact (Hard.log_mean hθ (hf.state ht).1 hs).2.1
  · rw [← hg]
    exact settle_free hM hW hh h0 hf

end Kinetic.Kac.Free
end
