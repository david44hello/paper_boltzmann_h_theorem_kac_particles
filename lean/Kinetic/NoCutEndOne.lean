module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.NoCutCore
public import Kinetic.KacTheorems

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Kinetic.Kac
open scoped ENNReal Topology NNReal
namespace Kinetic.NoCut
variable {γ : ℝ} {b : ℝ → ℝ} {f₀ : Density} {f : Path} {u : Vel} {θ : ℝ}

/-- The solutions of the theorem whose entropy tends to its minimum. -/
def Full (γ : ℝ) (b : ℝ → ℝ) (f₀ : Density) (f : Path) : Prop :=
  noncutoff γ b f₀ f ∧ Tendsto (fun t => entropy (f t)) atTop (𝓝 (entropy (associated f₀)))

/-- The entropy above its minimum is the relative entropy. -/
theorem state_excess (h0 : ProbState f₀) {g : Density} (hg : Admissible g) (h1 : mass g = 1) (he : EntropyFinite g)
    (hs : SameMoments g f₀) :
    (∫⁻ v, relativePoint (g v) (associated f₀ v)) = ENNReal.ofReal (entropy g - entropy (associated f₀)) ∧
      0 ≤ entropy g - entropy (associated f₀) ∧ (∫ v, g v * Real.log (associated f₀ v)) = entropy (associated f₀) := by
  obtain ⟨u,θ,hθ,eg,ga,gm,gp⟩ := associated_state h0
  have hsg : SameMoments (associated f₀) f₀ := Tail.associated_same h0.1 (by rw [h0.2.1]; exact one_pos) ga
  have hsm : SameMoments g (associated f₀) := ⟨hs.1.trans hsg.1.symm,hs.2.1.trans hsg.2.1.symm,hs.2.2.trans hsg.2.2.symm⟩
  rw [eg] at ga gm gp hsm ⊢
  have e₁ : (∫ v, g v * Real.log (maxwellian 1 u θ v)) = entropy (maxwellian 1 u θ) := by
    unfold entropy
    rw [(log_mean hθ hg h1).2,(log_mean hθ ga gm).2,Tail.around_same u hg ga hsm]
  have h := kl_real hg.2.1 gp hg.2.2.1 ga.2.2.1 (h1.trans gm.symm) he (log_mean hθ hg h1).1
  rw [e₁] at h
  exact ⟨h.1,h.2,e₁⟩

theorem weak_moments (h0 : ProbState f₀) (h : conservativeWeak (power γ b) f₀ f) {t : ℝ} (ht : 0 ≤ t) : SameMoments (f t) f₀ :=
  ⟨(h.2.2.1 t ht).2.1.trans h0.2.1.symm,(h.2.2.1 t ht).2.2.1,(h.2.2.1 t ht).2.2.2⟩

/-- The production of one solution after the time `t`. -/
theorem Full.tail (h0 : ProbState f₀) (hf : Full γ b f₀ f) {t : ℝ} (ht : 0 ≤ t) : EntropyFinite (f t) ∧
    0 ≤ entropy (f t) - entropy (associated f₀) ∧
    (∫⁻ τ in Ioi t, productionB (power γ b) (f τ)) = ENNReal.ofReal (entropy (f t) - entropy (associated f₀)) := by
  have hb (T : ℝ) (hT : t ≤ T) : EntropyFinite (f t) ∧ total (productionB (power γ b) ∘ f) t T < ⊤ ∧
      entropy (f T) + (total (productionB (power γ b) ∘ f) t T).toReal = entropy (f t) := by
    obtain ⟨h₁,h₂⟩ := hf.1.2.1 (T+1) (by linarith)
    obtain ⟨h₃,h₄⟩ := h₂ t T ht hT (by linarith)
    exact ⟨h₁ t ⟨ht,by linarith⟩,h₃,h₄⟩
  have hs : Tendsto (fun N : ℕ => entropy (f (t+N))) atTop (𝓝 (entropy (associated f₀))) :=
    hf.2.comp (tendsto_atTop_add_const_left _ t tendsto_natCast_atTop_atTop)
  have hge (N : ℕ) : t ≤ t+N := by linarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)]
  have hd (N : ℕ) : 0 ≤ entropy (f t) - entropy (f (t+N)) := by
    have := (hb _ (hge N)).2.2
    linarith [ENNReal.toReal_nonneg (a := total (productionB (power γ b) ∘ f) t (t+N))]
  refine ⟨(hb t le_rfl).1,ge_of_tendsto' (tendsto_const_nhds.sub hs) hd,?_⟩
  have h₁ := half_line (fun τ => productionB (power γ b) (f τ)) t
  have h₂ : Tendsto (fun N : ℕ => ENNReal.ofReal (entropy (f t) - entropy (f (t+N)))) atTop
      (𝓝 (ENNReal.ofReal (entropy (f t) - entropy (associated f₀)))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_const_nhds.sub hs)
  refine tendsto_nhds_unique h₁ (h₂.congr fun N => ?_)
  obtain ⟨_,h₃,h₄⟩ := hb _ (hge N)
  rw [show entropy (f t) - entropy (f (t+N)) = (total (productionB (power γ b) ∘ f) t (t+N)).toReal by linarith,
    ENNReal.ofReal_toReal h₃.ne]
  rfl

theorem candidate_total (h : Candidate γ b f₀ f) {s t : ℝ} (hs : 0 ≤ s) : total (productionB (power γ b) ∘ f) s t < ⊤ :=
  (lintegral_mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hs))).trans_lt h.prod

/-- A candidate whose balance from the time zero has no loss at all integer times is a solution. -/
theorem candidate_full (h : Candidate γ b f₀ f)
    (hset : Tendsto (fun t => entropy (f t)) atTop (𝓝 (entropy (associated f₀))))
    (hle : ∀ i : ℕ, 0 < i → entropy (f i) + (total (productionB (power γ b) ∘ f) 0 i).toReal ≤ entropy f₀) : Full γ b f₀ f := by
  have hz : entropy (f 0) = entropy f₀ := entropy_congr h.weak.1
  have key (t : ℝ) (ht : 0 ≤ t) : entropy (f t) + (total (productionB (power γ b) ∘ f) 0 t).toReal = entropy f₀ := by
    refine le_antisymm ?_ (h.start t ht)
    rcases ht.eq_or_lt with rfl | ht'
    · simp [total,hz]
    · obtain ⟨i,hi⟩ := exists_nat_gt t
      have h₁ := h.chain t i ht' hi.le
      have h₂ := hle i (by exact_mod_cast ht'.trans hi)
      have h₃ : total (productionB (power γ b) ∘ f) 0 i = total (productionB (power γ b) ∘ f) 0 t + total (productionB (power γ b) ∘ f) t i := by
        unfold total
        rw [← lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl),Ioc_union_Ioc_eq_Ioc ht hi.le]
      rw [h₃,ENNReal.toReal_add (candidate_total h le_rfl).ne (candidate_total h ht).ne] at h₂
      linarith
  refine ⟨⟨h.weak,fun T hT => ⟨fun t ht => h.fin t ht.1,fun s t hs hst _ => ⟨candidate_total h hs,?_⟩⟩,h.mom⟩,hset⟩
  rcases hs.eq_or_lt with rfl | hs'
  · rw [key t hst,hz]
  · exact h.chain s t hs' hst

/-- What the propagation of chaos uses about one solution. -/
theorem full_tract (hf₀ : ProbState f₀) (hf : Full γ b f₀ f) : Tract (associated f₀) f := by
  have hbal := hf.1.2.1
  have hw := hf.1.1
  have hent (t : ℝ) (ht : 0 ≤ t) : EntropyFinite (f t) := (hbal (t+1) (by linarith)).1 t ⟨ht,by linarith⟩
  refine ⟨fun t ht => (hw.2.2.1 t ht).1,fun t ht => (hw.2.2.1 t ht).2.1,hent,
    fun t ht => (state_excess hf₀ (hw.2.2.1 t ht).1 (hw.2.2.1 t ht).2.1 (hent t ht) (weak_moments hf₀ hw ht)).2.2,?_,hf.2⟩
  intro s hs
  have hs0 : 0 ≤ s := hs
  let T := s+1
  have hT : 0 < T := by simp only [T]; linarith
  let d := productionB (power γ b) ∘ f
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

end Kinetic.NoCut
end
