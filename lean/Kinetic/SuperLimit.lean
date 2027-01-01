module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.SuperLimitSum

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Super

variable {T : ℝ} {ν : ℝ → ProbabilityMeasure (ℕ → ℝ)} {c : ℝ → (ℕ → ℝ) → ℕ → ℝ} {s t ε : ℝ}
  {M : ℕ → ℕ} {G : ∀ i, ℝ × (Fin (M i) → ℝ) → ℝ}
  {Ω : ℕ → Type} {mΩ : ∀ n, MeasurableSpace (Ω n)} {ρ : ∀ n, Measure (Ω n)} {X V : ∀ n, Ω n → ℝ → ℕ → ℝ}
  {P : ProbabilityMeasure Grid} {p : ℕ → ℕ}

/-- The law of a limit in the state at times that converge. -/
theorem law_by_limit (S : Stream T ν c) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : ℕ → Ω → ℕ → ℝ} {g : Ω → ℕ → ℝ} (hf : ∀ k, Measurable (f k)) (hg : Measurable g) {u : ℕ → ℝ} (hu : ∀ k, u k ∈ Icc 0 T)
    (ht : t ∈ Icc 0 T) (hul : Tendsto u atTop (𝓝 t)) (hlaw : ∀ k, μ.map (f k) = (ν (u k) : Measure (ℕ → ℝ)))
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun k => f k ω) atTop (𝓝 (g ω))) : μ.map g = (ν t : Measure (ℕ → ℝ)) := by
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun h => ?_
  rw [integral_map hg.aemeasurable h.continuous.measurable.aestronglyMeasurable]
  have h₁ : Tendsto (fun k => ∫ ω, h (f k ω) ∂μ) atTop (𝓝 (∫ ω, h (g ω) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖h‖) (fun k => (h.continuous.measurable.comp (hf k)).aestronglyMeasurable)
      (integrable_const _) (fun k => ae_of_all _ fun ω => h.norm_coe_le_norm _) ?_
    filter_upwards [hlim] with ω hω
    exact (h.continuous.tendsto _).comp hω
  have h₂ : Tendsto (fun k => ν (u k)) atTop (𝓝 (ν t)) :=
    (S.cont t ht).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hul,Eventually.of_forall hu⟩)
  have h₃ := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h₂ h
  refine tendsto_nhds_unique h₁ (h₃.congr fun k => ?_)
  rw [← hlaw k,integral_map (hf k).aemeasurable h.continuous.measurable.aestronglyMeasurable]

theorem near1_neg (x : ℝ) : near1 (-x) = near1 x := by unfold near1; rw [abs_neg]

theorem near1_zero {x : ℝ} (h : near1 x = 0) : x = 0 := by
  unfold near1 at h
  rcases le_total 1 |x| with h₁ | h₁
  · rw [min_eq_left h₁] at h; exact absurd h one_ne_zero
  · rw [min_eq_right h₁] at h; exact abs_eq_zero.mp h

/-- Steps that are summable in the truncated distance give a limit. -/
theorem limit_of_near1 {x : ℕ → ℝ} (h : (∑' j, ENNReal.ofReal (near1 (x (j+1) - x j))) < ⊤) : ∃ y, Tendsto x atTop (𝓝 y) := by
  have h₁ : Summable (fun j => near1 (x (j+1) - x j)) := by
    have := ENNReal.summable_toReal h.ne
    exact this.congr fun j => ENNReal.toReal_ofReal (near1_nn _)
  have h₂ : Summable (fun j => dist (x j) (x j.succ)) := by
    refine Summable.of_norm_bounded_eventually_nat h₁ ?_
    filter_upwards [h₁.tendsto_atTop_zero.eventually (gt_mem_nhds zero_lt_one)] with j hj
    rw [Real.norm_of_nonneg dist_nonneg,dist_comm,Real.dist_eq]
    unfold near1 at hj ⊢
    rcases le_total 1 |x (j+1) - x j| with h₃ | h₃
    · rw [min_eq_left h₃] at hj; exact absurd hj (lt_irrefl _)
    · rw [min_eq_right h₃]
  exact cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist h₂)

/-- The step process converges in the product of the chance and the time along a sequence of meshes. -/
theorem Swarms.process (W : Swarms T ν c M G ρ X V) (S : Stream T ν c) (hl : Tendsto (fun n => W.law (p n)) atTop (𝓝 P)) (hp : StrictMono p) :
    ∃ (q : ℕ → ℕ) (Z : Grid × ℝ → ℕ → ℝ), StrictMono q ∧ Measurable Z ∧
      ∀ᵐ x ∂(P : Measure Grid).prod (volume.restrict (Ioc 0 T)), Tendsto (fun j => row (walk (q j) x.2) x.1) atTop (𝓝 (Z x)) := by
  have hT := S.pos
  let e (j : ℕ) : ℝ := (1/2)^j
  have he (j) : 0 < e j := by positivity
  have h₁ (j : ℕ) : ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ l ≤ j, ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → t - s ≤ 1/((N:ℝ)+1) → pull ν c l s t ≤ ENNReal.ofReal (e j) := by
    choose h h0 h' using fun l : ℕ => S.modulus l (he j)
    have hex : ∀ᶠ N : ℕ in atTop, ∀ l ∈ Finset.range (j+1), 1/((N:ℝ)+1) ≤ h l :=
      (Finset.eventually_all _).mpr fun l _ => ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds (h0 l))).mono fun _ h => h.le
    obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp hex
    exact ⟨N₀,fun N hN l hl s t hs hst ht hh => h' l s t hs hst ht (hh.trans (hN₀ N hN l (Finset.mem_range.mpr (Nat.lt_succ_of_le hl))))⟩
  obtain ⟨q,hq,hq'⟩ := extraction_forall_of_eventually' h₁
  let F (j : ℕ) (x : Grid × ℝ) : ℕ → ℝ := row (walk (q j) x.2) x.1
  have hFm (j) : Measurable (F j) := walk_meas (q j)
  have hstep (j l : ℕ) (hlj : l ≤ j) {τ : ℝ} (hτ : τ ∈ Icc 0 T) :
      (∫ z, near1 (F (j+1) (z,τ) l - F j (z,τ) l) ∂(P : Measure Grid)) ≤ e j := by
    have a₁ := walk_mem (q j) hτ
    have a₂ := walk_mem (q (j+1)) hτ
    have b₁ := walk_near (q j) τ
    have b₂ := walk_near (q (j+1)) τ
    have b₃ : 1/(((q (j+1) : ℕ):ℝ)+1) ≤ 1/((q j:ℝ)+1) :=
      one_div_le_one_div_of_le (by positivity) (by have : (q j:ℝ) ≤ q (j+1) := by exact_mod_cast (hq (Nat.lt_succ_self j)).le
                                                   linarith)
    have b₄ := walk_le (q j) τ
    have b₅ := walk_le (q (j+1)) τ
    rcases le_total (walk (q j) τ) (walk (q (j+1)) τ) with h | h
    · have h' : (walk (q j) τ : ℝ) ≤ walk (q (j+1)) τ := by exact_mod_cast h
      exact W.step_le S hl hp l a₁.1 h a₂.2 (he j).le (hq' j l hlj _ _ a₁.1 h' a₂.2 (by linarith))
    · have h' : (walk (q (j+1)) τ : ℝ) ≤ walk (q j) τ := by exact_mod_cast h
      have := W.step_le S hl hp l a₂.1 h a₁.2 (he j).le (hq' j l hlj _ _ a₂.1 h' a₁.2 (by linarith))
      refine le_trans (le_of_eq (integral_congr_ae (ae_of_all _ fun z => ?_))) this
      simp only [F,row]
      rw [← near1_neg]
      congr 1
      ring
  have hcoord (l : ℕ) : ∀ᵐ x ∂(P : Measure Grid).prod (volume.restrict (Ioc 0 T)), ∃ y, Tendsto (fun j => F j x l) atTop (𝓝 y) := by
    let d (j : ℕ) (x : Grid × ℝ) : ℝ≥0∞ := ENNReal.ofReal (near1 (F (j+1) x l - F j x l))
    have hdr (j) : Measurable (fun x => near1 (F (j+1) x l - F j x l)) :=
      near1_cont.measurable.comp (((measurable_pi_apply l).comp (hFm (j+1))).sub ((measurable_pi_apply l).comp (hFm j)))
    have hdm (j) : Measurable (d j) := (hdr j).ennreal_ofReal
    have hb (j) : (∫⁻ x, d j x ∂(P : Measure Grid).prod (volume.restrict (Ioc 0 T))) ≤ ENNReal.ofReal (T*2^l*e j) := by
      rw [lintegral_prod_symm _ (hdm j).aemeasurable]
      refine (setLIntegral_mono' measurableSet_Ioc (g := fun _ => ENNReal.ofReal (2^l*e j)) fun τ hτ => ?_).trans (le_of_eq ?_)
      · have hi : Integrable (fun z => near1 (F (j+1) (z,τ) l - F j (z,τ) l)) (P : Measure Grid) :=
          Integrable.of_bound ((hdr j).comp measurable_prodMk_right).aestronglyMeasurable 1 (ae_of_all _ fun z => near1_bd _)
        simp only [d]
        rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => near1_nn _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h2 : (1:ℝ) ≤ 2^l := one_le_pow₀ (by norm_num)
        rcases le_total l j with h | h
        · refine (hstep j l h ⟨hτ.1.le,hτ.2⟩).trans ?_
          exact le_mul_of_one_le_left (he j).le h2
        · have h₃ : (∫ z, near1 (F (j+1) (z,τ) l - F j (z,τ) l) ∂(P : Measure Grid)) ≤ ∫ _, (1:ℝ) ∂(P : Measure Grid) :=
            integral_mono hi (integrable_const _) fun z => near1_le _
          rw [integral_const,probReal_univ,smul_eq_mul,mul_one] at h₃
          refine h₃.trans ?_
          have : (2:ℝ)^l*e j = 2^(l-j) := by
            simp only [e]
            rw [one_div,inv_pow,← div_eq_mul_inv,pow_sub₀ _ (by norm_num) h]
            rfl
          rw [this]
          exact one_le_pow₀ (by norm_num)
      · rw [setLIntegral_const,Real.volume_Ioc,sub_zero,← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
    have hsum : (∫⁻ x, ∑' j, d j x ∂(P : Measure Grid).prod (volume.restrict (Ioc 0 T))) < ⊤ := by
      rw [lintegral_tsum fun j => (hdm j).aemeasurable]
      refine (ENNReal.tsum_le_tsum hb).trans_lt ?_
      have : Summable (fun j => T*2^l*e j) := (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      exact this.tsum_ofReal_lt_top
    have hts : Measurable (fun x => ∑' j, d j x) := by
      simp_rw [ENNReal.tsum_eq_iSup_nat]
      first
        | exact Measurable.iSup fun n => Finset.measurable_fun_sum _ fun j _ => hdm j
        | exact Measurable.iSup fun n => Finset.measurable_sum _ fun j _ => hdm j
        | fun_prop
    filter_upwards [ae_lt_top hts hsum.ne] with x hx
    exact limit_of_near1 hx
  obtain ⟨Z,hZ,hZ'⟩ := measurable_limit_of_tendsto_metrizable_ae (f := F) (L := atTop) (fun j => (hFm j).aemeasurable)
    (by
      filter_upwards [ae_all_iff.mpr hcoord] with x hx
      choose y hy using hx
      exact ⟨y,tendsto_pi_nhds.mpr hy⟩)
  exact ⟨q,Z,hq,hZ,hZ'⟩

/-- The limit curves solve the equation. -/
theorem Swarms.finish (W : Swarms T ν c M G ρ X V) (S : Stream T ν c) (hG : ∀ i, UniformContinuous (G i) ∧ ∃ C, ∀ z, |G i z| ≤ C)
    (hD : ∀ l, ∀ ε > (0:ℝ), ∃ i, (∫⁻ τ in Ioc 0 T, ∫⁻ x, ENNReal.ofReal |c τ x l - G i (τ,first (M i) x)| ∂(ν τ : Measure (ℕ → ℝ))) ≤ ENNReal.ofReal ε)
    (hl : Tendsto (fun n => W.law (p n)) atTop (𝓝 P)) (hp : StrictMono p) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (x : Ω → ℝ → ℕ → ℝ), IsProbabilityMeasure μ ∧
      (∀ ω, ContinuousOn (x ω) (Icc 0 T)) ∧ (∀ t ∈ Icc 0 T, Measurable fun ω => x ω t) ∧
      (∀ t ∈ Ioo 0 T, μ.map (fun ω => x ω t) = ν t) ∧
      ∀ᵐ ω ∂μ, ∀ l, IntegrableOn (fun τ => c τ (x ω τ) l) (Ioc 0 T) ∧
        ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → x ω t l - x ω s l = ∫ τ in Ioc s t, c τ (x ω τ) l := by
  have hT := S.pos
  obtain ⟨q,Z,hq,hZ,hZl⟩ := W.process S hl hp
  let μ : Measure Grid := P
  let L : Measure ℝ := volume.restrict (Ioc 0 T)
  have hrow (r : ℚ) := W.row_law hT.le hp hl r
  have hzt : ∀ᵐ z ∂μ, ∀ᵐ τ ∂L, Tendsto (fun j => row (walk (q j) τ) z) atTop (𝓝 (Z (z,τ))) := Measure.ae_ae_of_ae_prod hZl
  have htz : ∀ᵐ τ ∂L, ∀ᵐ z ∂μ, Tendsto (fun j => row (walk (q j) τ) z) atTop (𝓝 (Z (z,τ))) := by
    have h₁ := (Measure.measurePreserving_swap (μ := L) (ν := μ)).quasiMeasurePreserving.ae hZl
    exact Measure.ae_ae_of_ae_prod h₁
  have hZt (τ : ℝ) : Measurable (fun z => Z (z,τ)) := hZ.comp measurable_prodMk_right
  have hZz (z : Grid) : Measurable (fun τ => Z (z,τ)) := hZ.comp measurable_prodMk_left
  -- the law at almost every time
  have hlaw : ∀ᵐ τ ∂L, μ.map (fun z => Z (z,τ)) = (ν τ : Measure (ℕ → ℝ)) := by
    filter_upwards [htz,ae_restrict_mem measurableSet_Ioc] with τ hτ hτ'
    have hτ₀ : τ ∈ Icc 0 T := ⟨hτ'.1.le,hτ'.2⟩
    refine law_by_limit S (f := fun j z => row (walk (q j) τ) z) (fun j => (row_cont _).measurable) (hZt τ) (u := fun j => walk (q j) τ)
      (fun j => walk_mem _ hτ₀) hτ₀ ((walk_limit τ).comp hq.tendsto_atTop) (fun j => ?_) hτ
    have := hrow (walk (q j) τ)
    rwa [hold_walk _ hτ₀] at this
  have hmean {H : ℝ × (ℕ → ℝ) → ℝ≥0∞} (hH : Measurable H) :
      (∫⁻ z, (∫⁻ τ, H (τ,Z (z,τ)) ∂L) ∂μ) = ∫⁻ τ in Ioc 0 T, ∫⁻ x, H (τ,x) ∂(ν τ : Measure (ℕ → ℝ)) := by
    have hm : Measurable (fun x : Grid × ℝ => H (x.2,Z x)) := hH.comp (measurable_snd.prodMk hZ)
    rw [lintegral_lintegral_swap (μ := μ) (ν := L) (f := fun z τ => H (τ,Z (z,τ))) hm.aemeasurable]
    refine lintegral_congr_ae ?_
    filter_upwards [hlaw] with τ hτ
    rw [← hτ]
    exact (lintegral_map (f := fun x => H (τ,x)) (hH.comp measurable_prodMk_left) (hZt τ)).symm
  -- the velocity along the limit
  let v (l : ℕ) (z : Grid) (τ : ℝ) : ℝ := c τ (Z (z,τ)) l
  have hvm (l) : Measurable (fun x : Grid × ℝ => v l x.1 x.2) := (S.comp_meas l).comp (measurable_snd.prodMk hZ)
  have hvz (l) (z) : Measurable (v l z) := (hvm l).comp measurable_prodMk_left
  have hvfin (l) : ∀ᵐ z ∂μ, (∫⁻ τ, ENNReal.ofReal |v l z τ| ∂L) < ⊤ := by
    refine ae_lt_top (hvm l).abs.ennreal_ofReal.lintegral_prod_right' ?_
    have := hmean (H := fun p => ENNReal.ofReal |c p.1 p.2 l|) (S.comp_meas l).abs.ennreal_ofReal
    exact (this.trans_lt (S.fin l)).ne
  have hvint (l) (z) (h : (∫⁻ τ, ENNReal.ofReal |v l z τ| ∂L) < ⊤) : Integrable (v l z) L := by
    refine ⟨(hvz l z).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    exact h
  -- the equation at rational times
  have heq (l : ℕ) (r r' : ℚ) (h0 : (0:ℝ) ≤ r) (hr : r ≤ r') (hrT : (r':ℝ) ≤ T) : ∀ᵐ z ∂μ, z (r',l) - z (r,l) = ∫ τ in Ioc (r:ℝ) r', v l z τ := by
    have hsub : Ioc (r:ℝ) r' ⊆ Ioc 0 T := Ioc_subset_Ioc h0 hrT
    have hrestr : (volume.restrict (Ioc (r:ℝ) r')) ≤ L := Measure.restrict_mono hsub le_rfl
    let Φ (z : Grid) : ℝ := ∫ τ in Ioc (r:ℝ) r', v l z τ
    have hΦ : Measurable Φ := (StronglyMeasurable.integral_prod_right (f := fun z τ => v l z τ) (hvm l).stronglyMeasurable).measurable
    let E (z : Grid) : ℝ := near1 (z (r',l) - z (r,l) - Φ z)
    have hdiff : Measurable (fun z : Grid => z (r',l) - z (r,l)) := (measurable_pi_apply (r',l)).sub (measurable_pi_apply (r,l))
    have hEm : Measurable E := near1_cont.measurable.comp (hdiff.sub hΦ)
    have hEi : Integrable E μ := Integrable.of_bound hEm.aestronglyMeasurable 1 (ae_of_all _ fun z => near1_bd _)
    have hE (a : ℝ) (ha : 0 < a) : (∫ z, E z ∂μ) ≤ 2*a := by
      obtain ⟨i,hi⟩ := hD l a ha
      obtain ⟨hg,C,hC⟩ := hG i
      let Γ (z : Grid) : ℝ := ∫ τ in Ioc (r:ℝ) r', G i (τ,first (M i) (Z (z,τ)))
      have hgm : Measurable (fun x : Grid × ℝ => G i (x.2,first (M i) (Z x))) :=
        hg.continuous.measurable.comp (measurable_snd.prodMk ((first_cont _).measurable.comp hZ))
      have hΓ : Measurable Γ := (StronglyMeasurable.integral_prod_right (f := fun z τ => G i (τ,first (M i) (Z (z,τ)))) hgm.stronglyMeasurable).measurable
      have h₁ : (∫ z, near1 (z (r',l) - z (r,l) - Γ z) ∂μ) ≤ a := by
        refine le_of_forall_pos_le_add fun δ hδ => ?_
        obtain ⟨N₀,hN₀⟩ := W.riem_le S hG hl hp i l h0 hr hrT ha.le hi hδ
        have hlim : Tendsto (fun j => ∫ z, near1 (z (r',l) - z (r,l) - riem G i (q j) r r' z) ∂μ) atTop (𝓝 (∫ z, near1 (z (r',l) - z (r,l) - Γ z) ∂μ)) := by
          refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun j => ?_) (integrable_const _) (fun j => ae_of_all _ fun z => near1_bd _) ?_
          · exact (near1_cont.measurable.comp (hdiff.sub (riem_cont hG i (q j) r r').measurable)).aestronglyMeasurable
          · filter_upwards [hzt] with z hz
            refine (near1_cont.tendsto _).comp (tendsto_const_nhds.sub ?_)
            refine tendsto_integral_of_dominated_convergence (fun _ => C) (fun j => ?_) (integrable_const _) (fun j => ae_of_all _ fun τ => hC _) ?_
            · have : Measurable (fun τ : ℝ => row (walk (q j) τ) z) :=
                (walk_meas (q j)).comp (f := fun τ : ℝ => (z,τ)) (measurable_const.prodMk measurable_id)
              exact (hg.continuous.measurable.comp (measurable_id.prodMk ((first_cont _).measurable.comp this))).aestronglyMeasurable
            · filter_upwards [ae_mono hrestr hz] with τ hτ
              exact (hg.continuous.tendsto _).comp (tendsto_const_nhds.prodMk_nhds (((first_cont _).tendsto _).comp hτ))
        exact le_of_tendsto hlim ((hq.tendsto_atTop.eventually (eventually_ge_atTop N₀)).mono fun j hj => hN₀ _ hj)
      have h₂ : (∫ z, near1 (Γ z - Φ z) ∂μ) ≤ a := by
        refine real_of_lintegral (f := fun z => near1 (Γ z - Φ z)) (near1_cont.measurable.comp (hΓ.sub hΦ)) (fun _ => near1_nn _) (fun _ => near1_le _) ha.le ?_
        have h₃ := hmean (H := fun p => ENNReal.ofReal |c p.1 p.2 l - G i (p.1,first (M i) p.2)|)
          ((S.comp_meas l).sub (hg.continuous.measurable.comp (measurable_fst.prodMk ((first_cont _).measurable.comp measurable_snd)))).abs.ennreal_ofReal
        refine (lintegral_mono_ae ?_).trans (h₃.le.trans hi)
        filter_upwards [hvfin l] with z hz
        have i₁ := (hvint l z hz).mono_measure hrestr
        have i₂ : Integrable (fun τ => G i (τ,first (M i) (Z (z,τ)))) (volume.restrict (Ioc (r:ℝ) r')) :=
          Integrable.of_bound (hgm.comp measurable_prodMk_left).aestronglyMeasurable C (ae_of_all _ fun τ => hC _)
        have e : Γ z - Φ z = ∫ τ in Ioc (r:ℝ) r', (G i (τ,first (M i) (Z (z,τ))) - v l z τ) := (integral_sub i₂ i₁).symm
        refine (ENNReal.ofReal_le_ofReal (near1_abs _)).trans ?_
        rw [e]
        have h₄ := enorm_integral_le_lintegral_enorm (μ := volume.restrict (Ioc (r:ℝ) r')) (fun τ => G i (τ,first (M i) (Z (z,τ))) - v l z τ)
        simp only [Real.enorm_eq_ofReal_abs] at h₄
        refine h₄.trans ((lintegral_mono_set hsub).trans (lintegral_mono fun τ => ?_))
        rw [abs_sub_comm]
      have i₃ : Integrable (fun z => near1 (z (r',l) - z (r,l) - Γ z)) μ :=
        Integrable.of_bound (near1_cont.measurable.comp (hdiff.sub hΓ)).aestronglyMeasurable 1 (ae_of_all _ fun z => near1_bd _)
      have i₄ : Integrable (fun z => near1 (Γ z - Φ z)) μ :=
        Integrable.of_bound (near1_cont.measurable.comp (hΓ.sub hΦ)).aestronglyMeasurable 1 (ae_of_all _ fun z => near1_bd _)
      have h₅ : (∫ z, E z ∂μ) ≤ ∫ z, (near1 (z (r',l) - z (r,l) - Γ z) + near1 (Γ z - Φ z)) ∂μ := by
        refine integral_mono hEi (i₃.add i₄) fun z => ?_
        have := near1_add (z (r',l) - z (r,l) - Γ z) (Γ z - Φ z)
        rw [sub_add_sub_cancel] at this
        exact this
      rw [integral_add i₃ i₄] at h₅
      linarith
    have hE0 : (∫ z, E z ∂μ) = 0 := by
      refine le_antisymm (le_of_forall_pos_le_add fun δ hδ => ?_) (integral_nonneg fun z => near1_nn _)
      have := hE (δ/2) (by positivity)
      linarith
    have h₀ := (integral_eq_zero_iff_of_nonneg (fun z => near1_nn _) hEi).mp hE0
    filter_upwards [h₀] with z hz
    exact sub_eq_zero.mp (near1_zero hz)
  -- the continuous version
  let A : Set Grid := {z | ∀ l, (∫⁻ τ, ENNReal.ofReal |v l z τ| ∂L) < ⊤}
  have hA : MeasurableSet A := by
    simp only [A,ofPred_forall]
    exact MeasurableSet.iInter fun l => measurableSet_lt (hvm l).abs.ennreal_ofReal.lintegral_prod_right' measurable_const
  have hAae : ∀ᵐ z ∂μ, z ∈ A := ae_all_iff.mpr hvfin
  let Y (z : Grid) (t : ℝ) (l : ℕ) : ℝ := A.indicator (fun z => z (0,l) + ∫ τ in Ioc 0 t, v l z τ) z
  have hYc (z) : ContinuousOn (Y z) (Icc 0 T) := by
    refine continuousOn_pi.mpr fun l => ?_
    by_cases hz : z ∈ A
    · simp only [Y,indicator_of_mem hz]
      have hi : IntegrableOn (v l z) (Icc 0 T) := (integrableOn_Icc_iff_integrableOn_Ioc (enorm_ne_top)).mpr (hvint l z (hz l))
      exact continuousOn_const.add (intervalIntegral.continuousOn_primitive hi)
    · simp only [Y,indicator_of_notMem hz]
      exact continuousOn_const
  have hYm (t) : Measurable (fun z => Y z t) := by
    refine measurable_pi_iff.mpr fun l => Measurable.indicator ((measurable_pi_apply _).add ?_) hA
    exact (StronglyMeasurable.integral_prod_right (f := fun z τ => v l z τ) (hvm l).stronglyMeasurable).measurable
  have hYr : ∀ᵐ z ∂μ, ∀ r : ℚ, (r:ℝ) ∈ Icc 0 T → Y z r = row r z := by
    have h₁ : ∀ᵐ z ∂μ, ∀ (r : ℚ) (l : ℕ), (r:ℝ) ∈ Icc 0 T → z (r,l) - z (0,l) = ∫ τ in Ioc (0:ℝ) r, v l z τ := by
      refine ae_all_iff.mpr fun r => ae_all_iff.mpr fun l => ?_
      by_cases hr : (r:ℝ) ∈ Icc 0 T
      · have := heq l 0 r (by simp) (by exact_mod_cast hr.1) hr.2
        filter_upwards [this] with z hz _
        rw [hz]
        simp
      · exact ae_of_all _ fun z h => absurd h hr
    filter_upwards [h₁,hAae] with z hz hzA r hr
    funext l
    simp only [Y,indicator_of_mem hzA,row]
    rw [← hz r l hr]
    ring
  have hYZ : ∀ᵐ z ∂μ, ∀ᵐ τ ∂L, Y z τ = Z (z,τ) := by
    filter_upwards [hYr,hzt] with z hz hzt'
    filter_upwards [hzt',ae_restrict_mem measurableSet_Ioc] with τ hτ hτ'
    have hτ₀ : τ ∈ Icc 0 T := ⟨hτ'.1.le,hτ'.2⟩
    have h₁ : Tendsto (fun j => Y z (walk (q j) τ)) atTop (𝓝 (Y z τ)) :=
      (hYc z τ hτ₀).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨(walk_limit τ).comp hq.tendsto_atTop,Eventually.of_forall fun j => walk_mem _ hτ₀⟩)
    exact tendsto_nhds_unique (h₁.congr fun j => hz _ (walk_mem _ hτ₀)) hτ
  refine ⟨Grid,inferInstance,μ,Y,inferInstance,hYc,fun t _ => hYm t,fun t ht => ?_,?_⟩
  · have ht₀ : t ∈ Icc 0 T := ⟨ht.1.le,ht.2.le⟩
    refine law_by_limit S (f := fun j z => row (walk j t) z) (fun j => (row_cont _).measurable) (hYm t) (u := fun j => walk j t)
      (fun j => walk_mem _ ht₀) ht₀ (walk_limit t) (fun j => ?_) ?_
    · have := hrow (walk j t)
      rwa [hold_walk _ ht₀] at this
    · filter_upwards [hYr] with z hz
      have h₁ : Tendsto (fun j => Y z (walk j t)) atTop (𝓝 (Y z t)) :=
        (hYc z t ht₀).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨walk_limit t,Eventually.of_forall fun j => walk_mem _ ht₀⟩)
      exact h₁.congr fun j => hz _ (walk_mem _ ht₀)
  · filter_upwards [hYZ,hAae] with z hz hzA l
    have hi := hvint l z (hzA l)
    have he : (fun τ => c τ (Y z τ) l) =ᵐ[L] v l z := hz.mono fun τ hτ => by simp only [v,hτ]
    refine ⟨hi.congr he.symm,fun s t hs hst ht => ?_⟩
    have hsub : Ioc s t ⊆ Ioc 0 T := Ioc_subset_Ioc hs ht
    have h₁ : (∫ τ in Ioc s t, c τ (Y z τ) l) = ∫ τ in Ioc s t, v l z τ :=
      integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hsub he)
    have hi' : IntegrableOn (v l z) (Ioc 0 T) := hi
    rw [h₁]
    simp only [Y,indicator_of_mem hzA]
    have h₂ : (∫ τ in Ioc 0 t, v l z τ) = (∫ τ in Ioc 0 s, v l z τ) + ∫ τ in Ioc s t, v l z τ := by
      rw [← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc (hi'.mono_set (Ioc_subset_Ioc le_rfl (hst.trans ht))) (hi'.mono_set hsub),
        Ioc_union_Ioc_eq_Ioc hs hst]
    rw [h₂]
    ring

/-- The second half of the superposition principle: the limit of the approximating curves. -/
theorem limiting : Limiting := by
  intro A T hT ν c hν hc hfin heq
  have S : Stream T ν c := ⟨hT,hν,hc,hfin,heq⟩
  obtain ⟨M,G,hG,hD⟩ := S.list
  choose Ω mΩ ρ X V W using fun n => swarm_exists A S hG n
  have W' : Swarms T ν c M G ρ X V := W
  obtain ⟨P,p,hp,hl⟩ := W'.extract hT.le
  exact W'.finish S hG hD hl hp

end Kinetic.Super
end
