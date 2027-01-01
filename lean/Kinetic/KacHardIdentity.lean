module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacHardRelax
public import Kinetic.RadialTransfer
public import Kinetic.NoCutCore

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac.Hard
open Weak Tail

/-! The H-theorem from the particles: the inequality from the time zero on comes from the particles, the equality
from the chain rule at positive times. -/

variable {γ A : ℝ} {b : ℝ → ℝ} {f₀ : Density} {f : Path}

theorem production_same (B : Kernel) {f g : Density} (h : f =ᵐ[volume] g) : productionB B f = productionB B g := by
  unfold productionB
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [Radial.collision_congr h] with z hz
  rw [hz.1,hz.2]

/-- A density with a finite relative entropy has a finite entropy. -/
theorem finite_of_relative {u : Vel} {θ : ℝ} (hθ : 0 < θ) {g : Density} (hg : Admissible g)
    (hs : SameMoments g (maxwellian 1 u θ)) (h : (∫⁻ v, relativePoint (g v) (maxwellian 1 u θ v)) < ⊤) : EntropyFinite g := by
  obtain ⟨hM,_,hp⟩ := maxwell_state u hθ
  obtain ⟨h₁,_,_⟩ := log_mean hθ hg hs
  let F (v : Vel) := maxwellian 1 u θ v * InformationTheory.klFun (g v / maxwellian 1 u θ v)
  have hF0 (v) : 0 ≤ F v := mul_nonneg (hp v).le (InformationTheory.klFun_nonneg (div_nonneg (hg.2.1 v) (hp v).le))
  have hFm : Measurable F := hM.1.mul (InformationTheory.measurable_klFun.comp (hg.1.div hM.1))
  have hFi : Integrable F := by
    refine ⟨hFm.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hF0)]
    refine lt_of_eq_of_lt (lintegral_congr fun v => ?_) h
    rw [relativePoint,if_neg (hp v).ne']
  have e (v) : F v + g v * Real.log (maxwellian 1 u θ v) + g v - maxwellian 1 u θ v = g v * Real.log (g v) := by
    have hm := (hp v).ne'
    simp only [F,InformationTheory.klFun]
    by_cases h0 : g v = 0
    · simp [h0]
    · rw [Real.log_div h0 hm]
      field_simp
      ring
  exact (((hFi.add h₁).add hg.2.2.1).sub hM.2.2.1).congr (ae_of_all _ e)

/-- The laws in the limit of particle systems are carried by solutions of the class `S`. -/
def Draws (γ : ℝ) (K : Dynamics) (S : SolClass) (f₀ : Density) : Prop :=
  ∀ (P : ℝ → ProbabilityMeasure Cloud), ContinuousOn P (Ici 0) → ∀ μ₀ : Cloud,
    (μ₀ : Measure Vel) = densityLaw f₀ → (P 0 : Measure Cloud) = Measure.dirac μ₀ →
    (∀ t ≥ 0, ∀ᵐ μ : Cloud ∂(P t : Measure Cloud), (μ : Measure Vel) ≪ volume ∧ warmth μ ≤ ENNReal.ofReal (energy f₀)) →
    (∫⁻ t in Ioi (0:ℝ), ∫⁻ μ, prodD γ K (dens μ) ∂(P t : Measure Cloud)) < ⊤ →
    (∀ (m : ℕ) (ψ : (Fin m → ℝ) → ℝ) (φ : Fin m → Density), ContDiff ℝ 1 ψ → (∀ i, IsTest (φ i)) →
      ∀ s t, 0 ≤ s → s ≤ t → (∫ μ, cyl ψ φ μ ∂(P t : Measure Cloud)) - (∫ μ, cyl ψ φ μ ∂(P s : Measure Cloud)) =
        ∫ τ in Ioc s t, ∫ μ, fderiv ℝ ψ (fun i => avg (φ i) μ) (fun i => pairing γ K (φ i) (dens μ)) ∂(P τ : Measure Cloud)) →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ρ : Measure Ω) (X : Ω → ℝ → Cloud), IsProbabilityMeasure ρ ∧
      Measurable (Function.uncurry X) ∧ (∀ t ≥ 0, ρ.map (fun ω => X ω t) = P t) ∧
      ∀ᵐ ω ∂ρ, (∀ t ≥ 0, (X ω t : Measure Vel) ≪ volume ∧ warmth (X ω t) ≤ ENNReal.ofReal (energy f₀)) ∧
        S (fun t => dens (X ω t))

/-- The inequality in the H-theorem from the time zero on. -/
def Falls (B : Kernel) (f₀ : Density) (f : Path) : Prop :=
  ∀ t ≥ 0, (∫⁻ v, relativePoint (f t v) (associated f₀ v)) + (∫⁻ τ in Ioc 0 t, productionB B (f τ)) ≤
    ENNReal.ofReal (entropy f₀ - entropy (associated f₀))

/-- The particles give the inequality, if only one solution belongs to the initial state. -/
theorem falls_of_particles {S : SolClass} {n : ℕ → ℕ} {B : ℕ → Kernel} {P : ∀ k, ℝ → Law (n k + 2)}
    (M : Motor γ (.boltzmann b) (associated f₀) B P) (h0 : Starts f₀ (fun k => P k 0))
    (hr : Draws γ (.boltzmann b) S f₀) (huniq : ∀ g, S g → ∀ t ≥ 0, g t =ᵐ[volume] f t) : Falls (power γ b) f₀ f := by
  obtain ⟨u,θ,hθ,eg,-,-,-⟩ := associated_state h0.state
  let g := maxwellian 1 u θ
  have hH (k) : Herd (B k) g (P k) := by have := M.herd k; rwa [eg] at this
  obtain ⟨C,hC,hL⟩ := h0.level hθ eg
  obtain ⟨p,hp,Q,hQc,hQw,hQl⟩ := M.converge hC (fun k => by rw [eg]; exact hL k)
  let μ₀ := seed f₀ h0.state
  have hQ0 : (Q 0 : Measure Cloud) = Measure.dirac μ₀ := by
    have := tendsto_nhds_unique (hQl 0 le_rfl) (h0.point.comp hp.tendsto_atTop)
    rw [this]; rfl
  have hmany := M.many.comp hp.tendsto_atTop
  have hdens (t : ℝ) (ht : t ≥ 0) := limit_density hθ hmany (fun k => (hH (p k)).sym t ht)
    (fun k => (herd_sober (hH (p k)) (hL (p k)) ht).level.1) (hQl t ht)
  have hac (t : ℝ) (ht : t ≥ 0) : ∀ᵐ μ : Cloud ∂(Q t : Measure Cloud), (μ : Measure Vel) ≪ volume ∧ warmth μ ≤ ENNReal.ofReal (energy f₀) := by
    filter_upwards [hdens t ht,sharp_warmth h0 hH hp.tendsto_atTop ht (hQl t ht)] with μ h₁ h₂
    exact ⟨h₁.2.1,h₂⟩
  let d (k : ℕ) (τ : ℝ) := productionN (B (p k)) (P (p k) τ)
  have hdm (k) : Measurable (d k) := productionN_meas (M.bmeas _) (hH (p k)).meas
  let Dq (τ : ℝ) := ∫⁻ μ, productionB (power γ b) (dens μ) ∂(Q τ : Measure Cloud)
  have hlow (τ : ℝ) (hτ : 0 ≤ τ) : Dq τ ≤ liminf (fun k => d k τ) atTop := M.lower p hp τ hτ (Q τ) (hQl τ hτ)
  have hDq : (∫⁻ τ in Ioi (0:ℝ), Dq τ) < ⊤ := by
    have h₁ : (∫⁻ τ in Ioi (0:ℝ), Dq τ) ≤ liminf (fun k => ∫⁻ τ in Ioi (0:ℝ), d k τ) atTop :=
      (setLIntegral_mono' measurableSet_Ioi fun τ hτ => hlow τ (le_of_lt hτ)).trans (lintegral_liminf_le hdm)
    refine (h₁.trans (liminf_le_of_frequently_le' (Eventually.of_forall fun k => ?_).frequently)).trans_lt (ENNReal.ofReal_lt_top (r := C))
    exact half_le fun T hT => spent (hH (p k)) (hL (p k)) le_rfl hT
  have heq := M.equation p hp Q hQl (energy f₀) hac fun T _ => (lintegral_mono_set Ioc_subset_Ioi_self).trans_lt hDq
  obtain ⟨Ω,mΩ,ρ,X,hρ,hX,hXl,hXg⟩ := hr Q hQc μ₀ rfl hQ0 hac hDq heq
  have hXt (t : ℝ) : Measurable (fun ω => X ω t) := hX.comp measurable_prodMk_right
  have hsame (t : ℝ) (ht : 0 ≤ t) : ∀ᵐ ω ∂ρ, dens (X ω t) =ᵐ[volume] f t := hXg.mono fun ω h => huniq _ h.2 t ht
  have hDf (τ : ℝ) (hτ : 0 ≤ τ) : productionB (power γ b) (f τ) = Dq τ := by
    change _ = ∫⁻ μ, productionB (power γ b) (dens μ) ∂(Q τ : Measure Cloud)
    have hm : Measurable (fun μ : Cloud => productionB (power γ b) (dens μ)) := M.dmeas
    rw [← hXl τ hτ,lintegral_map hm (hXt τ),lintegral_congr_ae ((hsame τ hτ).mono fun ω h => production_same (power γ b) h)]
    simp
  have hrel (t : ℝ) (ht : 0 ≤ t) : (∫⁻ v, relativePoint (f t v) (g v)) ≤ liminf (fun k => relativeN (P (p k) t) g) atTop := by
    refine le_trans ?_ (entropy_lower_dual hθ hmany (fun k => (hH (p k)).sym t ht) (hQl t ht))
    have h₁ : ∀ᵐ ω ∂ρ, (∫⁻ v, relativePoint (dens (X ω t) v) (g v)) ≤ rough g (X ω t) := by
      have := hdens t ht
      rw [← hXl t ht] at this
      exact (ae_of_ae_map (hXt t).aemeasurable this).mono fun ω h => h.2.2
    rw [← hXl t ht,lintegral_map (rough_meas g) (hXt t)]
    calc (∫⁻ v, relativePoint (f t v) (g v)) = ∫⁻ _ : Ω, (∫⁻ v, relativePoint (f t v) (g v)) ∂ρ := by simp
      _ ≤ _ := by
        refine lintegral_mono_ae ?_
        filter_upwards [h₁,hsame t ht] with ω h₂ h₃
        refine le_trans (le_of_eq (lintegral_congr_ae (h₃.mono fun v hv => ?_))) h₂
        simp only [hv]
  intro t ht
  rw [eg]
  have h₁ : (∫⁻ τ in Ioc 0 t, productionB (power γ b) (f τ)) ≤ liminf (fun k => ∫⁻ τ in Ioc 0 t, d k τ) atTop := by
    refine (setLIntegral_mono' measurableSet_Ioc fun τ hτ => ?_).trans (lintegral_liminf_le hdm)
    rw [hDf τ hτ.1.le]
    exact hlow τ hτ.1.le
  refine (add_le_add (hrel t ht) h₁).trans ((ENNReal.le_liminf_add _ _).trans ?_)
  refine (liminf_le_liminf (Eventually.of_forall fun k => (hH (p k)).drop 0 t le_rfl ht)).trans (le_of_eq ?_)
  have h₂ : Tendsto (fun k => relativeN (P (p k) 0) g) atTop (𝓝 (ENNReal.ofReal (entropy f₀ - entropy g))) := by
    refine ((ENNReal.continuous_ofReal.tendsto _).comp ((h0.relative_limit hθ eg).comp hp.tendsto_atTop)).congr fun k => ?_
    exact (relative_formula (u := u) hθ ((hH (p k)).sym 0 le_rfl) (h0.fin (p k))).1.symm
  exact h₂.liminf_eq

/-- The weak form of the equation for a conservative solution. -/
theorem tested_path (h : Free.Ample γ b A) {M c : ℝ} (hf : conservative (power γ b) f₀ f)
    (hs : ∀ t ≥ 0, Admissible (f t) ∧ mass (f t) + energy (f t) ≤ M) {φ : Density} (hφ : Measurable φ) (hc : ∀ v, |φ v| ≤ c)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    (∫ v, φ v * f y v) - (∫ v, φ v * f x v) = ∫ τ in Ioc x y, pairingB γ b φ (f τ) := by
  obtain ⟨_,hfm,_,heq⟩ := hf
  have hy := hx.trans hxy
  have hmono : volume.restrict (Ioc x y) ≤ volume.restrict (Ioc 0 y) := Measure.restrict_mono (Ioc_subset_Ioc_left hx) le_rfl
  have hjs : Integrable (fun p : ℝ × Vel => φ p.2 * hardQ (power γ b) (f p.1) p.2) ((volume.restrict (Ioc x y)).prod volume) :=
    ((Free.hard_path h hfm hs y).mono_measure (Measure.prod_mono hmono le_rfl)).bdd_mul (c := c)
      (hφ.comp measurable_snd).aestronglyMeasurable (ae_of_all _ fun p => hc _)
  rw [← integral_sub (bounded_int (hs y hy).1.2.2.1 hφ hc) (bounded_int (hs x hx).1.2.2.1 hφ hc)]
  have h₁ : (∫ τ in Ioc x y, pairingB γ b φ (f τ)) = ∫ τ in Ioc x y, ∫ v, φ v * hardQ (power γ b) (f τ) v :=
    setIntegral_congr_fun measurableSet_Ioc fun τ hτ => Free.hard_pairing h (hs τ (hx.trans hτ.1.le)).1 hφ hc
  rw [h₁,integral_integral_swap (f := fun τ v => φ v * hardQ (power γ b) (f τ) v) hjs]
  refine integral_congr_ae ?_
  filter_upwards [heq x hx,heq y hy] with v h₂ h₃
  rw [integral_const_mul]
  have h₄ : (∫ τ in Ioc 0 y, hardQ (power γ b) (f τ) v) = (∫ τ in Ioc 0 x, hardQ (power γ b) (f τ) v) +
      ∫ τ in Ioc x y, hardQ (power γ b) (f τ) v := by
    rw [← Ioc_union_Ioc_eq_Ioc hx hxy]
    exact setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc h₂.1 (h₃.1.mono_set (Ioc_subset_Ioc_left hx))
  rw [← h₂.2,← h₃.2] at h₄
  linear_combination φ v * h₄

/-- A path of densities as a curve of measures. -/
theorem curve_of_path (hfm : Measurable (Function.uncurry f)) (hs : ∀ t ≥ 0, Admissible (f t) ∧ mass (f t) = 1) :
    ∃ X : ℝ → Cloud, Measurable X ∧ ∀ t ≥ 0, (X t : Measure Vel) = densityLaw (f t) ∧ dens (X t) =ᵐ[volume] f t := by
  have hp (t : ℝ) := hs (max t 0) (le_max_right _ _)
  let X (t : ℝ) : Cloud := ⟨densityLaw (f (max t 0)),densityLaw_prob (hp t).1 (hp t).2⟩
  refine ⟨X,?_,fun t ht => ?_⟩
  · refine Measurable.subtype_mk (Measure.measurable_of_measurable_coe _ fun s hs' => ?_)
    have h₁ : Measurable fun p : ℝ × Vel => ENNReal.ofReal (f (max p.1 0) p.2) :=
      (hfm.comp ((measurable_fst.max measurable_const).prodMk measurable_snd)).ennreal_ofReal
    have h₂ : (fun t => densityLaw (f (max t 0)) s) = fun t => ∫⁻ v in s, ENNReal.ofReal (f (max t 0) v) :=
      funext fun t => withDensity_apply _ hs'
    rw [h₂]
    exact h₁.lintegral_prod_right'
  · have h₁ : (X t : Measure Vel) = densityLaw (f t) := by
      change densityLaw (f (max t 0)) = _
      rw [max_eq_left ht]
    exact ⟨h₁,dens_of (hs t ht).1.1 (hs t ht).1.2.1 h₁⟩

/-- The energy of a state as an integral. -/
theorem energy_mass {g : Density} (hg : Admissible g) : (∫⁻ v, ENNReal.ofReal (‖v‖^2 * g v)) = ENNReal.ofReal (energy g) :=
  (ofReal_integral_eq_lintegral_ofReal hg.2.2.2 (ae_of_all _ fun v => mul_nonneg (sq_nonneg _) (hg.2.1 v))).symm

/-- The entropy identity from the time zero on, for one solution: the inequality is known from the time zero on,
the equality follows from the chain rule at positive times, where the moments of the order `2+γ` are finite. -/
theorem balance_of_falls (hh : Kinetic.Hard γ b) (hc : NoCut.HardChain γ b) (h0 : ProbState f₀) (hf : Kept γ b f₀ f)
    (hmo : ∀ t ≥ 0, momentum (f t) = momentum f₀)
    (hmt : ∀ s t, 0 < s → s < t → (∫⁻ τ in Ioc s t, ∫⁻ v, ENNReal.ofReal (‖v‖^(2+γ) * f τ v)) < ⊤)
    (hfall : Falls (power γ b) f₀ f) : ∀ T > 0, Balance f (productionB (power γ b) ∘ f) T := by
  obtain ⟨A,hA⟩ := Free.ample_of_hard hh
  obtain ⟨u,hθ,hass,hsm,-⟩ := maxwell_of h0
  let m := maxwellian 1 u (heat f₀)
  obtain ⟨hcons,hen⟩ := hf
  obtain ⟨hd,hfm,hst,-⟩ := id hcons
  have hadm (t : ℝ) (ht : t ≥ 0) : Admissible (f t) := (hst t ht).1
  have hsame (t : ℝ) (ht : t ≥ 0) : SameMoments (f t) m :=
    ⟨by rw [(hst t ht).2.1,← hsm.1,h0.2.1],by rw [hmo t ht]; exact hsm.2.1,by rw [hen t ht]; exact hsm.2.2⟩
  have hfin (t : ℝ) (ht : t ≥ 0) : EntropyFinite (f t) := by
    refine finite_of_relative hθ (hadm t ht) (hsame t ht) ?_
    have := hfall t ht
    rw [hass] at this
    exact (le_self_add.trans this).trans_lt ENNReal.ofReal_lt_top
  let D (τ : ℝ) := productionB (power γ b) (f τ)
  have hDf (t : ℝ) (ht : t ≥ 0) : (∫⁻ τ in Ioc 0 t, D τ) < ⊤ := (le_add_self.trans (hfall t ht)).trans_lt ENNReal.ofReal_lt_top
  have hent0 : entropy (f 0) = entropy f₀ := integral_congr_ae (hd.mono fun v hv => by simp only [hv])
  have hup (t : ℝ) (ht : t ≥ 0) : entropy (f t) + (∫⁻ τ in Ioc 0 t, D τ).toReal ≤ entropy f₀ := by
    have h₁ := hfall t ht
    obtain ⟨h₂,h₃⟩ := relative_one hθ (hadm t ht) (hfin t ht) (hsame t ht)
    have h₄ := (relative_one hθ h0.1 h0.2.2 hsm).2
    rw [hass,h₂,← ENNReal.ofReal_toReal (hDf t ht).ne,← ENNReal.ofReal_add h₃ ENNReal.toReal_nonneg] at h₁
    have := (ENNReal.ofReal_le_ofReal_iff h₄).mp h₁
    linarith
  -- the equality at positive times
  obtain ⟨X,hX,hXf⟩ := curve_of_path hfm fun t ht => ⟨hadm t ht,(hst t ht).2.1⟩
  have hac (t : ℝ) (ht : t ≥ 0) : (X t : Measure Vel) ≪ volume := by
    rw [(hXf t ht).1]
    exact withDensity_absolutelyContinuous _ _
  have hentX (t : ℝ) (ht : t ≥ 0) : entropy (dens (X t)) = entropy (f t) :=
    integral_congr_ae ((hXf t ht).2.mono fun v hv => by simp only [hv])
  have hDX {s : ℝ} (hs : 0 ≤ s) (t : ℝ) : (∫⁻ τ in Ioc s t, productionB (power γ b) (dens (X τ))) = ∫⁻ τ in Ioc s t, D τ :=
    setLIntegral_congr_fun measurableSet_Ioc fun τ hτ => production_same _ (hXf τ (hs.trans hτ.1.le)).2
  have hfinX (t : ℝ) (ht : t ≥ 0) : EntropyFinite (dens (X t)) :=
    (hfin t ht).congr ((hXf t ht).2.mono fun v hv => by simp only [hv])
  have hchain (s t : ℝ) (hs : 0 < s) (hst' : s < t) : entropy (f t) + (∫⁻ τ in Ioc s t, D τ).toReal = entropy (f s) := by
    have ht := hs.trans hst'
    have h₁ := hc X hX (energy f₀) (fun τ hτ => ?_) ?_ s t hs.le hst' ?_ ?_ ?_ (hac s hs.le) (hfinX s hs.le) (hac t ht.le) (hfinX t ht.le)
    · rwa [hentX t ht.le,hentX s hs.le,hDX hs.le] at h₁
    · obtain ⟨a₁,a₂,-⟩ := hst τ hτ
      have : X τ = ⟨densityLaw (f τ),densityLaw_prob a₁ a₂⟩ := Subtype.ext (hXf τ hτ).1
      rw [this,← hen τ hτ,← energy_mass a₁]
      change (∫⁻ v, ENNReal.ofReal (‖v‖^2) ∂densityLaw (f τ)) ≤ _
      rw [densityLaw,lintegral_withDensity_eq_lintegral_mul _ a₁.1.ennreal_ofReal (by fun_prop)]
      refine lintegral_mono fun v => le_of_eq ?_
      simp only [Pi.mul_apply]
      rw [mul_comm,← ENNReal.ofReal_mul (sq_nonneg _)]
    · filter_upwards [ae_restrict_mem measurableSet_Ici] with τ hτ using hac τ hτ
    · rw [hDX hs.le]
      exact (lintegral_mono_set (Ioc_subset_Ioc_left hs.le)).trans_lt (hDf t ht.le)
    · refine lt_of_eq_of_lt (setLIntegral_congr_fun measurableSet_Ioc fun τ hτ => ?_) (hmt s t hs hst')
      have hτ0 : 0 ≤ τ := hs.le.trans hτ.1.le
      unfold NoCut.gauge
      rw [(hXf τ hτ0).1,densityLaw,lintegral_withDensity_eq_lintegral_mul _ (hadm τ hτ0).1.ennreal_ofReal (by fun_prop)]
      refine lintegral_congr fun v => ?_
      simp only [Pi.mul_apply]
      rw [mul_comm,← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg v) _)]
    · intro φ hφ x y hx hxy hy
      have hx0 : 0 ≤ x := hs.le.trans hx
      obtain ⟨c,hcb⟩ := Weak.test_bound hφ
      have h₂ := tested_path (M := 1 + energy f₀) hA hcons (fun t ht => ⟨hadm t ht,by rw [(hst t ht).2.1,hen t ht]⟩)
        hφ.1.continuous.measurable hcb hx0 hxy.le
      have h₃ (t : ℝ) (ht : t ≥ 0) : avg φ (X t) = ∫ v, φ v * f t v := by
        rw [avg_dens (hac t ht)]
        exact integral_congr_ae ((hXf t ht).2.mono fun v hv => by simp only [hv])
      rw [h₃ y (hx0.trans hxy.le),h₃ x hx0,h₂]
      refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ => ?_
      have := (hXf τ (hx0.trans hτ.1.le)).2
      simp only [pairingB]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [Radial.collision_congr this] with z hz
      simp only [fluxDensity,hz.1,hz.2]
  -- the time zero
  have hzero (t : ℝ) (ht : 0 < t) : entropy f₀ ≤ entropy (f t) + (∫⁻ τ in Ioc 0 t, D τ).toReal := by
    have hx (n : ℕ) : 0 < t/((n:ℝ)+2) := by positivity
    have hxt (n : ℕ) : t/((n:ℝ)+2) < t := div_lt_self ht (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
    have hx0 : Tendsto (fun n : ℕ => t/((n:ℝ)+2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have hL : Tendsto (fun n : ℕ => ∫ v, |f (t/((n:ℝ)+2)) v - f 0 v|) atTop (𝓝 0) :=
      (hst 0 le_rfl).2.2.2.2.comp (tendsto_nhdsWithin_iff.mpr ⟨hx0,Eventually.of_forall fun n => (hx n).le⟩)
    obtain ⟨p,hp,hae⟩ := l1_ae_subseq (fun n => (hadm _ (hx n).le).2.2.1) (hadm 0 le_rfl).2.2.1 hL
    have h₁ := entropy_ae_lower (hadm 0 le_rfl) (fun n => hadm _ (hx (p n)).le) (fun n => hfin _ (hx (p n)).le) hae
      (by simp_rw [hen _ (hx _).le,hen 0 le_rfl]; exact tendsto_const_nhds)
      (C := entropy (f t) + (∫⁻ τ in Ioc 0 t, D τ).toReal) (fun n => by
        rw [← hchain _ t (hx (p n)) (hxt (p n))]
        have := ENNReal.toReal_mono (hDf t ht.le).ne (lintegral_mono_set (μ := volume) (f := D) (Ioc_subset_Ioc_left (hx (p n)).le))
        linarith)
    rw [← hent0]
    exact h₁.2
  intro T _
  refine ⟨fun t ht => hfin t ht.1,fun s t hs hst' _ => ?_⟩
  have ht := hs.trans hst'
  change (∫⁻ τ in Ioc s t, D τ) < ⊤ ∧ entropy (f t) + (∫⁻ τ in Ioc s t, D τ).toReal = entropy (f s)
  refine ⟨(lintegral_mono_set (Ioc_subset_Ioc_left hs)).trans_lt (hDf t ht),?_⟩
  rcases hst'.eq_or_lt with rfl | hlt
  · simp
  rcases hs.eq_or_lt with rfl | hs0
  · rw [hent0]
    exact le_antisymm (hup t ht) (hzero t hlt)
  · exact hchain s t hs0 hlt

theorem draws_hard (sp : Superposition) (hh : Kinetic.Hard γ b) (h0 : ProbState f₀) :
    Draws γ (.boltzmann b) (conservative (power γ b) f₀) f₀ := by
  obtain ⟨A,hA⟩ := Free.ample_of_hard hh
  exact fun Q hQ μ₀ hμ₀ hQ0 hac _ heq => Free.random_hard sp hA h0 Q hQ μ₀ hμ₀ hQ0 hac heq

/-- The entropy identity for the only conservative solution, if a family of particle systems starts from its
initial state. The kernels are all those of Theorem 1.7, with `γ = 0` too. -/
theorem identity_hard (sp : Superposition) (hh : Kinetic.Hard γ b) (hc : NoCut.HardChain γ b) {P : Ensemble} (hI : Initial f₀ P)
    (hP : Master (fun _ => power γ b) P) (hf : Kept γ b f₀ f) (hmo : ∀ t ≥ 0, momentum (f t) = momentum f₀)
    (hmt : ∀ s t, 0 < s → s < t → (∫⁻ τ in Ioc s t, ∫⁻ v, ENNReal.ofReal (‖v‖^(2+γ) * f τ v)) < ⊤)
    (huniq : ∀ g, conservative (power γ b) f₀ g → ∀ t ≥ 0, g t =ᵐ[volume] f t) :
    ∀ T > 0, Balance f (productionB (power γ b) ∘ f) T := by
  have h0 := starts_seq hI tendsto_id
  obtain ⟨u,θ,hθ,hass,-,-,-⟩ := associated_state hI.1
  obtain ⟨C,_,hL⟩ := h0.level hθ hass
  have hmot := Free.free_motor hh hθ tendsto_id (P := fun k => P (k + 2)) (fun k => hP (k + 2) (by omega)) hL
  rw [← hass] at hmot
  exact balance_of_falls hh hc hI.1 hf hmo hmt (falls_of_particles hmot h0 (draws_hard sp hh hI.1) huniq)

theorem steep_of_hard (hh : Kinetic.Hard γ b) : NoCut.Steep γ b :=
  ⟨hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.1,0,le_rfl,two_pos,hh.2.2.2.2⟩

theorem power_split (h0 : 0 ≤ γ) (h1 : γ ≤ 1) {x : ℝ} (hx : 0 ≤ x) : x^(2+γ) ≤ x^2 + x^3 := by
  rcases le_total x 1 with h | h
  · have h₁ : x^(2+γ) ≤ x^(2:ℝ) := Real.rpow_le_rpow_of_exponent_ge' hx h (by norm_num) (by linarith)
    rw [Real.rpow_two] at h₁
    linarith [pow_nonneg hx 3]
  · have h₁ : x^(2+γ) ≤ x^(3:ℝ) := Real.rpow_le_rpow_of_exponent_le h (by linarith)
    have h₂ : x^(3:ℝ) = x^3 := by exact_mod_cast Real.rpow_natCast x 3
    rw [h₂] at h₁
    linarith [sq_nonneg x]

/-- The moments that the chain rule needs, for `γ > 0`. -/
theorem moments_hard (hM : MomentsKept) (hh : Kinetic.Hard γ b) (hγ : 0 < γ) (h0 : ProbState f₀) (hf : Kept γ b f₀ f) :
    ∀ s t, 0 < s → s < t → (∫⁻ τ in Ioc s t, ∫⁻ v, ENNReal.ofReal (‖v‖^(2+γ) * f τ v)) < ⊤ := by
  intro s t hs _
  obtain ⟨C,hC⟩ := hM γ b hγ hh (energy f₀) 3 s hs
  have h₁ (τ : ℝ) (hτ : τ ∈ Ioc s t) : (∫⁻ v, ENNReal.ofReal (‖v‖^(2+γ) * f τ v)) ≤ ENNReal.ofReal (energy f₀) + ENNReal.ofReal C := by
    have hτ0 : 0 ≤ τ := hs.le.trans hτ.1.le
    have ha := (hf.1.2.2.1 τ hτ0).1
    have h₂ := hC f₀ h0 le_rfl f hf τ hτ.1.le
    refine le_trans ?_ (add_le_add (le_of_eq ((energy_mass ha).trans (by rw [hf.2 τ hτ0]))) h₂)
    have hm : Measurable fun v => ENNReal.ofReal (‖v‖^2 * f τ v) := ((measurable_norm.pow_const 2).mul ha.1).ennreal_ofReal
    rw [← lintegral_add_left hm]
    refine lintegral_mono fun v => ?_
    rw [← ENNReal.ofReal_add (mul_nonneg (sq_nonneg _) (ha.2.1 v)) (mul_nonneg (pow_nonneg (norm_nonneg _) _) (ha.2.1 v)),← add_mul]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (power_split hh.1 hh.2.1 (norm_nonneg v)) (ha.2.1 v))
  refine (setLIntegral_mono' measurableSet_Ioc h₁).trans_lt ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,ENNReal.ofReal_lt_top⟩) measure_Ioc_lt_top

/-- The moments that the chain rule needs, for `γ = 0`: the energy is enough. -/
theorem moments_flat (hf : Kept 0 b f₀ f) :
    ∀ s t, 0 < s → s < t → (∫⁻ τ in Ioc s t, ∫⁻ v, ENNReal.ofReal (‖v‖^(2+(0:ℝ)) * f τ v)) < ⊤ := by
  intro s t hs _
  have h₁ (τ : ℝ) (hτ : τ ∈ Ioc s t) : (∫⁻ v, ENNReal.ofReal (‖v‖^(2+(0:ℝ)) * f τ v)) ≤ ENNReal.ofReal (energy f₀) := by
    have hτ0 : 0 ≤ τ := hs.le.trans hτ.1.le
    simp only [add_zero,Real.rpow_two]
    rw [energy_mass (hf.1.2.2.1 τ hτ0).1,hf.2 τ hτ0]
  refine (setLIntegral_mono' measurableSet_Ioc h₁).trans_lt ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Ioc_lt_top

/-- Theorem 1.8 without the published entropy identity. -/
theorem rate_result_two (sp : Superposition) (hU : UniqueKept) (hM : MomentsKept) (hR : RateKept)
    (hc : ∀ γ b, NoCut.Steep γ b → NoCut.HardChain γ b) : thmRate :=
  rate_of sp hU hR fun γ b hγ hγ₁ hb f₀ P hI hP f hf => by
    have hh := two_sided_hard γ b hγ hγ₁ hb
    obtain ⟨A,hcap⟩ := cap_of hγ.le hγ₁ hb
    have hk := kept_of hcap hI.1 hf
    exact identity_hard sp hh (hc γ b (steep_of_hard hh)) hI hP hk (momentum_fixed hcap hI.1 hf)
      (moments_hard hM hh hγ hI.1 hk) fun g hg => hU γ b hγ hh f₀ hI.1 g f (kept_of hcap hI.1 hg) hk

end Kinetic.Kac.Hard
end
