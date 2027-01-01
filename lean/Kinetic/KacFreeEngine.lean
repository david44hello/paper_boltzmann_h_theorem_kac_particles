module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacFreeMove

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac.Free
open Weak

variable {γ A C θ E : ℝ} {b : ℝ → ℝ} {g : Density} {u : Vel} {m : ℕ} {φ : Fin m → Density} {ψ : (Fin m → ℝ) → ℝ}

/-- Without the fast collisions the change of a functional differs by the lost rate. -/
theorem push_split (h : Ample γ b A) (hψ : ContDiff ℝ 1 ψ) (hφ : ∀ i, IsTest (φ i)) (u : Vel) (hθ : 0 < θ) (C : ℝ)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ M : ℕ in atTop, ∀ (n : ℕ) (Q : Law (n+2)), Sober (maxwellian 1 u θ) C Q →
      |push γ b ψ φ Q - (∫ q, Kac.soft γ b M q.1 * shift ψ φ q * before Q q ∂fullLaw n)/2| ≤ ε := by
  obtain ⟨S,hS,hSb⟩ := shift_all hψ hφ
  obtain ⟨hlm,hl0,hlg,hll⟩ := lost_facts h
  obtain ⟨w,_,hW⟩ := push_int h hψ hφ C
  filter_upwards [sober_vanish u hθ C hlm hlg hll (show 0 < ε/(S+1) by positivity)] with M hM n Q hQ
  have hd0 (z : Collision) : 0 ≤ rateAt (power γ b) z - Kac.soft γ b M z := sub_nonneg.mpr (soft_le M z).2
  have hdm : Measurable (fun z => rateAt (power γ b) z - Kac.soft γ b M z) :=
    (rate_meas h.meas).sub (Kac.soft_meas γ h.meas M)
  obtain ⟨i₁,i₂⟩ := rate_before h hQ.sym hdm hd0 (F := lost γ b M) (by
    filter_upwards [pair_norm_pos] with p hp
    obtain ⟨j₁,_⟩ := rate_slice h (norm_pos_iff.mp hp)
    have j₂ : Integrable (fun σ => rateAt (power γ b) (p,σ) - Kac.soft γ b M (p,σ)) sphereLaw :=
      j₁.mono' (hdm.comp measurable_prodMk_left).aestronglyMeasurable (ae_of_all _ fun σ => by
        rw [Real.norm_of_nonneg (hd0 _)]
        exact sub_le_self _ (soft_le M _).1)
    rw [← ofReal_integral_eq_lintegral_ofReal j₂ (ae_of_all _ fun σ => hd0 _)]
    exact le_rfl) (by positivity) (hM n Q hQ)
  obtain ⟨k₁,_,_⟩ := hW n _ Q hQ
  have hsm := shift_meas (n := n) hψ hφ
  have k₂ : Integrable (fun q => Kac.soft γ b M q.1 * shift ψ φ q * before Q q) (fullLaw n) :=
    product_int γ h.meas M hsm hS (hSb n) (before_int hQ.sym).1
  rw [push,← sub_div,← integral_sub k₁ k₂,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),div_le_iff₀ (by norm_num)]
  have := norm_integral_le_of_norm_le (f := fun q : Collision × State n => rateAt (power γ b) q.1 * shift ψ φ q *
    before Q q - Kac.soft γ b M q.1 * shift ψ φ q * before Q q) (i₁.const_mul S) (ae_of_all _ fun q => ?_)
  · rw [Real.norm_eq_abs,integral_const_mul] at this
    refine this.trans ((mul_le_mul_of_nonneg_left i₂ hS).trans ?_)
    rw [mul_div_assoc',div_le_iff₀ (by positivity)]
    nlinarith
  · have hQ0 : 0 ≤ before Q q := hQ.sym.2.1 _
    have hx : rateAt (power γ b) q.1 * shift ψ φ q * before Q q - Kac.soft γ b M q.1 * shift ψ φ q * before Q q =
        shift ψ φ q * ((rateAt (power γ b) q.1 - Kac.soft γ b M q.1) * before Q q) := by ring
    rw [hx,Real.norm_eq_abs,abs_mul,abs_of_nonneg (mul_nonneg (hd0 _) hQ0)]
    exact mul_le_mul_of_nonneg_right (hSb n q) (mul_nonneg (hd0 _) hQ0)

/-- The right side of the weak equation for a density, without the fast collisions. -/
theorem slow_free (h : Ample γ b A) {f : Density} (hf : IsTest f) (E : ℝ) : ∃ w, 0 ≤ w ∧ ∀ μ : Cloud,
    (μ : Measure Vel) ≪ volume → warmth μ ≤ ENNReal.ofReal E →
      |pairingB γ b f (dens μ)| ≤ w ∧ (∀ M, |slow γ b M f μ| ≤ w) ∧
      Tendsto (fun M => slow γ b M f μ) atTop (𝓝 (pairingB γ b f (dens μ))) := by
  obtain ⟨c,hc⟩ := test_bound hf
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc 0)
  let R := 6*A*(1+|E|)^2
  have hR : 0 ≤ R := by
    have := h.nn
    positivity
  refine ⟨(R+R)*(4*c),by positivity,fun μ hμ hE => ?_⟩
  have hwarm : warmth μ < ⊤ := hE.trans_lt ENNReal.ofReal_lt_top
  obtain ⟨ha,hmass,hen⟩ := dens_state hμ hwarm
  have hM : mass (dens μ) + energy (dens μ) ≤ 1+|E| := by
    rw [hmass,hen]
    refine add_le_add le_rfl ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hE).trans ?_)
    rw [ENNReal.toReal_ofReal']
    exact max_le (le_abs_self E) (abs_nonneg E)
  have i₁ := forth_int h ha
  have i₂ := back_int h ha
  have t₁ := forth_total h ha hM
  have t₂ := back_total h ha hM
  let D (z : Collision) := (Hard.forth γ b (dens μ) z + Hard.back γ b (dens μ) z) * (4*c)
  have hDi : Integrable D collisionLaw := (i₁.add i₂).mul_const _
  have hDt : (∫ z, D z ∂collisionLaw) ≤ (R+R)*(4*c) := by
    simp only [D]
    rw [integral_mul_const,integral_add i₁ i₂]
    exact mul_le_mul_of_nonneg_right (add_le_add t₁ t₂) (by positivity)
  have hfd (z : Collision) : |fluxDensity γ b f (dens μ) z| ≤ D z := by
    have e : fluxDensity γ b f (dens μ) z = (Hard.forth γ b (dens μ) z - Hard.back γ b (dens μ) z) * jump f z := by
      simp only [fluxDensity,Hard.forth,Hard.back]
      ring
    rw [e,abs_mul]
    refine mul_le_mul ((abs_sub _ _).trans (le_of_eq ?_)) (jump_bound hc z) (abs_nonneg _)
      (add_nonneg (Hard.forth_nn ha z) (Hard.back_nn ha z))
    rw [abs_of_nonneg (Hard.forth_nn ha z),abs_of_nonneg (Hard.back_nn ha z)]
  have hfm := fluxDensity_meas (γ := γ) h.meas hf ha.1
  have hfi : Integrable (fluxDensity γ b f (dens μ)) collisionLaw := hDi.mono' hfm.aestronglyMeasurable (ae_of_all _ hfd)
  have hbig : 0 ≤ (R+R)*(4*c) := by positivity
  have hgen (F : Collision → ℝ) (hF : ∀ z, |F z| ≤ D z) : |(∫ z, F z ∂collisionLaw)/4| ≤ (R+R)*(4*c) := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 4),div_le_iff₀ (by norm_num)]
    have := (norm_integral_le_of_norm_le (f := F) hDi (ae_of_all _ hF)).trans hDt
    rw [Real.norm_eq_abs] at this
    linarith
  have hind (M : ℕ) (z : Collision) : |(lull γ b M).indicator (fun _ => 1) z * fluxDensity γ b f (dens μ) z| ≤ D z := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (ind_bound _ _)).trans (hfd z)
  refine ⟨hgen _ hfd,fun M => ?_,?_⟩
  · rw [slow_flux γ h.meas hf M hμ hwarm]
    exact hgen _ (hind M)
  · simp only [slow_flux γ h.meas hf _ hμ hwarm]
    refine Tendsto.div_const ?_ 4
    refine tendsto_integral_of_dominated_convergence D (fun M => ((measurable_const.indicator
      (lull_meas h.meas M)).mul hfm).aestronglyMeasurable) hDi (fun M => ae_of_all _ (hind M)) (ae_of_all _ fun z => ?_)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [calm_eventually γ b z] with M hM
    rw [indicator_of_mem hM,one_mul]

/-- The limit of the change of a functional at one time. -/
theorem push_limit (h : Ample γ b A) (hψ : ContDiff ℝ 1 ψ) (hφ : ∀ i, IsTest (φ i)) (hθ : 0 < θ) {n : ℕ → ℕ}
    (hn : Tendsto n atTop atTop) {Q : ∀ k, Law (n k + 2)} (hQ : ∀ k, Sober (maxwellian 1 u θ) C (Q k))
    {R : ProbabilityMeasure Cloud} (hR : Tendsto (fun k => cloudLaw (Q k)) atTop (𝓝 R))
    (hac : ∀ᵐ μ : Cloud ∂(R : Measure Cloud), (μ : Measure Vel) ≪ volume ∧ warmth μ ≤ ENNReal.ofReal E) :
    Tendsto (fun k => push γ b ψ φ (Q k)) atTop
      (𝓝 (∫ μ, fderiv ℝ ψ (means φ μ) (fun i => pairingB γ b (φ i) (dens μ)) ∂(R : Measure Cloud))) := by
  let T := ∫ μ, fderiv ℝ ψ (means φ μ) (fun i => pairingB γ b (φ i) (dens μ)) ∂(R : Measure Cloud)
  let Λ (M : ℕ) := ∫ μ, fderiv ℝ ψ (means φ μ) (fun i => slow γ b M (φ i) μ) ∂(R : Measure Cloud)
  have hcalm (M : ℕ) : Tendsto (fun k => (∫ q, Kac.soft γ b M q.1 * shift ψ φ q * before (Q k) q ∂fullLaw (n k))/2)
      atTop (𝓝 (Λ M)) := by
    have hM : (M:ℝ) ≤ ((M:ℝ≥0∞)).toReal := by simp
    have := calm_limit (γ := γ) h.meas hψ hφ hθ hn (r := fun _ => (M:ℝ≥0∞)) (fun _ => ENNReal.natCast_ne_top M)
      (Eventually.of_forall fun _ => hM) (fun k => (hQ k).sym) (fun k => (hQ k).level.1) hR
    exact this.congr fun k => current_calm γ h.meas hψ hφ (ENNReal.natCast_ne_top M) hM (hQ k).sym
  have hΛ : Tendsto Λ atTop (𝓝 T) := by
    obtain ⟨N,hN,hfb⟩ := tests_bound hφ
    obtain ⟨D,hD,hder,_⟩ := coarse_step hψ N
    choose w hw hs using fun i => slow_free h (hφ i) E
    have hw' : 0 ≤ ∑ i, w i := Finset.sum_nonneg fun i _ => hw i
    refine tendsto_integral_of_dominated_convergence (fun _ => D * ∑ i, w i)
      (fun M => (side_meas hψ hφ fun i => slow_meas γ h.meas (hφ i) M).aestronglyMeasurable) (integrable_const _)
      (fun M => ?_) ?_
    · filter_upwards [hac] with μ hμ
      have h₁ : ‖(fun i => slow γ b M (φ i) μ)‖ ≤ ∑ i, w i := by
        rw [pi_norm_le_iff_of_nonneg hw']
        intro i
        exact ((hs i μ hμ.1 hμ.2).2.1 M).trans (Finset.single_le_sum (f := w) (fun i _ => hw i) (Finset.mem_univ i))
      exact ((fderiv ℝ ψ (means φ μ)).le_opNorm _).trans
        (mul_le_mul (hder _ (means_ball hN hfb μ)) h₁ (norm_nonneg _) hD)
    · filter_upwards [hac] with μ hμ
      exact ((fderiv ℝ ψ (means φ μ)).continuous.tendsto _).comp
        (tendsto_pi_nhds.mpr fun i => (hs i μ hμ.1 hμ.2).2.2)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨M,h₁,h₂⟩ := ((push_split h hψ hφ u hθ C (show 0 < ε/4 by positivity)).and
    (Metric.tendsto_nhds.mp hΛ (ε/4) (by positivity))).exists
  filter_upwards [Metric.tendsto_nhds.mp (hcalm M) (ε/4) (by positivity)] with k hk
  have h₃ := abs_le.mp (h₁ (n k) (Q k) (hQ k))
  rw [Real.dist_eq] at h₂ hk ⊢
  have h₄ := abs_lt.mp h₂
  have h₅ := abs_lt.mp hk
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

/-- Everything that the assembly uses, for the full kernel of the hard potentials. -/
theorem free_motor (hh : Kinetic.Hard γ b) (hθ : 0 < θ) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {P : ∀ k, ℝ → Law (n k + 2)} (hP : ∀ k, MasterAt (power γ b) (P k))
    (hL : ∀ k, Level (maxwellian 1 u θ) C (P k 0)) :
    Motor γ (.boltzmann b) (maxwellian 1 u θ) (fun _ => power γ b) P := by
  obtain ⟨A,hA⟩ := ample_of_hard hh
  have hH (k) : Herd (power γ b) (maxwellian 1 u θ) (P k) := herd_free hh.1 hh.2.1 hh.2.2.1.1 hh.2.2.2.2 (hP k) hθ
  have hS (k) (t : ℝ) (ht : 0 ≤ t) := herd_sober (hH k) (hL k) ht
  have hbm : Measurable (Function.uncurry (power γ b)) := by
    have := cutoff_meas (γ := γ) hh.2.2.1.1 ⊤
    simpa [cutoff] using this
  refine ⟨hn,fun _ => hbm,hH,fun m ψ φ hψ hφ => ?_,fun p hp t ht R hR => ?_,
    fun p hp Q hQ E hac _ m ψ φ hψ hφ s t h0 hst => ?_,production_cloud γ hh.2.2.1.1⟩
  · obtain ⟨w,hw,hW⟩ := push_int hA hψ hφ C
    obtain ⟨c,hc⟩ := cyl_bdd hψ hφ
    have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc (cloud (0 : State (0+2))))
    refine ⟨Real.sqrt (2*c*w),Real.sqrt_nonneg _,fun k s t h0 hst => ?_⟩
    have h₁ : |(∫ V, P k t V * cyl ψ φ (cloud V)) - ∫ V, P k s V * cyl ψ φ (cloud V)| ≤ w * (t-s) := by
      rw [free_balance hh (hP k) (hS k) hψ hφ h0 hst]
      have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc s t)
        (f := fun τ => push γ b ψ φ (P k τ)) (C := w) (by simp) (fun τ hτ =>
          (hW _ _ _ (hS k τ (h0.trans hτ.1.le))).2.2)
      rw [Real.norm_eq_abs] at this
      simpa [hst] using this
    have h₂ : |(∫ V, P k t V * cyl ψ φ (cloud V)) - ∫ V, P k s V * cyl ψ φ (cloud V)| ≤ 2*c := by
      have h₃ (r : ℝ) (hr : 0 ≤ r) : |∫ V, P k r V * cyl ψ φ (cloud V)| ≤ c := by
        have hs := (hS k r hr).sym
        have := norm_integral_le_of_norm_le (f := fun V => P k r V * cyl ψ φ (cloud V)) (hs.2.2.1.mul_const c)
          (ae_of_all _ fun V => by
            rw [norm_mul,Real.norm_of_nonneg (hs.2.1 V)]
            exact mul_le_mul_of_nonneg_left (hc _) (hs.2.1 V))
        rwa [Real.norm_eq_abs,integral_mul_const,hs.2.2.2.1,one_mul] at this
      have := (abs_sub (∫ V, P k t V * cyl ψ φ (cloud V)) (∫ V, P k s V * cyl ψ φ (cloud V))).trans
        (add_le_add (h₃ t (h0.trans hst)) (h₃ s h0))
      linarith
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.le_sqrt_of_sq_le ?_
    rw [sq]
    have := mul_le_mul h₂ h₁ (abs_nonneg _) (by positivity)
    linarith
  · have := production_lower (γ := γ) hh.2.2.1.1 hθ (hn.comp hp.tendsto_atTop) (r := fun _ => ⊤) tendsto_const_nhds
      (Q := fun k => P (p k) t) (fun k => (hS _ t ht).sym) (fun k => (hS _ t ht).level.1) hR
    have e : cutoff γ b ⊤ = power γ b := by simp [cutoff]
    simp only [e] at this
    exact this
  · have hsm (τ : ℝ) (hτ : 0 ≤ τ) := push_limit (E := E) hA hψ hφ hθ (hn.comp hp.tendsto_atTop)
      (Q := fun k => P (p k) τ) (fun k => hS _ τ hτ) (hQ τ hτ) (hac τ hτ)
    obtain ⟨w,hw,hW⟩ := push_int hA hψ hφ C
    have h₁ : Tendsto (fun k => ∫ τ in Ioc s t, push γ b ψ φ (P (p k) τ)) atTop
        (𝓝 (∫ τ in Ioc s t, ∫ μ, fderiv ℝ ψ (means φ μ) (fun i => pairingB γ b (φ i) (dens μ)) ∂(Q τ : Measure Cloud))) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => w)
        (fun k => (push_meas hh.2.2.1.1 hψ hφ (hH _).meas).aestronglyMeasurable) (integrable_const _)
        (fun k => ?_) ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
        exact (hW _ _ _ (hS _ τ (h0.trans hτ.1.le))).2.2
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
        exact hsm τ (h0.trans hτ.1.le)
    have h₂ := (average_limit (p := fun k => P (p k) t) (fun k => (hS _ t (h0.trans hst)).sym) (hQ t (h0.trans hst))
      (cyl_cont hψ hφ) (cyl_bdd hψ hφ)).sub (average_limit (p := fun k => P (p k) s) (fun k => (hS _ s h0).sym) (hQ s h0)
      (cyl_cont hψ hφ) (cyl_bdd hψ hφ))
    exact tendsto_nhds_unique (h₂.congr fun k => free_balance hh (hP _) (hS _) hψ hφ h0 hst) h₁

end Kinetic.Kac.Free
end
