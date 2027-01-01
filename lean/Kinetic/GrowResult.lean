module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.GrowTime

@[expose] public section
noncomputable section
open MeasureTheory Filter Set InformationTheory
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic

namespace Grow

open Unique Weak Graze Tail

variable {γ R C T : ℝ} {κ : ℕ} {K : Dynamics} {M : Density}

/-- The speed against a state is the crossed term of the estimate. -/
theorem pair_speed {u g : Density} {q : Pair → ℝ} (hu : Measurable u) (hg : Measurable g) (hq : Measurable q)
    (hi : Integrable fun z : Pair => u (left z)*g (right z)*q (left z,right z)) :
    (∫ v, u v*∫ w, q (v,w)*g w) = ∫ z : Pair, u (left z)*g (right z)*q (left z,right z) := by
  let F (x : Pair) : ℝ := u x.1*g x.2*q x
  have hFm : Measurable F := ((hu.comp measurable_fst).mul (hg.comp measurable_snd)).mul hq
  have hF : Integrable F := (coordinate_volume.integrable_comp hFm.aestronglyMeasurable).mp hi
  have h₁ : (∫ z : Pair, u (left z)*g (right z)*q (left z,right z)) = ∫ x, F x := pair_product F
  have h₂ := integral_prod (μ := (volume : Measure Vel)) (ν := (volume : Measure Vel)) _ hF
  rw [h₁,show (∫ x, F x) = _ from h₂]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  simp only
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [F]
  ring

/-- The crossed term is integrable. -/
theorem cross_gain_int {A m Q : ℝ} (hl : -4 ≤ γ) (hg0 : γ < 0) (hA : 0 ≤ A) (hQ : 0 ≤ Q) {u g : Density}
    (hu : Load m (18*(2*κ+2)) u) (hg : Held A m (18*(2*κ+2)) g) {P : Pair → ℝ} (hPm : AEStronglyMeasurable P volume)
    (hP : ∀ᵐ z : Pair, |P z| ≤ Q*(size z^(2*κ+2)*‖z.2‖^(γ+2))) : Integrable fun z : Pair => u (left z)*g (right z)*P z := by
  have h9 : 9*(2*κ+2) ≤ 18*(2*κ+2) := by omega
  have hu₉ := hu.low h9
  have hg₉ := hg.load.low h9
  refine (gain_int hl hg0 (q := 2*κ+2) (by omega) (a := fun v => A*u v) (α := u) (β := g) (F := fun z => u (left z)*g (right z))
    (fun v => mul_nonneg hA (hu.nn v)) hu.nn hg₉.nn (hu.zero.1.const_mul A) hu₉.int hg₉.int hQ
    ((hu.meas.comp left_meas).mul (hg.meas.comp right_meas)) hPm (fun z => mul_nonneg (hu.nn _) (hg₉.nn _)) ?_
    (ae_of_all _ fun z _ => le_rfl) hP).2.1
  filter_upwards [pair_ae hg.le] with z hz _
  have h₂ := mul_le_mul_of_nonneg_left (show g (right z) ≤ A from hz.2) (hu.nn (left z))
  have := mul_nonneg hA (hu.nn (right z))
  linarith

/-- The mollified exponents at the origin stay bounded. -/
theorem origin_bound (hT : 0 < T) (hC : 0 ≤ C) {r ρ : ℝ → Density} {p : ℝ → Vel → Covector} {A : ℝ → Vel → Hessian}
    (hJ : ∀ t ∈ Icc 0 T, Steep (ρ t) (p t) (A t) C κ)
    (hr : Measurable (Function.uncurry r)) (hrb : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ v, |r t v| ≤ C*lift v^κ)
    (hch : ∀ v s t, 0 ≤ s → s ≤ t → t ≤ T → ρ t v - ρ s v = ∫ τ in Ioc s t, r τ v) :
    ∃ S₀, 0 ≤ S₀ ∧ ∀ n, ∀ t ∈ Icc 0 T, |mol n (ρ t) 0| ≤ S₀ := by
  have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hT.le⟩
  obtain ⟨x,hx⟩ := (mol_limit (hJ 0 h0).jet.1.1).exists
  obtain ⟨S₁,hS₁⟩ := hx.abs.bddAbove_range
  have hS (n : ℕ) : |mol n (ρ 0) x| ≤ S₁ := hS₁ (mem_range_self n)
  have hS0 : 0 ≤ S₁ := (abs_nonneg _).trans (hS 0)
  refine ⟨S₁ + 2^κ*C*(1+‖x‖)^κ*‖x‖ + 2^κ*C*T,by positivity,fun n t ht => ?_⟩
  have h₁ := (hJ 0 h0).rise n |>.diff x
  obtain ⟨_,e₁⟩ := mol_change hC (fun t ht => (hJ t ht).jet.1.1) hr hrb hch n 0 le_rfl ht.1 ht.2
  have h₂ : |mol n (ρ t) 0 - mol n (ρ 0) 0| ≤ 2^κ*C*T := by
    rw [e₁]
    have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc 0 t) (C := 2^κ*C)
      (f := fun τ => mol n (clip C κ r τ) 0) (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top) fun τ _ => by
        have h₃ := mol_power n hC (κ := κ) (ae_of_all _ (clip_le hC r τ)) 0
        have e : lift (0:Vel) = 1 := by simp [lift]
        rw [e,one_pow,mul_one] at h₃
        exact h₃
    rw [Real.volume_real_Ioc_of_le ht.1,sub_zero,Real.norm_eq_abs] at this
    exact this.trans (mul_le_mul_of_nonneg_left ht.2 (by positivity))
  have h₃ := hS n
  have a₁ := abs_le.mp h₁
  have a₂ := abs_le.mp h₂
  have a₃ := abs_le.mp h₃
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- The cut speeds converge against a state with enough moments. -/
theorem clip_limit {m : ℝ} (hC : 0 ≤ C) {r : ℝ → Density} (hr : Measurable (Function.uncurry r)) (s : ℝ)
    (hb : ∀ᵐ v, |r s v| ≤ C*lift v^κ) {u : Density} (hu : Load m κ u) :
    Tendsto (fun n : ℕ => ∫ v, cutAt ((n:ℝ)+1) (mol n (clip C κ r s)) v * u v) atTop (𝓝 (∫ v, u v * r s v)) := by
  have h2C : 0 ≤ 2^κ*C := by positivity
  have hcl := clip_loc (κ := κ) hC hr s
  have hφ'b (n : ℕ) (v : Vel) : |cutAt ((n:ℝ)+1) (mol n (clip C κ r s)) v| ≤ 3*(2^κ*C)*lift v^κ :=
    cutAt_double h2C (mol_power n hC (ae_of_all _ (clip_le hC r s))) _ v
  refine tendsto_integral_of_dominated_convergence (fun v => 3*(2^κ*C)*(lift v^κ*u v))
    (fun n => (((cutAt_smooth (mol_smooth n hcl) _).continuous.measurable).mul hu.meas).aestronglyMeasurable)
    (hu.int.const_mul _) (fun n => ae_of_all _ fun v => ?_) ?_
  · rw [norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg (hu.nn v)]
    exact (mul_le_mul_of_nonneg_right (hφ'b n v) (hu.nn v)).trans (le_of_eq (by ring))
  · filter_upwards [mol_limit hcl,hb] with v hv hb
    have hc : clip C κ r s v = r s v := if_pos hb
    rw [hc] at hv
    rw [mul_comm (u v)]
    refine Tendsto.mul_const _ (hv.congr' ?_)
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop ‖v‖] with n hn
    exact (cutAt_in (φ := mol n (clip C κ r s)) (r := (n:ℝ)+1) (by positivity) (by linarith)).symm

/-- Two limits together. -/
theorem eventually_near {a b : ℕ → ℝ} {d x h ε : ℝ} (hb : Tendsto b atTop (𝓝 x)) (hε : 0 < ε)
    (ha : ∀ᶠ n in atTop, d - a n ≤ x + h + ε/2) : ∀ᶠ n in atTop, d - (a n + b n) ≤ h + ε := by
  filter_upwards [ha,hb.eventually (lt_mem_nhds (show x - ε/2 < x by linarith))] with n h₁ h₂
  linarith

/-- The test exponents converge to the comparison state in the sense of the limit theorem. -/
theorem close_seq {D A m S₁ S₀ : ℝ} (hκ : 1 ≤ κ) (hcut : ∀ (φ : Density) (B : ℝ) (κ : ℕ), Rise φ B κ → ∀ r ≥ 1,
      Rise (cutAt r φ) (D*B) κ ∧ Mild (cutAt r φ) (D*B*(1+2*r)^κ)) (hS₁ : 0 ≤ S₁) (hMp : ∀ v, 0 < refM K M v)
    (hlog : ∀ v, |Real.log (refM K M v)| ≤ S₁*lift v^2) {ρ : Density} {p : Vel → Covector} {A' : Vel → Hessian} {g : Density}
    (hF : Frame K M R C κ ρ p A' g) (hS₀ : ∀ n, |mol n ρ 0| ≤ S₀) (hgH : Held A m (18*(2*κ+2)) g) (hfit : ∀ n, Fit K R (seq K n ρ))
    (hst : ∀ n, Held A m (18*(2*κ+2)) (tilt (refM K M) (seq K n ρ)))
    (hl1 : Tendsto (fun n => ∫ v, |tilt (refM K M) (seq K n ρ) v - g v|) atTop (𝓝 0)) {P : ℕ → Density → Pair → ℝ} {val : Pair → ℝ}
    (hgain : ∃ Pj : ℕ → Pair → ℝ, (∀ j, ∀ᵐ z, Tendsto (fun n => P j (seq K n ρ) z) atTop (𝓝 (Pj j z))) ∧
      ∀ᵐ z, Tendsto (fun j => Pj j z) atTop (𝓝 (val z))) :
    Close K (refM K M) R (D*(2^κ*C+1)) A m κ P (S₁+S₀+(2^κ*C+1)) g val (fun n => seq K n ρ) := by
  have hC := hF.steep.nn
  have hr (n : ℕ) := smoothed_rise (K := K) hκ hF.steep n
  have h1 (n : ℕ) : (n:ℝ)+1 ≥ 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hz (n : ℕ) : smoothed K n ρ 0 = mol n ρ 0 := by unfold smoothed; rw [refL_zero,sub_zero]
  refine ⟨fun n => ⟨(hcut _ _ _ (hr n) _ (h1 n)).1,?_,hfit n,hst n⟩,hgH,?_,hl1,hgain,fun n v => ?_⟩
  · refine ⟨max (D*(2^κ*C+1)*(1+2*((n:ℝ)+1))^κ) (|smoothed K n ρ 0| + (2^κ*C+1)*(1+2*((n:ℝ)+1))^κ*(2*((n:ℝ)+1))),
      (hcut _ _ _ (hr n) _ (h1 n)).2.mono (le_max_left _ _),fun v => ?_⟩
    exact (cutAt_bound (hr n) (by linarith [h1 n]) v).trans (le_max_right _ _)
  · filter_upwards [seq_conv (K := K) hF.steep] with v hv
    rw [hF.state]
    exact ((Real.continuous_exp.tendsto _).comp hv).const_mul (refM K M v)
  · unfold tilt
    rw [Real.log_mul (hMp v).ne' (Real.exp_pos _).ne',Real.log_exp]
    refine (abs_add_le _ _).trans ?_
    have hL := lift_one v
    have h₂ := cutAt_grow (r := (n:ℝ)+1) (hr n) v
    rw [hz] at h₂
    have h₃ : lift v^2 ≤ lift v^(κ+2) := pow_le_pow_right₀ hL (by omega)
    have h₄ : lift v^(κ+1) ≤ lift v^(κ+2) := pow_le_pow_right₀ hL (by omega)
    have h₅ := (hlog v).trans (mul_le_mul_of_nonneg_left h₃ hS₁)
    have h₆ : (|mol n ρ 0| + (2^κ*C+1))*lift v^(κ+1) ≤ (S₀+(2^κ*C+1))*lift v^(κ+2) :=
      mul_le_mul (by linarith [hS₀ n]) h₄ (by positivity) (by linarith [hS₀ n,abs_nonneg (mol n ρ 0),(by positivity : 0 ≤ (2:ℝ)^κ*C)])
    change |seq K n ρ v| ≤ _ at h₂
    linarith

set_option maxHeartbeats 1000000 in
/-- The integral inequality for the relative entropy along the time, with growing derivatives. -/
theorem grow_growth (hl : -4 ≤ γ) (hg0 : γ < 0) (hκ : 1 ≤ κ) (hK : Plain K)
    (hM : Based K M) (R C : ℝ) (hC : 0 ≤ C) : ∃ C₁, 0 ≤ C₁ ∧
    ∀ T > 0, ∀ (f g : Path), Sol γ K f T → InequalityH f (prodD γ K) T → (∀ t ∈ Icc 0 T, Load R (18*(2*κ+2)) (f t)) →
      ∀ (ρ : ℝ → Density) (p : ℝ → Vel → Covector) (A : ℝ → Vel → Hessian), StrongEq γ K T g ρ p A →
      (∀ t ∈ Icc 0 T, Frame K M R C κ (ρ t) (p t) (A t) (g t)) →
      (∀ v, ∀ᵐ t ∂volume.restrict (Ioc 0 T), |deriv (fun s => ρ s v) t| ≤ C*lift v^κ) →
      (∀ t ∈ Icc 0 T, Integrable (fun v => g t v * klFun (f t v/g t v))) ∧
      IntegrableOn (fun t => gap (f t) (g t)) (Ioc 0 T) ∧
      ∀ t ∈ Icc 0 T, gap (f t) (g t) ≤ gap (f 0) (g 0) + C₁ * ∫ s in Ioc 0 t, gap (f s) (g s) := by
  obtain ⟨A₁,m₁,hA,hm₁,hstates⟩ := seq_states hM R C κ
  obtain ⟨D,hD,hcut⟩ := rise_cut
  let m := m₁+|R|
  have hm : 0 ≤ m := by positivity
  let B := D*(2^κ*C+1)
  obtain ⟨P,Q,C',e,hkin,htool⟩ := tool_exists hl hg0 hK hM R B C m hA κ
  obtain ⟨C₁,hC₁,hfix⟩ := hkin.fixed hl hg0 hA hm
  have hME := refM_exact (K := K) hM
  obtain ⟨S₁,hS₁,hlog⟩ := exact_log hME
  have hw : Wide γ K := wide_plain hl hg0 hK
  have hread : Readable K := by
    cases K with
    | boltzmann b => exact hK.1
    | landau => trivial
  refine ⟨C₁,hC₁,fun T hT f g hf hineq hload ρ p A hstr hF hder => ?_⟩
  have hcourse := course_plain hl hg0 hT hK hf hineq
  have hrun := hcourse.run
  have hsame := hcourse.same
  have hsf := strong_facts hread hstr
  obtain ⟨hρ,hp,hAm,hgm,_,hv⟩ := hstr
  have hvm := value_meas (γ := γ) hread hρ hp hAm
  obtain ⟨hS,hd⟩ := hsf
  have hfm := hrun.meas
  have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hT.le⟩
  let r := speed γ K ρ p A g
  have hrm : Measurable (Function.uncurry r) := speed_meas hread hρ hp hAm hgm
  have hmemT : ∀ᵐ t ∂volume.restrict (Ioc 0 T), t ∈ Ioc 0 T := ae_restrict_mem measurableSet_Ioc
  have hrb : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ v, |r t v| ≤ C*lift v^κ := by
    have hset : MeasurableSet {x : Vel × ℝ | |r x.2 x.1| ≤ C*lift x.1^κ} :=
      measurableSet_le (hrm.comp measurable_swap).abs (by unfold lift; fun_prop)
    refine (Measure.ae_ae_comm (μ := (volume : Measure Vel)) (ν := volume.restrict (Ioc 0 T))
      (p := fun v t => |r t v| ≤ C*lift v^κ) hset).mp (ae_of_all _ fun v => ?_)
    filter_upwards [hder v,hd v] with t h₁ h₂
    rwa [h₂.deriv] at h₁
  have hac (v : Vel) := (hv v).1
  have hch (v : Vel) (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
      ρ t v - ρ s v = ∫ τ in Ioc s t, r τ v := by
    have h₁ : AbsolutelyContinuousOnInterval (fun s => ρ s v) s t := (hac v).mono (by
      rw [uIcc_of_le hst,uIcc_of_le hT.le]; exact Icc_subset_Icc hs ht)
    have h₂ := h₁.integral_deriv_eq_sub
    rw [intervalIntegral.integral_of_le hst] at h₂
    rw [← h₂]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc hs ht) (hd v)] with τ hτ using hτ.deriv
  have hJ (t : ℝ) (ht : t ∈ Icc 0 T) := (hF t ht).steep
  obtain ⟨S₀,hS₀,horig⟩ := origin_bound hT hC hJ hrm hrb hch
  let S := S₁+S₀+(2^κ*C+1)
  have hmm : m₁ ≤ m := by simp only [m]; linarith [abs_nonneg R]
  have hfL (t : ℝ) (ht : t ∈ Icc 0 T) : Load m (18*(2*κ+2)) (f t) :=
    ⟨(hload t ht).meas,(hload t ht).nn,(hload t ht).int,(hload t ht).mom.trans (by simp only [m]; linarith [le_abs_self R])⟩
  have hgH (t : ℝ) (ht : t ∈ Icc 0 T) : Held A₁ m (18*(2*κ+2)) (g t) := (hstates _ _ _ _ (hF t ht)).1.mono le_rfl hmm
  let φ (n : ℕ) (t : ℝ) := seq K n (ρ t)
  have near (t : ℝ) (ht : t ∈ Icc 0 T) {P : ℕ → Density → Pair → ℝ} {val : Pair → ℝ}
      (hgain : ∃ Pj : ℕ → Pair → ℝ, (∀ j, ∀ᵐ z, Tendsto (fun n => P j (seq K n (ρ t)) z) atTop (𝓝 (Pj j z))) ∧
        ∀ᵐ z, Tendsto (fun j => Pj j z) atTop (𝓝 (val z))) :
      Close K (refM K M) R B A₁ m κ P S (g t) val (fun n => φ n t) := by
    obtain ⟨s₁,s₂,s₃,s₄⟩ := hstates _ _ _ _ (hF t ht)
    exact close_seq hκ hcut hS₁ (exact_load hME 0).choose_spec.choose_spec.2.2.1 hlog (hF t ht) (fun n => horig n t ht)
      (s₁.mono le_rfl hmm) s₂ (fun n => (s₃ n).mono le_rfl hmm) s₄ hgain
  have near₀ (t : ℝ) (ht : t ∈ Icc 0 T) : Close K (refM K M) R B A₁ m κ (fun _ _ _ => 0) S (g t) (fun _ => 0) (fun n => φ n t) :=
    near t ht ⟨fun _ _ => 0,fun _ => ae_of_all _ fun _ => tendsto_const_nhds,ae_of_all _ fun _ => tendsto_const_nhds⟩
  -- the formula for the relative entropy
  have hj : κ+2 ≤ 18*(2*κ+2) := by omega
  have form (t : ℝ) (ht : t ∈ Icc 0 T) := gap_log hj (hfL t ht) (hrun.ent t ht) (hgH t ht) (near₀ t ht).log.2
  have hkl (t : ℝ) (ht : t ∈ Icc 0 T) := (form t ht).1
  have gap0 (t : ℝ) (ht : t ∈ Icc 0 T) : 0 ≤ gap (f t) (g t) := gap_nn (hgH t ht).pos (hfL t ht).nn
  -- the speed at almost every time
  have facts : ∀ᵐ t ∂volume.restrict (Ioc 0 T), t ∈ Ioc 0 T ∧ (∀ᵐ v, |r t v| ≤ C*lift v^κ) ∧
      Close K (refM K M) R B A₁ m κ P S (g t) (fun z => valueK γ K ρ p A (t,(left z,right z))) (fun n => φ n t) ∧
      (∫ v, f t v * r t v) = (∫ z : Pair, f t (left z)*g t (right z)*valueK γ K ρ p A (t,(left z,right z))) ∧
      (∫ v, g t v * r t v) = 0 := by
    filter_upwards [hS,hmemT,hrb] with t hS' ht hr'
    have ht' := Ioc_subset_Icc_self ht
    have hval := velocity_ae (P := fun v w => CollisionValue γ K (ρ t) (p t) (A t) v w (valueK γ K ρ p A (t,(v,w)))) hS'
    have hc := near t ht' (htool _ _ _ _ _ (hF t ht') (hstates _ _ _ _ (hF t ht')).2.1 hval)
    obtain ⟨_,_,_,_,_,hb⟩ := hkin.values hc
    have hqm : Measurable fun z : Pair => valueK γ K ρ p A (t,z) := hvm.comp measurable_prodMk_left
    have hqm' : Measurable fun z : Pair => valueK γ K ρ p A (t,(left z,right z)) := hqm.comp (left_meas.prodMk right_meas)
    have i₁ := cross_gain_int hl hg0 hA.le hkin.Qnn (hfL t ht') (hgH t ht') hqm'.aestronglyMeasurable hb
    have i₂ := cross_gain_int hl hg0 hA.le hkin.Qnn (hgH t ht').load (hgH t ht') hqm'.aestronglyMeasurable hb
    refine ⟨ht,hr',hc,pair_speed (hfL t ht').meas (hgH t ht').meas hqm i₁,?_⟩
    have := pair_speed (hgH t ht').meas (hgH t ht').meas hqm i₂
    exact this.trans (hkin.mean_zero hl hg0 hA hc)
  -- the mass of the comparison state
  have hmass (t : ℝ) (ht : t ∈ Icc 0 T) : mass (g t) = mass (g 0) := by
    refine mass_lift (ρ := fun t v => ρ t v - refL K v) (M := refM K M) (by omega) hC (fun t ht => (hF t ht).state) hgm
      (fun t ht => (hgH t ht).load) hrm hrb (fun v => ?_) (fun v => ?_) (facts.mono fun t h => h.2.2.2.2) ht
    · have h₁ := hac v
      have : (fun s => ρ s v - refL K v) = fun s => ρ s v + (fun _ => -refL K v) s := funext fun s => sub_eq_add_neg _ _
      rw [this]
      exact h₁.add (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval
    · filter_upwards [hd v] with t ht using ht.sub_const _
  obtain ⟨mM,hmM,eM,θ,hθ,hMe⟩ := hME
  have hMp (v : Vel) : 0 < refM K M v := by rw [hMe]; exact maxwell_pos eM hmM hθ v
  let c := Real.log (mM * (2 * Real.pi * θ) ^ (-3/2 : ℝ))
  let L₀ := c * mass (f 0) - around eM (f 0)/(2*θ)
  let E (t : ℝ) := ∫ v, (ρ t v - refL K v) * f t v
  have hφg (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) (v : Vel) : |φ n t v| ≤ (S₀+(2^κ*C+1))*lift v^(κ+1) := by
    have h₂ := cutAt_grow (r := (n:ℝ)+1) (smoothed_rise (K := K) hκ (hJ t ht) n) v
    have hz : smoothed K n (ρ t) 0 = mol n (ρ t) 0 := by unfold smoothed; rw [refL_zero,sub_zero]
    rw [hz] at h₂
    refine h₂.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (lift_pos v).le _))
    linarith [horig n t ht]
  have hj₁ : κ+1 ≤ 18*(2*κ+2) := by omega
  have hφm (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) : Measurable (φ n t) :=
    (cutAt_smooth ((mol_smooth n (hJ t ht).jet.1.1).sub (refL_smooth K)) _).continuous.measurable
  have hEl (t : ℝ) (ht : t ∈ Icc 0 T) : Tendsto (fun n => ∫ v, φ n t v * f t v) atTop (𝓝 (E t)) ∧
      Integrable fun v => (ρ t v - refL K v) * f t v := by
    have hu := hfL t ht
    have hi := (hu.low hj₁).int.const_mul (S₀+(2^κ*C+1))
    have hconv := seq_conv (K := K) (hJ t ht)
    constructor
    · refine tendsto_integral_of_dominated_convergence (fun v => (S₀+(2^κ*C+1))*(lift v^(κ+1)*f t v))
        (fun n => ((hφm n t ht).mul hu.meas).aestronglyMeasurable) hi (fun n => ae_of_all _ fun v => ?_)
        (hconv.mono fun v hv => hv.mul_const _)
      rw [norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg (hu.nn v)]
      exact (mul_le_mul_of_nonneg_right (hφg n t ht v) (hu.nn v)).trans (le_of_eq (by ring))
    · refine hi.mono' (((hJ t ht).meas.sub (refL_smooth K).continuous.measurable).mul hu.meas).aestronglyMeasurable
        (hconv.mono fun v hv => ?_)
      rw [norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg (hu.nn v)]
      exact (mul_le_mul_of_nonneg_right (le_of_tendsto' hv.abs fun n => hφg n t ht v) (hu.nn v)).trans (le_of_eq (by ring))
  have gapf (t : ℝ) (ht : t ∈ Icc 0 T) : gap (f t) (g t) = entropy (f t) - E t + (mass (g 0) - L₀ - mass (f 0)) := by
    have hu := hrun.adm t ht
    rw [(form t ht).2.2,hmass t ht,(hsame t ht).1]
    have h₁ (v : Vel) : Real.log (g t v)*f t v = (c*f t v - ‖v-eM‖^2*f t v/(2*θ)) + (ρ t v - refL K v)*f t v := by
      rw [(hF t ht).state]
      unfold tilt
      rw [Real.log_mul (hMp v).ne' (Real.exp_pos _).ne',Real.log_exp,hMe,maxwell_log eM hmM hθ v]
      ring
    have i₁ := hu.2.2.1.const_mul c
    have i₂ := (around_int eM hu).1.div_const (2*θ)
    have i₃ : Integrable fun v => c*f t v - ‖v-eM‖^2*f t v/(2*θ) := i₁.sub i₂
    have h₂ : (∫ v, Real.log (g t v)*f t v) = L₀ + E t := by
      simp_rw [h₁]
      rw [integral_add i₃ (hEl t ht).2,integral_sub i₁ i₂,integral_const_mul,integral_div]
      have h₃ : (∫ v, ‖v-eM‖^2*f t v) = around eM (f 0) := around_same eM hu (hrun.adm 0 h0) (hsame t ht)
      have h₄ : (∫ v, f t v) = mass (f 0) := (hsame t ht).1
      rw [h₃,h₄]
    rw [h₂]
    ring
  have hgapm : Measurable fun t => gap (f t) (g t) := by
    have h₁ : Measurable fun x : ℝ × Vel => g x.1 x.2 * klFun (f x.1 x.2/g x.1 x.2) :=
      hgm.mul (continuous_klFun.measurable.comp (hfm.div hgm))
    exact h₁.stronglyMeasurable.integral_prod_right'.measurable
  have hEb (t : ℝ) (ht : t ∈ Icc 0 T) : |E t| ≤ (S₀+(2^κ*C+1))*m := by
    refine le_of_tendsto' (hEl t ht).1.abs fun n => ?_
    have hu := hfL t ht
    have h₁ := norm_integral_le_of_norm_le (f := fun v => φ n t v * f t v) ((hu.low hj₁).int.const_mul (S₀+(2^κ*C+1)))
      (ae_of_all _ fun v => by
        rw [norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg (hu.nn v)]
        exact (mul_le_mul_of_nonneg_right (hφg n t ht v) (hu.nn v)).trans (le_of_eq (by ring)))
    rw [integral_const_mul,Real.norm_eq_abs] at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_left (hu.low hj₁).mom (by positivity))
  have hentle (t : ℝ) (ht : t ∈ Icc 0 T) : entropy (f t) ≤ entropy (f 0) := by
    have := hrun.ineq t ht
    linarith [ENNReal.toReal_nonneg (a := total (prodD γ K ∘ f) 0 t)]
  let U₀ := entropy (f 0) + (S₀+(2^κ*C+1))*m + (mass (g 0) - L₀ - mass (f 0))
  have gapU (t : ℝ) (ht : t ∈ Icc 0 T) : gap (f t) (g t) ≤ U₀ := by
    rw [gapf t ht]
    have h₃ := (abs_le.mp (hEb t ht)).1
    simp only [U₀]
    linarith [hentle t ht]
  have hgapi : IntegrableOn (fun t => gap (f t) (g t)) (Ioc 0 T) := by
    refine (integrable_const U₀).mono' hgapm.aestronglyMeasurable (hmemT.mono fun t ht => ?_)
    have ht' := Ioc_subset_Icc_self ht
    rw [Real.norm_of_nonneg (gap0 t ht')]
    exact gapU t ht'
  refine ⟨hkl,hgapi,fun t ht => ?_⟩
  rcases ht.1.eq_or_lt with h00|ht0
  · rw [← h00]
    simp
  have hsub : Ioc 0 t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht.2
  let φ' (n : ℕ) (s : ℝ) := cutAt ((n:ℝ)+1) (mol n (clip C κ r s))
  have hweak (n : ℕ) : IntegrableOn (fun s => pairing γ K (φ n s) (f s) + ∫ v, φ' n s v * f s v) (Ioc 0 t) ∧
      (∫ v, φ n t v * f t v) - (∫ v, φ n 0 v * f 0 v) =
        ∫ s in Ioc 0 t, (pairing γ K (φ n s) (f s) + ∫ v, φ' n s v * f s v) := by
    obtain ⟨B',C'',hmov⟩ := moving_seq (K := K) hκ hC hJ hrm hrb hch n (horig n)
    exact hmov.course hw hcourse ht0 ht.2
  let Dd (s : ℝ) := (prodD γ K (f s)).toReal
  have hDi : IntegrableOn Dd (Ioc 0 t) :=
    IntegrableOn.mono_set (integrable_toReal_of_lintegral_ne_top hrun.dmeas hrun.fin.ne) hsub
  have hDf : ∀ᵐ s ∂volume.restrict (Ioc 0 t), prodD γ K (f s) < ⊤ :=
    ae_restrict_of_ae_restrict_of_subset hsub (ae_lt_top' hrun.dmeas hrun.fin.ne)
  have hDe : (∫ s in Ioc 0 t, Dd s) = (total (prodD γ K ∘ f) 0 t).toReal :=
    integral_toReal (hrun.dmeas.mono_measure (Measure.restrict_mono hsub le_rfl)) hDf
  let Bn (n : ℕ) (s : ℝ) := -Dd s - (pairing γ K (φ n s) (f s) + ∫ v, φ' n s v * f s v)
  have hBi (n) : IntegrableOn (Bn n) (Ioc 0 t) := hDi.neg.sub (hweak n).1
  have hBe (n) : (∫ s in Ioc 0 t, Bn n s) = -(total (prodD γ K ∘ f) 0 t).toReal -
      ((∫ v, φ n t v * f t v) - ∫ v, φ n 0 v * f 0 v) := by
    have h₁ : (∫ s in Ioc 0 t, Bn n s) = (∫ s in Ioc 0 t, -Dd s) - _ := integral_sub hDi.neg (hweak n).1
    rw [h₁,integral_neg,hDe,← (hweak n).2]
  have hlim : Tendsto (fun n => ∫ s in Ioc 0 t, Bn n s) atTop
      (𝓝 (-(total (prodD γ K ∘ f) 0 t).toReal - (E t - E 0))) := by
    simp only [hBe]
    exact ((hEl t ht).1.sub (hEl 0 h0).1).const_sub _
  have facts' := ae_restrict_of_ae_restrict_of_subset hsub facts
  obtain ⟨U,hU,hfixS⟩ := hfix S
  have h2C : 0 ≤ 2^κ*C := by positivity
  have hφ'b (n : ℕ) (s : ℝ) (v : Vel) : |φ' n s v| ≤ 3*(2^κ*C)*lift v^κ :=
    cutAt_double h2C (mol_power n hC (ae_of_all _ (clip_le hC r s))) _ v
  have hjκ : κ ≤ 18*(2*κ+2) := by omega
  have key := reverse_fatou (h := fun s => C₁ * gap (f s) (g s)) (U := U + C₁*entropy (f 0) + 3*(2^κ*C)*m) hBi
    ((hgapi.mono_set hsub).const_mul C₁) (facts'.mono fun s hs => mul_nonneg hC₁ (gap0 s (Ioc_subset_Icc_self hs.1)))
    (fun n => ?_) ?_ hlim
  · rw [integral_const_mul] at key
    rw [gapf t ht,gapf 0 h0]
    have := hrun.ineq t ht
    linarith
  · -- the bound from above
    filter_upwards [facts',hDf] with s hs hDs
    have hsT := Ioc_subset_Icc_self hs.1
    have hu := hfL s hsT
    have h₁ := (hfixS _ _ _ _ hs.2.2.1 hu (hrun.ent s hsT) hDs).1 n
    have h₂ : |∫ v, φ' n s v * f s v| ≤ 3*(2^κ*C)*m := by
      have h₃ := norm_integral_le_of_norm_le (f := fun v => φ' n s v * f s v) ((hu.low hjκ).int.const_mul (3*(2^κ*C)))
        (ae_of_all _ fun v => by
          rw [norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg (hu.nn v)]
          exact (mul_le_mul_of_nonneg_right (hφ'b n s v) (hu.nn v)).trans (le_of_eq (by ring)))
      rw [integral_const_mul,Real.norm_eq_abs] at h₃
      exact h₃.trans (mul_le_mul_of_nonneg_left (hu.low hjκ).mom (by positivity))
    have h₅ := (abs_le.mp h₂).1
    have h₆ := mul_le_mul_of_nonneg_left (hentle s hsT) hC₁
    change -Dd s - (pairing γ K (φ n s) (f s) + ∫ v, φ' n s v * f s v) ≤ _
    change -Dd s - pairing γ K (φ n s) (f s) ≤ _ at h₁
    linarith
  · -- the limit at one time
    filter_upwards [facts',hDf] with s hs hDs ε hε
    have hsT := Ioc_subset_Icc_self hs.1
    have hu := hfL s hsT
    have h₁ := (hfixS _ _ _ _ hs.2.2.1 hu (hrun.ent s hsT) hDs).2 (ε/2) (half_pos hε)
    have h₂ : Tendsto (fun n => ∫ v, φ' n s v * f s v) atTop (𝓝 (∫ v, f s v * r s v)) :=
      clip_limit hC hrm s hs.2.1 (hu.low hjκ)
    have h₃ := eventually_near (hs.2.2.2.1 ▸ h₂) hε h₁
    refine h₃.mono fun n hn => ?_
    change -Dd s - (pairing γ K (φ n s) (f s) + ∫ v, φ' n s v * f s v) ≤ _
    exact hn

end Grow

end Kinetic
end
