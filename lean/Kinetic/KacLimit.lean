module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacSharp

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Kinetic.Weak
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac

/-! ### Convergence of the productions in the mean -/

theorem ofReal_gap {x y : ℝ≥0∞} (hx : x < ⊤) (hy : y < ⊤) : ENNReal.ofReal |x.toReal - y.toReal| = (x-y) + (y-x) := by
  rcases le_total x y with h | h
  · rw [tsub_eq_zero_of_le h,zero_add,abs_sub_comm,abs_of_nonneg (by linarith [ENNReal.toReal_mono hy.ne h]),
      ENNReal.ofReal_sub _ ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hx.ne,ENNReal.ofReal_toReal hy.ne]
  · rw [tsub_eq_zero_of_le h,add_zero,abs_of_nonneg (by linarith [ENNReal.toReal_mono hx.ne h]),
      ENNReal.ofReal_sub _ ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hx.ne,ENNReal.ofReal_toReal hy.ne]

/-- A lower bound at each point and an upper bound for the integrals give convergence in the mean. -/
theorem mean_convergence {X : Type*} [MeasurableSpace X] {μ : Measure X} {a : ℕ → X → ℝ≥0∞} {a₀ : X → ℝ≥0∞}
    (ha : ∀ k, Measurable (a k)) (ha₀ : AEMeasurable a₀ μ) (hf : (∫⁻ x, a₀ x ∂μ) < ⊤) (hfk : ∀ k, (∫⁻ x, a k x ∂μ) < ⊤)
    (hlow : ∀ᵐ x ∂μ, a₀ x ≤ liminf (fun k => a k x) atTop) {c : ℕ → ℝ≥0∞} (hc : ∀ k, (∫⁻ x, a k x ∂μ) ≤ c k)
    (hcl : Tendsto c atTop (𝓝 (∫⁻ x, a₀ x ∂μ))) :
    Tendsto (fun k => ∫⁻ x, ENNReal.ofReal |(a k x).toReal - (a₀ x).toReal| ∂μ) atTop (𝓝 0) := by
  have hfa := ae_lt_top' ha₀ hf.ne
  have mu (k) : AEMeasurable (fun x => a k x - a₀ x) μ := (ha k).aemeasurable.sub ha₀
  have md (k) : AEMeasurable (fun x => a₀ x - a k x) μ := ha₀.sub (ha k).aemeasurable
  have hdown : Tendsto (fun k => ∫⁻ x, (a₀ x - a k x) ∂μ) atTop (𝓝 0) := by
    have h := tendsto_lintegral_of_dominated_convergence' (μ := μ) (F := fun k x => a₀ x - a k x) (f := fun _ => 0) a₀
      (fun k => ha₀.sub (ha k).aemeasurable) (fun k => ae_of_all _ fun x => tsub_le_self) hf.ne ?_
    · simpa using h
    · filter_upwards [hlow,hfa] with x hx hx'
      refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
      by_cases h0 : a₀ x = 0
      · exact Eventually.of_forall fun k => by rw [h0,zero_tsub]; exact bot_le
      by_cases hεa : a₀ x ≤ ε
      · exact Eventually.of_forall fun k => tsub_le_self.trans hεa
      have hlt : a₀ x - ε < liminf (fun k => a k x) atTop := (ENNReal.sub_lt_self hx'.ne h0 hε.ne').trans_le hx
      filter_upwards [eventually_lt_of_lt_liminf hlt] with k hk
      rw [tsub_le_iff_left]
      exact tsub_le_iff_right.mp hk.le |>.trans (le_of_eq (by ring))
  have hup : Tendsto (fun k => ∫⁻ x, (a k x - a₀ x) ∂μ) atTop (𝓝 0) := by
    have he (k) : (∫⁻ x, (a k x - a₀ x) ∂μ) ≤ (∫⁻ x, (a₀ x - a k x) ∂μ) + (c k - ∫⁻ x, a₀ x ∂μ) := by
      have h₁ : (∫⁻ x, (a k x - a₀ x) ∂μ) + ∫⁻ x, a₀ x ∂μ = (∫⁻ x, (a₀ x - a k x) ∂μ) + ∫⁻ x, a k x ∂μ := by
        rw [← lintegral_add_left' (mu k),← lintegral_add_left' (md k)]
        refine lintegral_congr fun x => ?_
        rcases le_total (a k x) (a₀ x) with h | h
        · rw [tsub_eq_zero_of_le h,zero_add,tsub_add_cancel_of_le h]
        · rw [tsub_eq_zero_of_le h,zero_add,tsub_add_cancel_of_le h]
      have h₂ : (∫⁻ x, (a k x - a₀ x) ∂μ) ≤ (∫⁻ x, (a₀ x - a k x) ∂μ) + (∫⁻ x, a k x ∂μ) - ∫⁻ x, a₀ x ∂μ := by
        rw [← h₁,ENNReal.add_sub_cancel_right hf.ne]
      refine h₂.trans (add_tsub_le_assoc.trans (add_le_add le_rfl (tsub_le_tsub_right (hc k) _)))
    have hs : Tendsto (fun k => (∫⁻ x, (a₀ x - a k x) ∂μ) + (c k - ∫⁻ x, a₀ x ∂μ)) atTop (𝓝 (0 + ((∫⁻ x, a₀ x ∂μ) - ∫⁻ x, a₀ x ∂μ))) :=
      hdown.add (ENNReal.Tendsto.sub hcl tendsto_const_nhds (Or.inl hf.ne))
    rw [tsub_self,add_zero] at hs
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs (fun _ => bot_le) he
  have hsum := hup.add hdown
  rw [add_zero] at hsum
  refine hsum.congr fun k => ?_
  rw [← lintegral_add_left' (mu k)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_lt_top (ha k) (hfk k).ne,hfa] with x h₁ h₂
  exact (ofReal_gap h₁ h₂).symm

/-- The integral over a half line as a limit. -/
theorem half_line (d : ℝ → ℝ≥0∞) (t : ℝ) :
    Tendsto (fun N : ℕ => ∫⁻ τ in Ioc t (t+N), d τ) atTop (𝓝 (∫⁻ τ in Ioi t, d τ)) := by
  have hU : Ioi t = ⋃ N : ℕ, Ioc t (t+N) := by
    ext τ
    simp only [mem_Ioi,mem_iUnion,mem_Ioc]
    refine ⟨fun h => ?_,fun ⟨N,h⟩ => h.1⟩
    obtain ⟨N,hN⟩ := exists_nat_ge (τ-t)
    exact ⟨N,h,by linarith⟩
  have hmono : Monotone fun N : ℕ => Ioc t (t+(N:ℝ)) := fun N M h =>
    Ioc_subset_Ioc_right (by have : (N:ℝ) ≤ M := by exact_mod_cast h
                             linarith)
  rw [hU,setLIntegral_iUnion_of_directed _ hmono.directed_le]
  exact tendsto_atTop_iSup fun N M h => lintegral_mono_set (hmono h)

theorem half_le {d : ℝ → ℝ≥0∞} {t : ℝ} {c : ℝ≥0∞} (h : ∀ T ≥ t, (∫⁻ τ in Ioc t T, d τ) ≤ c) : (∫⁻ τ in Ioi t, d τ) ≤ c :=
  le_of_tendsto' (half_line d t) fun N => h _ (by linarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)])

/-! ### One solution -/

variable {γ : ℝ} {K : Dynamics} {S : SolClass} {f₀ : Density}

/-- The production of one solution after the time `t`. -/
theorem Fuel.tail (F : Fuel γ K S f₀) {f : Path} (hf : S f) {t : ℝ} (ht : 0 ≤ t) : EntropyFinite (f t) ∧
    0 ≤ entropy (f t) - entropy (associated f₀) ∧
    (∫⁻ τ in Ioi t, prodD γ K (f τ)) = ENNReal.ofReal (entropy (f t) - entropy (associated f₀)) := by
  have hb (T : ℝ) (hT : t ≤ T) : EntropyFinite (f t) ∧ total (prodD γ K ∘ f) t T < ⊤ ∧
      entropy (f T) + (total (prodD γ K ∘ f) t T).toReal = entropy (f t) := by
    obtain ⟨h₁,h₂⟩ := F.balance f hf (T+1) (by linarith)
    obtain ⟨h₃,h₄⟩ := h₂ t T ht hT (by linarith)
    exact ⟨h₁ t ⟨ht,by linarith⟩,h₃,h₄⟩
  have hs : Tendsto (fun N : ℕ => entropy (f (t+N))) atTop (𝓝 (entropy (associated f₀))) :=
    (F.settle f hf).comp (tendsto_atTop_add_const_left _ t tendsto_natCast_atTop_atTop)
  have hge (N : ℕ) : t ≤ t+N := by linarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)]
  have hd (N : ℕ) : 0 ≤ entropy (f t) - entropy (f (t+N)) := by
    have := (hb _ (hge N)).2.2
    linarith [ENNReal.toReal_nonneg (a := total (prodD γ K ∘ f) t (t+N))]
  refine ⟨(hb t le_rfl).1,ge_of_tendsto' (tendsto_const_nhds.sub hs) hd,?_⟩
  have h₁ := half_line (fun τ => prodD γ K (f τ)) t
  have h₂ : Tendsto (fun N : ℕ => ENNReal.ofReal (entropy (f t) - entropy (f (t+N)))) atTop
      (𝓝 (ENNReal.ofReal (entropy (f t) - entropy (associated f₀)))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_const_nhds.sub hs)
  refine tendsto_nhds_unique h₁ (h₂.congr fun N => ?_)
  obtain ⟨_,h₃,h₄⟩ := hb _ (hge N)
  rw [show entropy (f t) - entropy (f (t+N)) = (total (prodD γ K ∘ f) t (t+N)).toReal by linarith,ENNReal.ofReal_toReal h₃.ne]
  rfl

theorem entropy_dens_meas : Measurable (fun μ : Cloud => entropy (dens μ)) := by
  have : Measurable (fun p : Cloud × Vel => dens p.1 p.2 * Real.log (dens p.1 p.2)) := dens_meas.mul dens_meas.log
  exact (this.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

end Kinetic.Kac
end
