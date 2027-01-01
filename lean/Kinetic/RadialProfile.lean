module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.RadialRates

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Radial

/-- The properties available before proving the energy estimate. -/
structure Profile (γ T : ℝ) (g : Path) : Prop where
  lo : -2 < γ
  hi : γ < 0
  pos : 0 < T
  meas : Measurable (Function.uncurry g)
  nn : ∀ t v, 0 ≤ g t v
  int : ∀ t ∈ Icc 0 T, Integrable (g t)
  rad : ∀ t ∈ Icc 0 T, Matter.radial (g t)
  conserved : ∀ t ∈ Icc 0 T, mass (g t) = mass (g 0)
  start : Integrable (fun v => ‖v‖^2 * g 0 v)
  h0 : EntropyFinite (g 0)
  finite : total (productionB (power γ (fun _ => 1)) ∘ g) 0 T < ⊤
  test : ∀ φ, IsTest φ → Integrable (fun p : Slab => φ p.2 * source γ g p) (slab T) →
    ∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
      (∫ v, φ v * g t v) - (∫ v, φ v * g s v) =
        ∫ p, φ p.2 * source γ g p ∂(volume.restrict (Ioc s t)).prod volume

variable {γ T : ℝ} {f g : Path}

theorem entropy_congr {u w : Density} (he : u =ᵐ[volume] w) :
    EntropyFinite u → EntropyFinite w := by
  intro h
  exact Integrable.congr h (he.mono fun x hx => by simp only [hx])

theorem velocity_congr {u w : Density} (he : u =ᵐ[volume] w) (φ : Density) :
    (fun v => φ v * u v) =ᵐ[volume] (fun v => φ v * w v) :=
  he.mono fun _ hx => congrArg (_ * ·) hx

theorem production_match {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ T)
    (he : ∀ t ∈ Icc 0 T, f t =ᵐ[volume] g t) (γ : ℝ) :
    total (productionB (power γ (fun _ => 1)) ∘ f) s t =
      total (productionB (power γ (fun _ => 1)) ∘ g) s t := by
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  exact production_congr γ (he r ⟨hs.trans hr.1.le, hr.2.trans ht⟩)

theorem profile_exists (cm : Matter.MassConservation) (h : RadialData γ T f) :
    ∃ g, Profile γ T g ∧ ∀ t ∈ Icc 0 T, f t =ᵐ[volume] g t := by
  have hc := radial_mass cm h
  obtain ⟨hl,hu,ht,hf,hr,hd,h₀,hh⟩ := h
  obtain ⟨g,hm,hn,he⟩ := representative ht hf
  have h0 := he 0 ⟨le_rfl,ht.le⟩
  refine ⟨g,⟨hl,hu,ht,hm,hn,fun t h' => (hf.integrable t h').congr (he t h'), ?_, ?_,
    h₀.congr (velocity_congr h0 _), entropy_congr h0 hh, ?_, ?_⟩,he⟩
  · intro t ht'
    obtain ⟨r,h⟩ := hr t ht'
    exact ⟨r, (he t ht').symm.trans h⟩
  · intro t ht'
    exact (integral_congr_ae (he t ht')).symm.trans ((hc t ht').trans (integral_congr_ae h0))
  · unfold total
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc]
    refine lt_of_eq_of_lt ?_ (lt_top_iff_ne_top.mpr hd)
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u h'
    exact diss_convert γ (slice_measurable hm u) (he u h')
  · intro φ hφ hq s t hs hst ht'
    have ha := (transfer_ae hf hm hn he (source_meas hm γ)).2
    have hb : (fun p => φ p.2 * source γ f p) =ᵐ[slab T] (fun p => φ p.2 * source γ g p) :=
      ha.mono fun _ hh' => congrArg (_ * ·) hh'
    have hqf := hq.congr hb.symm
    have eq := full_test hf (f_slab hf hc) hφ hqf
    obtain ⟨C,hC⟩ := hφ.2.exists_bound_of_continuous hφ.1.continuous
    have hi := observable_continuous hf hφ.1.continuous.measurable hC
    have hh' := scalar_balance hs hst ht' hi hqf.integral_prod_left eq
    have hsub : (volume.restrict (Ioc s t)).prod (volume : Measure Vel) ≤ slab T :=
      Measure.prod_mono (Measure.restrict_mono_set _ (Ioc_subset_Icc_self.trans
        (Icc_subset_Icc hs ht'))) le_rfl
    rw [integral_Icc_eq_integral_Ioc] at hh'
    rw [← integral_congr_ae (velocity_congr (he t ⟨hs.trans hst,ht'⟩) φ),
        ← integral_congr_ae (velocity_congr (he s ⟨hs,hst.trans ht'⟩) φ),hh',
        ← integral_congr_ae (ae_mono hsub hb), integral_prod _ (hqf.mono_measure hsub)]

end Radial

end Kinetic
end
