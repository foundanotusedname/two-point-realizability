import Pilot.Paper2Full.PeriodRadialTuple
import Pilot.Paper2Full.RadialCover
import Pilot.Paper2Full.PeriodExteriorBounds

/-! Uniform local moment estimates derived from the actual infinite-volume update. -/
open Set Metric MeasureTheory Filter Topology Paper2.WindowGNZ Paper2.FiniteGNZ
  Paper2.Selection Paper3.PoissonMarked
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Period
set_option maxHeartbeats 3600000
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω]

theorem external_weight (v : Space d → ℝ) (hv : Continuous v)
    (η : Measure (Space d)) (hη : IsLocallyFiniteMeasure η) :
    let u := field (fun x y => ENNReal.ofReal (v (x-y))) (fun _ _ => 0) η
    Measurable u ∧ ∀ a, u a ≤ 1 := by
  intro u
  have hp : Measurable (Function.uncurry (fun x y => ENNReal.ofReal (v (x-y)))) :=
    (hv.measurable.comp (measurable_fst.sub measurable_snd)).ennreal_ofReal
  obtain ⟨V,hV,h⟩ := field_version (q:=fun _ _ => 0) hp measurable_const
  have he : u = fun a => V (η,a) := funext fun a => (h η hη a).symm
  refine ⟨he.symm ▸ (show Measurable (fun a => V (η,a)) from hV.comp
    (measurable_const.prodMk measurable_id)),?_⟩
  intro a
  simp only [u,field,lintegral_zero]
  exact repulsive_factor_le _

theorem dlr_local_fourth (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → Measure (Space d)) (hm : Measurable Z) (hl : ∀ᵐ sample ∂P, IsLocallyFiniteMeasure (Z sample))
    {s : Set (Space d)} (hs : MeasurableSet s) [IsFiniteMeasure (volume.restrict s)]
    {v : Space d → ℝ} (hv : Continuous v) (hr : ∀ x y, ‖x‖ = ‖y‖ → v x = v y)
    {H : ℝ} (hh : 0 ≤ H) (hsmall : ∀ x ∈ s, ∀ y ∈ s, v (x-y) = 10*H)
    (hd : Resamples P Z s (volume.restrict s) (ENNReal.ofReal (Real.exp H))
      (field (fun x y => ENNReal.ofReal (v (x-y))) (fun _ _ => 0)) (repulsion v)) :
    (∫⁻ ξ, (ξ s)^4 ∂P.map Z) ≤ 1 + 8*(volume s)^2 + 6*(volume s)^3 + (volume s)^4 := by
  obtain ⟨B,_,hK,hB⟩ := radial_tuple_law P Z hm hl hs hv hd
  let F (ξ : Measure (Space d)) := (ξ s)^4
  let G (x : Box (Space d)) := F (fill 0 x.2)
  have hf : Measurable F := (Measure.measurable_coe hs).pow_const _
  have hz : Measurable (fun x : Box (Space d) => fill 0 x.2) := on_strata (fun n => fill_meas 0 n)
  have hg : Measurable G := hf.comp hz
  have hres : Measurable (fun ξ : Measure (Space d) => ξ.restrict s) := by
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    simp only [Measure.restrict_apply hA]
    exact Measure.measurable_coe (hA.inter hs)
  have he : (∫⁻ ξ, (ξ s)^4 ∂P.map Z) = ∫⁻ x, G x ∂B := by
    change _ = ∫⁻ x, F (fill 0 x.2) ∂B
    rw [← lintegral_map hf hz,hB,lintegral_map hf hres]
    simp only [F,Measure.restrict_apply hs,inter_self]
  rw [he,hK G hg]
  refine le_trans (b := ∫⁻ _ : Ω, 1 + 8*(volume s)^2 + 6*(volume s)^3 + (volume s)^4 ∂P) ?_ (by simp)
  apply lintegral_mono_ae
  filter_upwards [hl] with sample hsample
  haveI : IsLocallyFiniteMeasure (Z sample) := hsample
  obtain ⟨hu,bu⟩ := external_weight v hv ((Z sample).restrict sᶜ)
    (Measure.isLocallyFiniteMeasure_of_le Measure.restrict_le_self)
  have h := exterior_fourth_bound (volume.restrict s) hu bu hv hr hh hs hsmall
  rw [Measure.restrict_apply hs,inter_self] at h
  have hg' : G = fun x : Box (Space d) => (localN s x.2:ℝ≥0∞)^4 := by
    funext x
    have he' : fill 0 x.2 s = (localN s x.2:ℝ≥0∞) := by
      simpa only [fromOrigin,sub_zero] using view_count 0 x hs
    simp only [G,F,he']
  rw [hg']
  exact h

#print axioms external_weight
#print axioms dlr_local_fourth
end Paper2.Period
