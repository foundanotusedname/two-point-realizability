import Pilot.Paper2Full.RadialShiftInsert
import Pilot.Paper2Full.BoltzmannCampbell

/-! In observation coordinates the insertion integral is exactly a
Lebesgue integral over the intersection with the shifted physical box. -/
open Set MeasureTheory Paper3.PoissonMarked Paper2.FiniteGNZ Paper2.WindowGNZ
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 2800000
variable {d : ℕ}

theorem shifted_box_integral {s S : Set (Space d)} (hs : MeasurableSet s) (hS : MeasurableSet S)
    (t : Space d) {F : Space d → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ a in (fun a => a-t) ⁻¹' s, F (a-t) ∂volume.restrict S) =
      ∫⁻ a in s ∩ (fun y => y+t) ⁻¹' S, F a := by
  have hm : Measurable (fun a : Space d => a-t) := measurable_id.sub measurable_const
  have hb : MeasurableSet (s ∩ (fun y => y+t) ⁻¹' S) :=
    hs.inter (hS.preimage (measurable_id.add measurable_const))
  rw [Measure.restrict_restrict (hs.preimage hm),← lintegral_indicator ((hs.preimage hm).inter hS),
    ← lintegral_indicator hb]
  refine Eq.trans ?_ ((measurePreserving_sub_right volume t).lintegral_comp (hf.indicator hb))
  apply lintegral_congr
  intro a
  simp only [indicator,mem_inter_iff,mem_preimage,sub_add_cancel]

def proposal (z : ℝ≥0∞) (v : Space d → ℝ) (H : Measure (Space d) → ℝ≥0∞)
    (a : Space d) (ξ : Measure (Space d)) := z * rateField v ξ a * H (ξ + Measure.dirac a)

theorem proposal_family_meas {Ω : Type} [MeasurableSpace Ω] {Z : Ω → Measure (Space d)}
    (hm : Measurable Z) (hl : ∀ ω, IsLocallyFiniteMeasure (Z ω)) (z : ℝ≥0∞)
    {v : Space d → ℝ} (hv : Continuous v) {H : Measure (Space d) → ℝ≥0∞} (hh : Measurable H) :
    Measurable (fun p : Space d × Ω => proposal z v H p.1 (Z p.2)) := by
  have hp : Measurable (Function.uncurry (fun x y : Space d => ENNReal.ofReal (v (x-y)))) :=
    (hv.measurable.comp (measurable_fst.sub measurable_snd)).ennreal_ofReal
  obtain ⟨V,hV,eV⟩ := field_version hp (q:=fun _ _ => 0) measurable_const
  have hV' : Measurable (fun p : Space d × Ω => rateField v (Z p.2) p.1) := by
    have he : (fun p : Space d × Ω => rateField v (Z p.2) p.1) = fun p => V (Z p.2,p.1) :=
      funext fun p => (eV _ (hl p.2) p.1).symm
    rw [he]
    exact hV.comp ((hm.comp measurable_snd).prodMk measurable_fst)
  exact (measurable_const.mul hV').mul
    (hh.comp ((hm.comp measurable_snd).add (Measure.measurable_dirac.comp measurable_fst)))

theorem shifted_window_exact {S : Set (Space d)} (hS : MeasurableSet S)
    [IsFiniteMeasure (volume.restrict S)] {z : ℝ≥0∞} (hz : z ≠ ∞)
    {v : Space d → ℝ} (hv : Continuous v) (hr : ∀ x y, ‖x‖ = ‖y‖ → v x = v y)
    (t : Space d) {s : Set (Space d)} (hs : MeasurableSet s)
    {H : Measure (Space d) → ℝ≥0∞} (hh : Measurable H) :
    let P := law (volume.restrict S) z (fun _ => 1) (repulsion v)
    (∫⁻ x, fromOrigin t x s * H (fromOrigin t x) ∂P) =
      ∫⁻ a in s ∩ (fun y => y+t) ⁻¹' S, ∫⁻ x, proposal z v H a (fromOrigin t x) ∂P := by
  intro P
  obtain ⟨hk,_,bk⟩ := repulsion_data hv hr
  haveI : IsProbabilityMeasure P := law_probability _ measurable_const hk
    (partition_ne_top _ hz (fun _ => le_rfl) bk)
  have hm : Measurable (fromOrigin t) := fromOrigin_measurable.comp (measurable_const.prodMk measurable_id)
  have hl (x : Box (Space d)) : IsLocallyFiniteMeasure (fromOrigin t x) :=
    fill_finite (η:=0) inferInstance (fun i => x.2 i - t)
  have hf : Measurable (fun a => ∫⁻ x, proposal z v H a (fromOrigin t x) ∂P) :=
    (proposal_family_meas hm hl z hv hh).lintegral_prod_right' (ν:=P)
  exact (translated_insert (volume.restrict S) hz hv hr t hs hh).trans (shifted_box_integral hs hS t hf)

#print axioms shifted_box_integral
#print axioms proposal_family_meas
#print axioms shifted_window_exact
end Paper2.Selection
end
