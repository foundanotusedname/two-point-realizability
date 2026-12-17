import Pilot.Paper3Full.PoissonCode
import Pilot.Paper3Full.PoissonTransport
import Pilot.Paper3Full.PoissonRelabel

/-! Stationarity holds for arbitrary displacement rules. For a radial rule the
whole random counting measure is invariant under every Euclidean isometry. -/
open MeasureTheory Set Paper3.PoissonSimple Paper3.PoissonPartition Paper3.PoissonMarked
open Paper3.PoissonSweep Paper3.PoissonTransport Paper3.PoissonExponent
open scoped ENNReal
noncomputable section
namespace Paper3.PoissonSymmetry
attribute [local instance] PoissonEdges.law_prob
variable {d : ℕ} {p : ℝ → ℝ} {b : Space d → ℝ}

theorem action_integral (hd : 0 < d) (hp : Measurable p) (hm : Measurable b)
    (e : Space d ≃ᵢ Space d) (he : ∀ x y, b (e x - e y) = b (x-y))
    {F : Measure (Space d) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z, F ((output p b z).map e) ∂sampleLaw (intensity d)) =
      ∫⁻ z, F (output p b z) ∂sampleLaw (intensity d) := by
  have ho : Measurable (output p b) :=
    Measure.measurable_of_measurable_coe _ (fun _ h => output_meas hp hm h)
  have hl : Measurable (fun z => F ((output p b z).map e)) := hF.comp ((Measure.measurable_map e e.continuous.measurable).comp ho)
  have hr : Measurable (fun z => F (output p b z)) := hF.comp ho
  haveI : IsLocallyFiniteMeasure (intensity d) := by unfold intensity; infer_instance
  have hs : ∀ᵐ ω ∂processLaw (intensity d), Function.Injective (point ω) :=
    (ae_simple d hd).mono fun _ h => h.2.2
  unfold sampleLaw
  rw [lintegral_prod _ hl.aemeasurable,lintegral_prod _ hr.aemeasurable]
  refine PoissonCode.invariant (intensity_preserving e) hs hl.lintegral_prod_right'
    hr.lintegral_prod_right' ?_
  intro ω η a ha
  have hed (x y : SpaceTime d) : escape b (spaceTimeMap e x) (spaceTimeMap e y) = escape b x y := by
    simp only [escape, PoissonTime.hazard,spaceTimeMap_apply,he]
  simp_rw [← projected_map]
  unfold output
  refine lintegral_projected_relabel a ?_ ?_ ?_ hF
  · intro i
    exact congrArg Prod.fst (ha i)
  · intro i
    rw [← ha]
    rfl
  · intro i j
    rw [← ha,← ha,hed]

theorem action_law (hd : 0 < d) (hp : Measurable p) (hm : Measurable b)
    (e : Space d ≃ᵢ Space d) (he : ∀ x y, b (e x - e y) = b (x-y)) :
    (sampleLaw (intensity d)).map (fun z => (output p b z).map e) =
      (sampleLaw (intensity d)).map (output p b) := by
  have ho : Measurable (output p b) :=
    Measure.measurable_of_measurable_coe _ (fun _ h => output_meas hp hm h)
  have hl : Measurable (fun z => (output p b z).map e) := (Measure.measurable_map e e.continuous.measurable).comp ho
  ext A hA
  let F := A.indicator (fun _ => (1:ℝ≥0∞))
  have hF : Measurable F := measurable_const.indicator hA
  have h := action_integral hd hp hm e he hF
  rw [← lintegral_map hF hl,← lintegral_map hF ho] at h
  simpa only [F,lintegral_indicator hA,setLIntegral_one] using h

theorem isotropic (hd : 0 < d) (hp : Measurable p) (hm : Measurable b)
    (hb : ∀ x y, ‖x‖ = ‖y‖ → b x = b y) (e : Space d ≃ᵢ Space d) :
    (sampleLaw (intensity d)).map (fun z => (output p b z).map e) =
      (sampleLaw (intensity d)).map (output p b) :=
  action_law hd hp hm e (radial_sub e hb)

theorem stationary (hd : 0 < d) (hp : Measurable p) (hm : Measurable b) (v : Space d) :
    (sampleLaw (intensity d)).map (fun z => (output p b z).map (fun x => v+x)) =
      (sampleLaw (intensity d)).map (output p b) := by
  apply action_law hd hp hm (IsometryEquiv.addLeft v)
  intro x y
  simp

#print axioms action_integral
#print axioms action_law
#print axioms isotropic
#print axioms stationary
end Paper3.PoissonSymmetry
end
