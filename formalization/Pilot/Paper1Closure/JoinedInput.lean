import Pilot.Paper1Closure.FlowInput
import Pilot.Paper1Closure.AllMarks

/-! One site law for the entire construction, and successive integrations
with respect to the independent priorities, flow inputs, and fillings. -/
open MeasureTheory Paper1Full.Resampling Paper1.Boxes Paper1.Boxes.OldGroups
noncomputable section
namespace Paper1.Closure.JoinedInput
variable {d : ℕ}

local instance (N : ℕ) : MeasurableSpace (Finset (Fin N)) := AllMarks.valueSpace N
local instance : IsProbabilityMeasure Paper1Phase.FluxReal.uniform := Paper1Phase.FluxReal.uniform_prob

abbrev Base := (ℕ → Bool) × FlowInput.Mark
abbrev Label := Base × AllMarks.Label

def baseLaw : Measure Base := (iid Greedy.fair ℕ).prod FlowInput.site
instance base_prob : IsProbabilityMeasure baseLaw := by unfold baseLaw;infer_instance

def law : Measure Label := baseLaw.prod AllMarks.source
instance law_prob : IsProbabilityMeasure law := by unfold law;infer_instance

theorem base_projection (d : ℕ) : MeasurePreserving (fun w => Prod.fst ∘ w)
    (iid law (Grid d)) (iid baseLaw (Grid d)) := by
  apply iid_push (g:=Prod.fst) (ν:=baseLaw)
  exact ⟨measurable_fst,by rw [law,Measure.map_fst_prod,measure_univ,one_smul]⟩

theorem priority_projection (d : ℕ) : MeasurePreserving (fun w => Prod.fst ∘ w)
    (iid baseLaw (Grid d)) (Greedy.tapeLaw d) := by
  apply iid_push (g:=Prod.fst) (ν:=iid Greedy.fair ℕ)
  exact ⟨measurable_fst,by rw [baseLaw,Measure.map_fst_prod,measure_univ,one_smul]⟩

theorem flow_projection (d : ℕ) : MeasurePreserving (fun w => Prod.snd ∘ w)
    (iid baseLaw (Grid d)) (iid FlowInput.site (Grid d)) := by
  apply iid_push (g:=Prod.snd) (ν:=FlowInput.site)
  exact ⟨measurable_snd,by rw [baseLaw,Measure.map_snd_prod,measure_univ,one_smul]⟩

theorem base_count (hd : 2 ≤ d) (φ : ℝ) (A : Finset (Grid d)) :
    Readable (iid baseLaw (Grid d)) (fun w => FlowInput.ticket φ A (Prod.snd ∘ w)) :=
  pull (flow_projection d) (FlowInput.ticket_read hd φ A)

theorem base_average (f : (Grid d → Base) → ℝ) (hm : Measurable f)
    (hi : Integrable f (iid baseLaw (Grid d))) :
    (∫ z, f z ∂iid baseLaw (Grid d)) =
      ∫ w, ∫ p, f (Layers.join (w,p)) ∂iid FlowInput.site (Grid d) ∂Greedy.tapeLaw d :=
  Layers.integrate (iid Greedy.fair ℕ) FlowInput.site f hm hi

theorem marks_average (f : (Grid d → Label) → ℝ) (hm : Measurable f)
    (hi : Integrable f (iid law (Grid d))) :
    (∫ z, f z ∂iid law (Grid d)) =
      ∫ w, ∫ p, f (Layers.join (w,p)) ∂iid AllMarks.source (Grid d) ∂iid baseLaw (Grid d) :=
  Layers.integrate baseLaw AllMarks.source f hm hi

theorem flow_average (f : (Grid d → FlowInput.Mark) → ℝ) (hm : Measurable f)
    (hi : Integrable f (iid FlowInput.site (Grid d))) :
    (∫ z, f z ∂iid FlowInput.site (Grid d)) =
      ∫ w, ∫ p, f (Layers.join (w,p)) ∂iid Paper1Phase.FluxReal.uniform (Grid d) ∂Arrow.law d :=
  Layers.integrate Greedy.fair Paper1Phase.FluxReal.uniform f hm hi

#print axioms Base
#print axioms Label
#print axioms baseLaw
#print axioms base_prob
#print axioms law
#print axioms law_prob
#print axioms base_projection
#print axioms priority_projection
#print axioms flow_projection
#print axioms base_count
#print axioms base_average
#print axioms marks_average
#print axioms flow_average
end Paper1.Closure.JoinedInput
end
