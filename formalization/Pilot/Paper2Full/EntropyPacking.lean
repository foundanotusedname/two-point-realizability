import Pilot.Paper2Full.EventTest
import Pilot.Paper2Full.EntropyIndependent

/-! A discrepancy on a fixed observable forces an extensive relative entropy
cost when disjoint copies of that observable are independent under the reference. -/
open MeasureTheory InformationTheory Real ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace Paper2.Rare
variable {X Y I : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {P Q : Measure X} {μ ν : Measure Y} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem event_measurable {A : Set Y} (ha : MeasurableSet A) (q t : ℝ) :
    Measurable (eventTest A q t) := (measurable_const.indicator ha).sub measurable_const

theorem packed_events (S : Finset I) {F : I → X → Y} (hf : ∀ i, Measurable (F i))
    (hint : iIndepFun F Q) (hP : ∀ i ∈ S, P.map (F i) = μ) (hQ : ∀ i ∈ S, Q.map (F i) = ν)
    {A : Set Y} (ha : MeasurableSet A) (t : ℝ) :
    ENNReal.ofReal (S.card * (μ.real A * t - log (ν.real A*exp t + (1-ν.real A)))) ≤ klDiv P Q := by
  let f := eventTest A (ν.real A) t
  have hm : Measurable f := event_measurable ha _ _
  have he : Measurable (fun y => exp (f y)) := hm.exp
  have hp (i : I) (hi : i ∈ S) : Integrable (f ∘ F i) P ∧
      (∫ x, f (F i x) ∂P) = μ.real A * t - log (ν.real A*exp t + (1-ν.real A)) := by
    rw [← integral_map (hf i).aemeasurable hm.aestronglyMeasurable,
      ← integrable_map_measure hm.aestronglyMeasurable (hf i).aemeasurable,hP i hi]
    exact event_integral μ ha _ _
  have hq (i : I) (hi : i ∈ S) : Integrable ((fun y => exp (f y)) ∘ F i) Q ∧
      (∫ x, exp (f (F i x)) ∂Q) = 1 := by
    rw [← integral_map (hf i).aemeasurable he.aestronglyMeasurable,
      ← integrable_map_measure he.aestronglyMeasurable (hf i).aemeasurable,hQ i hi]
    exact event_exponential ν ha _
  exact entropy_independent S (f:=fun i x => f (F i x)) (fun i => hm.comp (hf i))
    (hint.comp (fun _ => f) fun _ => hm) (fun i hi => (hq i hi).1) (fun i hi => (hq i hi).2)
    (fun i hi => (hp i hi).1) (fun i hi => (hp i hi).2)

theorem packing_cost (hne : μ ≠ ν) :
    ∃ a : ℝ, 0 < a ∧ ∀ (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
      (S : Finset I) (F : I → X → Y), (∀ i, Measurable (F i)) → iIndepFun F Q →
      (∀ i ∈ S, P.map (F i) = μ) → (∀ i ∈ S, Q.map (F i) = ν) →
      ENNReal.ofReal (S.card*a) ≤ klDiv P Q := by
  obtain ⟨A,t,ha,ht⟩ := separating_event hne
  exact ⟨_,ht,fun _ _ _ _ S _ hf hi hp hq => packed_events S hf hi hp hq ha t⟩

#print axioms event_measurable
#print axioms packed_events
#print axioms packing_cost
end Paper2.Rare
end
