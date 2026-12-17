import Pilot.Paper2Full.EntropyVariational
import Pilot.Paper2Full.EntropyCopies

/-! Exact lower bound for the joint relative entropy, with independent
reference coordinates and identically distributed marginals. -/
open MeasureTheory InformationTheory Real ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace Paper2.Rare
variable {X Y I : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {P Q : Measure X} {μ ν : Measure Y} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem sharp_test (S : Finset I) {F : I → X → Y} (hf : ∀ i, Measurable (F i))
    (hint : iIndepFun F Q) (hP : ∀ i ∈ S, P.map (F i) = μ) (hQ : ∀ i ∈ S, Q.map (F i) = ν)
    {r : ℝ} (hr : ENNReal.ofReal r < klDiv μ ν) :
    ENNReal.ofReal (S.card * r) ≤ klDiv P Q := by
  obtain ⟨f,hm,hi,hj,hk,hl⟩ := entropy_variational hr
  have he : Measurable (fun y => exp (f y)) := hm.exp
  have hp (i : I) (h : i ∈ S) : Integrable (f ∘ F i) P ∧
      (∫ x, f (F i x) ∂P) = ∫ y, f y ∂μ := by
    rw [← integral_map (hf i).aemeasurable hm.aestronglyMeasurable,
      ← integrable_map_measure hm.aestronglyMeasurable (hf i).aemeasurable,hP i h]
    exact ⟨hi,rfl⟩
  have hq (i : I) (h : i ∈ S) : Integrable ((fun y => exp (f y)) ∘ F i) Q ∧
      (∫ x, exp (f (F i x)) ∂Q) = 1 := by
    rw [← integral_map (hf i).aemeasurable he.aestronglyMeasurable,
      ← integrable_map_measure he.aestronglyMeasurable (hf i).aemeasurable,hQ i h]
    exact ⟨hj,hk⟩
  exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hl.le (Nat.cast_nonneg S.card))).trans
    (entropy_independent S (f:=fun i x => f (F i x)) (fun i => hm.comp (hf i))
      (hint.comp (fun _ => f) fun _ => hm) (fun i h => (hq i h).1) (fun i h => (hq i h).2)
      (fun i h => (hp i h).1) (fun i h => (hp i h).2))

theorem sharp_packing (S : Finset I) {F : I → X → Y} (hf : ∀ i, Measurable (F i))
    (hint : iIndepFun F Q) (hP : ∀ i ∈ S, P.map (F i) = μ) (hQ : ∀ i ∈ S, Q.map (F i) = ν) :
    (S.card:ℝ≥0∞) * klDiv μ ν ≤ klDiv P Q := by
  apply ENNReal.mul_le_of_forall_lt
  intro a ha b hb
  obtain ⟨r,_,hbr,hr⟩ := ENNReal.lt_iff_exists_real_btwn.mp hb
  refine (mul_le_mul' ha.le hbr.le).trans ?_
  simpa only [ENNReal.ofReal_mul (Nat.cast_nonneg S.card),ENNReal.ofReal_natCast] using
    sharp_test S hf hint hP hQ hr

#print axioms sharp_test
#print axioms sharp_packing
end Paper2.Rare
end
