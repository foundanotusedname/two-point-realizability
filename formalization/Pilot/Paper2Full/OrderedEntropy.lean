import Pilot.Paper2Full.OrderedMoment
import Pilot.Paper2Full.OrderedRatio
import Pilot.Paper2Full.EntropyLikelihood

/-! Entropy of ordered samples, and its contraction to the observed sample. -/
open MeasureTheory InformationTheory Real Paper3.PoissonSample
open scoped ENNReal NNReal
noncomputable section
namespace Paper2.Rare
variable {E Y : Type} [MeasurableSpace E] [MeasurableSpace Y]
variable {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {s t : ℝ≥0} {g : E → ℝ}

theorem batchLog_moment (s t : ℝ≥0) (hg : Measurable g) (hi : Integrable g ν) :
    Integrable (batchLog s t g) (law ν s) ∧
    (∫ z, batchLog s t g z ∂law ν s) =
      (t:ℝ) - s + s * (log ((s:ℝ)/t) + ∫ x, g x ∂ν) := by
  let c := log ((s:ℝ)/t)
  let f := fun x => c + g x
  have hm : Measurable f := measurable_const.add hg
  have hf : Integrable f ν := (integrable_const _).add hi
  obtain ⟨hj,he⟩ := ordered_moment s hm hf
  have hb : batchLog s t g = fun z => (t:ℝ) - s + orderedSum f z := by
    funext z
    simp only [batchLog,countLog,orderedSum,f,Finset.sum_add_distrib,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,c,add_assoc]
  rw [hb]
  refine ⟨(integrable_const _).add hj,?_⟩
  rw [integral_add (integrable_const _) hj,he]
  unfold f
  rw [integral_add (integrable_const _) hi,integral_const,integral_const]
  simp [c]

theorem ordered_entropy (hs : 0 < s) (ht : 0 < t) (hg : Measurable g) (hi : Integrable g ν)
    (hh : ν = μ.withDensity (fun x => ENNReal.ofReal (exp (g x)))) :
    klDiv (law ν s) (law μ t) = ENNReal.ofReal ((t:ℝ) - s +
      s * (log ((s:ℝ)/t) + ∫ x, g x ∂ν)) := by
  obtain ⟨hj,he⟩ := batchLog_moment s t hg hi
  rw [entropy_likelihood (batchLog_meas hg s t) hj (ordered_change hs ht hg hh),he]

theorem unordered_cost (hs : 0 < s) (ht : 0 < t) (hg : Measurable g) (hi : Integrable g ν)
    (hh : ν = μ.withDensity (fun x => ENNReal.ofReal (exp (g x))))
    {F : Batch E → Y} (hF : Measurable F) :
    klDiv ((law ν s).map F) ((law μ t).map F) ≤ ENNReal.ofReal ((t:ℝ) - s +
      s * (log ((s:ℝ)/t) + ∫ x, g x ∂ν)) :=
  (entropy_image hF).trans_eq (ordered_entropy hs ht hg hi hh)

#print axioms batchLog_moment
#print axioms ordered_entropy
#print axioms unordered_cost
end Paper2.Rare
end
