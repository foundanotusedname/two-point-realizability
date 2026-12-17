import Pilot.Paper3Full.PoissonSpatial

/-! Real integrable sums on the space of ordered Poisson samples. -/
open MeasureTheory Real Paper3.PoissonSample Paper3.PoissonSpatial Paper3.PoissonInsertion
open scoped ENNReal NNReal
noncomputable section
namespace Paper2.Rare
variable {E : Type} [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
    {f : E → ℝ}

def orderedSum (f : E → ℝ) (z : Batch E) := ∑ i, f (z.2 i)

theorem orderedSum_meas (hf : Measurable f) : Measurable (orderedSum f) := by
  apply batch_meas
  intro n
  change Measurable (fun x : Fin n → E => ∑ i, f (x i))
  exact Finset.measurable_sum _ fun i _ => hf.comp (measurable_pi_apply i)

theorem ordered_nonneg (s : ℝ≥0) (hf : Measurable f) (hi : Integrable f μ)
    (hn : ∀ a, 0 ≤ f a) :
    Integrable (orderedSum f) (law μ s) ∧
      (∫ z, orderedSum f z ∂law μ s) = (s:ℝ) * ∫ x, f x ∂μ := by
  let F := fun a (_ : Multiset E) => ENNReal.ofReal (f a)
  have ht (n : ℕ) : Measurable (test F n) := (hf.comp measurable_fst).ennreal_ofReal
  have he : (fun z => ENNReal.ofReal (orderedSum f z)) =
      (fun z : Batch E => sumRemoved F z.1 z.2) := by
    funext z
    rw [orderedSum,ENNReal.ofReal_sum_of_nonneg (fun i _ => hn _)]
    rcases z with ⟨_|n,x⟩
    · simp [sumRemoved]
    · rfl
  have hj : (∫⁻ z, ENNReal.ofReal (orderedSum f z) ∂law μ s) =
      ENNReal.ofReal ((s:ℝ) * ∫ x, f x ∂μ) := by
    rw [he,spatial_mecke μ F s ht,ENNReal.ofReal_mul s.coe_nonneg,
      ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn)]
    simp [F]
  have hp : ∀ᵐ z ∂law μ s, 0 ≤ orderedSum f z :=
    ae_of_all _ fun _ => Finset.sum_nonneg (fun _ _ => hn _)
  have hi' := (lintegral_ofReal_ne_top_iff_integrable
    (orderedSum_meas hf).aestronglyMeasurable hp).mp (by rw [hj]; exact ENNReal.ofReal_ne_top)
  rw [← ofReal_integral_eq_lintegral_ofReal hi' hp] at hj
  refine ⟨hi',?_⟩
  have he' := congrArg ENNReal.toReal hj
  rwa [ENNReal.toReal_ofReal (integral_nonneg_of_ae hp),ENNReal.toReal_ofReal
    (mul_nonneg s.coe_nonneg (integral_nonneg hn))] at he'

theorem ordered_moment (s : ℝ≥0) (hf : Measurable f) (hi : Integrable f μ) :
    Integrable (orderedSum f) (law μ s) ∧
      (∫ z, orderedSum f z ∂law μ s) = (s:ℝ) * ∫ x, f x ∂μ := by
  have hab : Measurable (fun x => |f x|) := continuous_abs.measurable.comp hf
  obtain ⟨ha,hb⟩ := ordered_nonneg s hab hi.abs (fun _ => abs_nonneg _)
  obtain ⟨hc,hd⟩ := ordered_nonneg s (hf.add hab)
    (show Integrable (fun x => f x + |f x|) μ from hi.add hi.abs)
    (fun x => by linarith [neg_le_abs (f x)])
  have he : orderedSum f = fun z => orderedSum (fun x => f x + |f x|) z -
      orderedSum (fun x => |f x|) z := by
    funext z
    simp only [orderedSum,Finset.sum_add_distrib,add_sub_cancel_right]
  rw [he]
  refine ⟨hc.sub ha,?_⟩
  rw [integral_sub hc ha,hd,hb,integral_add hi hi.abs]
  ring

#print axioms orderedSum
#print axioms orderedSum_meas
#print axioms ordered_nonneg
#print axioms ordered_moment
end Paper2.Rare
end
