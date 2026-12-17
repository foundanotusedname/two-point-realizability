import Pilot.Paper1Tail.PlanarFill

/-! Simultaneous exact counts for all cells, even for data-dependent
choices of their integer totals, and the exact uniform law of their ranks. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1.Boxes Paper1.Closure
open Paper1.Closure.JoinedInput (rank rank_injective)
noncomputable section
namespace Paper1Tail.PlanarFill
set_option maxHeartbeats 1500000
local instance exactSpace (N : ℕ) : MeasurableSpace (Finset (Fin N)) := AllMarks.valueSpace N
local instance exactSingle (N : ℕ) : MeasurableSingletonClass (Finset (Fin N)) := AllMarks.valueSingle N
variable {d : ℕ}

def rankEquiv (c : Grid d) (A : Finset (Grid d)) : ↥A ≃ Fin A.card :=
  Equiv.ofBijective (fun x => rank c A x x.property)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨rank_injective c A,by simp⟩)

theorem rank_uniform (c : Grid d) (j : AllMarks.Index) :
    MeasurePreserving (fun w : Marks d => w c j) (law d) (AllMarks.marginal j) := by
  refine ⟨(measurable_pi_apply j).comp (measurable_pi_apply c),?_⟩
  change (iid AllMarks.source (Grid d)).map ((fun a : AllMarks.Label => a j) ∘ (fun w => w c)) = _
  rw [← Measure.map_map (measurable_pi_apply j) (measurable_pi_apply c),eval_law,AllMarks.coordinate]

theorem simultaneous (d : ℕ) : ∀ᵐ w ∂law d, ∀ c j, (w c j).card = j.2.val := by
  apply ae_all_iff.mpr
  intro c
  apply ae_all_iff.mpr
  intro j
  exact (rank_uniform c j).quasiMeasurePreserving.ae (RandomFilling.law_count (AllMarks.legal j))

theorem value_sum (c : Grid d) (A : Finset (Grid d)) (m : ℝ) (w : Marks d) :
    (∑ x ∈ A, value c A m x w) = ((w c ⟨A.card,ticket A.card m⟩).card:ℝ) := by
  let X := w c ⟨A.card,ticket A.card m⟩
  calc
    _ = ∑ x : ↥A, value c A m x.val w := (sum_attach A (fun x => value c A m x w)).symm
    _ = ∑ a : Fin A.card, occ a X :=
      Fintype.sum_equiv (rankEquiv c A) _ _ fun x => value_eq c x.property m w
    _ = (X.card:ℝ) := by
      simp only [occ,← sum_filter]
      have he : univ.filter (fun a => a ∈ X) = X := by ext; simp
      rw [he]
      simp

theorem exact_counts (d : ℕ) : ∀ᵐ w ∂law d, ∀ c (A : Finset (Grid d)) (m : ℝ),
    Feasible A.card m → (∑ x ∈ A, value c A m x w) = m := by
  filter_upwards [simultaneous d] with w hw
  intro c A m h
  rw [value_sum,hw]
  exact ticket_cast h

#print axioms rankEquiv
#print axioms rank_uniform
#print axioms simultaneous
#print axioms value_sum
#print axioms exact_counts
end Paper1Tail.PlanarFill
end
