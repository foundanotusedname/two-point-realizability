import Pilot.Paper1Tail.PlanarLinear
import Pilot.Paper1Tail.PlanarSigns

/-! Exact cell row sum. It is enough that finitely many cells of the
partition cover the 2S-neighborhood of E. No control of distant cells is
needed for this identity. -/
open MeasureTheory Metric Set Paper1Tail.Kernel
open scoped ENNReal
noncomputable section
namespace Paper1Tail.Planar
variable {I : Type*} {E : Set Plane} {S ε : ℝ}

theorem partition_overlap (A : Finset I) (F : I → Set Plane) (hE : MeasurableSet E)
    (hF : ∀ i ∈ A, MeasurableSet (F i)) (hm : volume E ≠ ∞)
    (hp : ∀ x ∈ E, ∀ y, dist x y ≤ 2*S → ∃! i, i ∈ A ∧ y ∈ F i)
    {z : Plane} (hz : ‖z‖ ≤ 2*S) : ∑ i ∈ A, overlap E (F i) z = volume.real E := by
  have ht (x : Plane) : ∑ i ∈ A, cell E x * cell (F i) (x+z) = cell E x := by
    by_cases h : x ∈ E
    · obtain ⟨i,⟨hi,hy⟩,hu⟩ := hp x h (x+z) (by rw [dist_self_add_right]; exact hz)
      rw [Finset.sum_eq_single_of_mem i hi]
      · simp [cell,hy]
      · intro j hj hji
        have hn : x+z ∉ F j := fun hc => hji (hu j ⟨hj,hc⟩)
        simp [cell,hn]
    · simp [cell,h]
  unfold overlap
  rw [← integral_finset_sum A (fun i hi => cell_product_int hE (hF i hi) hm z)]
  simp_rw [ht]
  rw [cell,integral_indicator_const _ hE,smul_eq_mul,mul_one]

theorem H_row (he : 0 < ε) (ht : closedBall equilateral ε ⊆ {u | Good u}) (hs : 0 < S)
    (A : Finset I) (F : I → Set Plane) (hE : MeasurableSet E)
    (hF : ∀ i ∈ A, MeasurableSet (F i)) (hm : volume E ≠ ∞)
    (hp : ∀ x ∈ E, ∀ y, dist x y ≤ 2*S → ∃! i, i ∈ A ∧ y ∈ F i) :
    ∑ i ∈ A, H ε S E (F i) = 0 := by
  let f := fun i => overlap E (F i)
  have h₁ (i) (hi : i ∈ A) : Measurable (f i) := overlap_meas hE (hF i hi)
  have h₂ (i) (hi : i ∈ A) (z) : |f i z| ≤ volume.real E := overlap_bound hE (hF i hi) hm z
  change ∑ i ∈ A, action ε S (f i) = 0
  rw [← action_sum he ht hs A f h₁ h₂,← action_sub_const ε S _ (volume.real E)]
  refine action_vanish he ht hs ((Finset.measurable_sum A h₁).sub measurable_const)
    (M:=(∑ _i ∈ A, volume.real E) + |volume.real E|) ?_ ?_
  · intro z
    exact (abs_sub _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i hi => h₂ i hi z)) le_rfl)
  · intro z hz
    exact sub_eq_zero.mpr (partition_overlap A F hE hF hm hp hz)

#print axioms partition_overlap
#print axioms H_row
end Paper1Tail.Planar
end
