import Pilot.Paper1Closure.FixedLaw
import Pilot.Paper1Closure.IndependentMarks

/-! The full-box contribution at a general target density. Conditional on
the count we use the legal fixed-count law and keep centering at the
original density. Averaging over the count yields the matrix projection. -/
open Finset Paper1Full.Resampling Paper1.Boxes MeasureTheory
noncomputable section
namespace Paper1.Closure
variable {d n : ℕ} [NeZero n] {μ : Measure (Field d)} {I : Type} [Fintype I]

omit [NeZero n] in
theorem weighted_project (r : I → ℝ) (D : I → Site d n → Site d n → ℝ) (h : Grid d) :
    weighted r (fun i => projectBox (D i) h) = projectBox (fun x y => weighted r (fun i => D i x y)) h := by
  unfold weighted projectBox
  simp only [← mul_div_assoc,← sum_div,mul_sum]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  exact sum_congr rfl fun i _ => by ring

theorem random_projection (μ : Measure (Field d)) (r : I → ℝ) (K : I → ℕ) (φ : ℝ) (h : Grid d) :
    weighted r (fun i => avg (fixedLaw μ n (K i)) (fun X => displacement h (pairMatrix φ X))) =
      fullBox (n:=n) μ r K φ h := by
  simp_rw [fixed_avg,corrected_projection,avg_project]
  rw [weighted_project]
  unfold fullBox after
  apply congrArg (fun D => projectBox D h)
  funext x y
  exact (joint_avg μ n r (fun z => avg (editLaw z.2 (K z.1)) (fun U => pairMatrix φ (correct z.2 (K z.1) U) x y))).symm

theorem law_all_counts (μ : Measure (Field d)) [IsProbabilityMeasure μ] (n : ℕ) [NeZero n]
    (j : Fin (n^d+1)) : Legal j.val ((j.val:ℝ)/(n:ℝ)^d) (fixedLaw μ n j.val) :=
  fixed_legal (by omega)

variable [MeasurableSpace (Finset (Site d n))] [MeasurableSingletonClass (Finset (Site d n))]

theorem box_mark_mean (μ : Measure (Field d)) [IsProbabilityMeasure μ] (b : Grid d) (j : Fin (n^d+1)) (x : Site d n) :
    (∫ w, occ x (w b j) ∂iid (Marks.source (law_all_counts μ n)) (Grid d)) = (j.val:ℝ)/(n:ℝ)^d :=
  Marks.selected_mean (law_all_counts μ n) b j x

theorem box_mark_cross (μ : Measure (Field d)) [IsProbabilityMeasure μ] {b c : Grid d} (hne : b ≠ c)
    (j l : Fin (n^d+1)) (x y : Site d n) :
    (∫ w, occ x (w b j)*occ y (w c l) ∂iid (Marks.source (law_all_counts μ n)) (Grid d)) =
      ((j.val:ℝ)/(n:ℝ)^d)*((l.val:ℝ)/(n:ℝ)^d) :=
  Marks.distinct_pair (law_all_counts μ n) hne j l x y

theorem box_mark_projection [IsProbabilityMeasure μ] (r : Fin (n^d+1) → ℝ)
    (φ : ℝ) (h b : Grid d) :
    weighted r (fun j => ∫ w, displacement h (pairMatrix φ (w b j))
      ∂iid (Marks.source (law_all_counts μ n)) (Grid d)) = fullBox (n:=n) μ r Fin.val φ h := by
  have he (j : Fin (n^d+1)) := Marks.selected_expect (law_all_counts μ n) b j
    (fun X => displacement h (pairMatrix φ X))
  simp_rw [he]
  exact random_projection μ r Fin.val φ h

#print axioms weighted_project
#print axioms random_projection
#print axioms law_all_counts
#print axioms box_mark_mean
#print axioms box_mark_cross
#print axioms box_mark_projection
end Paper1.Closure
end
