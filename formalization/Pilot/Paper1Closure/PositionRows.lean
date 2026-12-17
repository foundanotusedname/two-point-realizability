import Pilot.Paper1Closure.CombinedRows

/-! Retaining all displacements before summing the row. For each fixed
position in a retained box, the normalized count variance gives exactly
the mass that the boundary-crossing part must cancel. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1.Boxes
noncomputable section
namespace Paper1.Closure.Tiling
variable {d n : ℕ}

theorem position_support (D : Site d n → Site d n → ℝ) (i : Site d n) (h : Grid d)
    (hh : h ∉ offsets d n) : byPosition h D () i = 0 := by
  refine sum_eq_zero fun j _ => if_neg ?_
  exact fun he => hh ((mem_offsets h).mpr ⟨i,j,he⟩)

theorem position_total (D : Site d n → Site d n → ℝ) (i : Site d n) :
    (∑' h : Grid d, byPosition h D () i) = ∑ j, D i j := by
  rw [tsum_eq_sum (s:=offsets d n) (position_support D i)]
  unfold byPosition
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  have he : diff i j ∈ offsets d n := (mem_offsets _).mpr ⟨i,j,rfl⟩
  simp [he]

theorem position_bound (D : Site d n → Site d n → ℝ) (i : Site d n) (h : Grid d) :
    |byPosition h D () i| ≤ ∑ k, ∑ j, |D k j| := by
  apply (abs_sum_le_sum_abs _ _).trans
  refine le_trans ?_ (single_le_sum (f:=fun k => ∑ j, |D k j|)
    (fun k _ => sum_nonneg fun j _ => abs_nonneg _) (mem_univ i))
  refine sum_le_sum fun j _ => ?_
  split
  · exact le_rfl
  · rw [abs_zero]
    exact abs_nonneg _

theorem position_actual_total [NeZero n] (μ : Measure (Field d)) [IsProbabilityMeasure μ]
    (hd : 2 ≤ d) {φ : ℝ} (hp : 0 < φ) (hq : φ < 1) (hn : 8/min φ (1-φ) ≤ (n:ℝ))
    (i : Site d n) : (∑' h : Grid d, byPosition h (correctedMoment (n:=n) μ
      (FlowInput.cubeLaw φ d n) φ) () i) = 1/(3*(n:ℝ)) := by
  rw [position_total]
  exact Refined.averaged_box_row μ hd hp hq hn i

#print axioms position_support
#print axioms position_total
#print axioms position_bound
#print axioms position_actual_total
end Paper1.Closure.Tiling
end
