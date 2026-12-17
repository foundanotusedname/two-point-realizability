import Pilot.Paper1Closure.FillMoments
import Pilot.Paper1Closure.WholeShift
import Pilot.Paper1Closure.WholeAverage
import Pilot.Paper1Closure.Nonempty

/-! The all-real-density sign part of the closure theorem. The same greedy
cell, ticket and independent filling are used by every site in that cell. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1.Boxes Paper1.Boxes.Greedy Paper1.Boxes.Mixed
open Paper1Full.Conservation (shift)
open Paper1.Boxes.OldGroups Paper1.Closure.Voronoi Paper1.Closure.Tiling Paper1.Closure.Flow
open scoped Classical
noncomputable section
namespace Paper1.Closure.JoinedInput
variable {d r : ℕ} {φ : ℝ}
local instance realSignsValueSpace (N : ℕ) : MeasurableSpace (Finset (Fin N)) := AllMarks.valueSpace N
local instance realSignsUniform : IsProbabilityMeasure Paper1Phase.FluxReal.uniform := Paper1Phase.FluxReal.uniform_prob
theorem pick_bit (φ : ℝ) (r : ℕ) (x : Grid d) (w : Tape d) (a : Grid d → Bool)
    (U : Grid d → ℝ) (m : Grid d → AllMarks.Label) :
    realBit (pick φ r x) (combine w a U m) =
      realBit (fillAt φ (cellOwner r w x) (whole r w x) x) (combine w a U m) := by
  have ht : (fun z => (combine w a U m z).1.1) = w := rfl
  simp only [realBit,pick,ht,whole]

#print axioms pick_bit

theorem conditional_pair (hd : 2 ≤ d) (w : Tape d) (hw : ∀ q, (available r w q).Nonempty)
    (hc : ∀ x, FlowInput.feasible φ (whole r w x)) (x y : Grid d) :
    ∀ᵐ a ∂Arrow.law d,
      (∫ U, ∫ m, realBit (pick φ r x) (combine w a U m) * realBit (pick φ r y) (combine w a U m)
        ∂iid AllMarks.source (Grid d) ∂iid Paper1Phase.FluxReal.uniform (Grid d)) - φ^2 =
      wholeRow φ r w x y := by
  obtain ⟨hm,hs⟩ := whole_part hw
  simp only [pick_bit,wholeRow,uniformRow]
  by_cases h : y ∈ whole r w x
  · have ho : cellOwner r w y = cellOwner r w x := (in_region hw).mp h
    simp only [outside,hs x y h,if_true,add_zero,ho]
    exact fill_same hd (cellOwner r w x) (hm x) h (hc x) w
  · have hne : whole r w y ≠ whole r w x := fun he => h (he ▸ hm y)
    have ho : cellOwner r w x ≠ cellOwner r w y := by
      intro he
      exact hne (congrArg (region r w) he.symm)
    simp only [inside,h,if_false,zero_add,outside,hne]
    exact fill_different hd ho (hm x) (hm y) (hc x) (hc y) (pieces_disjoint hs x y hne.symm) w

#print axioms conditional_pair

theorem actual_statistics (hd : 2 ≤ d)
    (hc : ∀ᵐ w ∂tapeLaw d, ∀ x, FlowInput.feasible φ (whole r w x)) :
    (∫ z, realBit (pick φ r 0) z ∂iid law (Grid d)) = φ ∧
    kernel law (pick φ r 0) φ = averagedRow (d:=d) φ r := by
  let Y := pick φ r (0 : Grid d)
  have hm : Measurable (realBit Y) := bit_meas (measurable_to_countable' (pick_read hd φ r (0 : Grid d)).1)
  constructor
  · change (∫ z, realBit Y z ∂iid law (Grid d)) = φ
    rw [← sub_eq_zero,unpack _ hm (bit_bound Y) φ]
    apply integral_eq_zero_of_ae
    filter_upwards [hc,cell_local d r] with w hw hv
    have hx := (whole_part (r:=r) (w:=w) (fun q => (hv q).1)).1 0
    apply integral_eq_zero_of_ae
    filter_upwards [fill_mean hd (cellOwner r w 0) hx (hw 0) w] with a ha
    refine sub_eq_zero.mpr (Eq.trans ?_ ha)
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun U => ?_
    exact integral_congr_ae (Filter.Eventually.of_forall fun m => pick_bit φ r 0 w a U m)
  · funext y
    let F := fun z => realBit Y z * realBit Y (shift y z)
    have hm' : Measurable F := hm.mul (hm.comp (Paper1Full.Conservation.shift_meas _))
    have hb (z) : |F z| ≤ 1 := by
      unfold F
      rw [abs_mul]
      exact mul_le_one₀ (bit_bound Y z) (abs_nonneg _) (bit_bound Y _)
    change (∫ z, F z ∂iid law (Grid d)) - φ^2 = _
    rw [unpack F hm' hb,averagedRow]
    apply integral_congr_ae
    filter_upwards [hc,cell_local d r] with w hw hv
    have he : F = fun z => realBit (pick φ r 0) z * realBit (pick φ r y) z := by
      funext z
      change realBit Y z * (if process (pick φ r 0) z y then (1:ℝ) else 0) = _
      rw [pick_from_root]
      rfl
    rw [he]
    refine Eq.trans ?_ (show (∫ _ : Grid d → Bool, wholeRow φ r w 0 y ∂Arrow.law d) = _ by simp)
    exact integral_congr_ae (conditional_pair hd w (fun q => (hv q).1) hw 0 y)

theorem real_signs (hd : 2 ≤ d) (hp : 0 < φ) (hq : φ < 1) :
    ∃ D : Grid d → ℝ, FinitaryCovariance φ D ∧ (∀ y, y ≠ 0 → D y ≤ 0) ∧
      (∀ i : Fin d, D (axis d i.val) < 0) := by
  obtain ⟨r,hc,hs,ht,hneg,hstep⟩ := averaged_signs hd hp hq
  obtain ⟨hm,hk⟩ := actual_statistics hd hc
  exact ⟨_,finitary_of_readable hs ht (pick_read hd φ r 0) hm hk,hneg,hstep⟩

#print axioms actual_statistics
#print axioms real_signs
end Paper1.Closure.JoinedInput
end
