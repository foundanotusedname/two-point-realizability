import Pilot.Paper1Closure.CenterMass
import Pilot.Paper1Closure.Range
import Pilot.Paper1Closure.RowNorm

/-! Conditional signs, finite range and exact zero row for the Voronoi
partition under the actual iid priority law. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1.Boxes.Greedy Paper1.Boxes.OldGroups
open Paper1.Closure.Voronoi Paper1.Closure.Flow
noncomputable section
namespace Paper1.Closure.Tiling
variable {d a r : ℕ} {φ : ℝ}

def wholeRow (φ : ℝ) (r : ℕ) (w : Tape d) (x : Grid d) :=
  uniformRow (axis d 0) (axis d 1) φ (whole r w) x

theorem whole_conditional (hd : 2 ≤ d) (hp : 0 < φ) (hq : φ < 1) (ha : 0 < a)
    (hs : 4*(d:ℤ)*(a:ℤ)^2 ≤ (r:ℤ)^2)
    (hb : 4*(2*(r:ℝ)+1)^(d-1) ≤ min φ (1-φ)*(2*(a:ℝ)+1)^d) :
    ∀ᵐ w ∂tapeLaw d,
      (∀ x, (∑' y, wholeRow φ r w x y) = 0 ∧ (∑' y, |wholeRow φ r w x y|) = 2*(φ*(1-φ)) ∧
        (∀ y, y-x ∉ box d (4*r+1) → wholeRow φ r w x y = 0) ∧
        (∀ y, y ≠ x → wholeRow φ r w x y ≤ 0)) ∧
      (centers (Voronoi.ball d r) w 0 → ∀ i : Fin d, wholeRow φ r w 0 (axis d i.val) < 0) := by
  filter_upwards [cell_local d r] with w hw
  have hw' := fun q => (hw q).1
  obtain ⟨hm,hc⟩ := whole_part hw'
  have ha' : 0 ≤ min φ (1-φ) := le_min hp.le (sub_nonneg.mpr hq.le)
  have hcap (x : Grid d) :
      (boundarySize (axis d 0) (axis d 1) (whole r w x):ℝ) ≤ min φ (1-φ)*(whole r w x).card :=
    cell_capacity hd hw' (cell_member (hw' x)).1 hs ha' hb
  have hn (x : Grid d) := feasible_card hd ⟨x,hm x⟩ (hcap x)
  constructor
  · intro x
    refine ⟨uniformRow_sum _ _ φ hm hc x (hn x),row_abs hp hq hm hc x (hn x) (hcap x),?_,?_⟩
    · exact fun y h => uniform_range φ hm hc (whole_radius hw') h
    · exact fun y h => (uniformRow_sign hp hq h (hn x) (hcap x)).1
  · intro h i
    exact (uniformRow_sign hp hq (axis_ne i) (hn 0) (hcap 0)).2 (owns_neighbor h hw' ha hs i)

theorem whole_parameters (hd : 2 ≤ d) (hp : 0 < φ) (hq : φ < 1) :
    ∃ r : ℕ, 0 < tapeLaw d {w | centers (Voronoi.ball d r) w 0} ∧
      (∀ᵐ w ∂tapeLaw d, ∀ x : Grid d,
        (boundarySize (axis d 0) (axis d 1) (whole r w x):ℝ) ≤ min φ (1-φ)*(whole r w x).card) ∧
      ∀ᵐ w ∂tapeLaw d,
        (∀ x, (∑' y, wholeRow φ r w x y) = 0 ∧ (∑' y, |wholeRow φ r w x y|) = 2*(φ*(1-φ)) ∧
          (∀ y, y-x ∉ box d (4*r+1) → wholeRow φ r w x y = 0) ∧
          (∀ y, y ≠ x → wholeRow φ r w x y ≤ 0)) ∧
        (centers (Voronoi.ball d r) w 0 → ∀ i : Fin d, wholeRow φ r w 0 (axis d i.val) < 0) := by
  obtain ⟨a,r,_,ha,hs,hb⟩ := scale_growth hd (show (0:ℝ) ≤ 4 by norm_num)
    (lt_min hp (sub_pos.mpr hq)) 1
  refine ⟨r,center_positive d r,?_,whole_conditional hd hp hq ha hs hb⟩
  filter_upwards [cell_local d r] with w hw
  intro x
  exact cell_capacity hd (fun q => (hw q).1) (cell_member (hw x).1).1 hs
    (le_min hp.le (sub_nonneg.mpr hq.le)) hb

#print axioms wholeRow
#print axioms whole_conditional
#print axioms whole_parameters
end Paper1.Closure.Tiling
end
