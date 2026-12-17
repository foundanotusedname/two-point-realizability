import Pilot.Paper1Closure.TileMass
import Pilot.Paper1Closure.CenterMass
import Pilot.Paper1Closure.Range
import Pilot.Paper1Closure.CellScale
import Pilot.Paper1Closure.CapacitySize

/-! Simultaneous parameters for the actual refined partition.  One radius
works for every site and for all required constraints on the same event. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1.Boxes Paper1.Boxes.Greedy
open Paper1.Boxes.OldGroups Paper1.Closure.Voronoi Paper1.Closure.Flow
noncomputable section
namespace Paper1.Closure.Tiling
variable {d n r : ℕ} {α η : ℝ} {w : Tape d}

theorem piece_radius (hw : ∀ q, (available r w q).Nonempty) (α : ℝ) (n : ℕ)
    (x y : Grid d) (hy : y ∈ piece α n r w x) : y-x ∈ box d (2*r) :=
  whole_radius hw x y (patch_sub α n (cellOwner r w x) (whole r w x) x hy)

theorem refined_parameters (hd : 2 ≤ d) {φ : ℝ} (hp : 0 < φ) (hq : φ < 1)
    (hη : 0 < η) (hn : 8/min φ (1-φ) ≤ (n:ℝ)) :
    let a := min φ (1-φ)
    ∃ r : ℕ, (tapeLaw d).real {w | inSpill a n r w} ≤ η ∧
      ∀ᵐ w ∂tapeLaw d,
        let P := piece a n r w
        (∀ x, x ∈ P x) ∧ (∀ x y, y ∈ P x → P y = P x) ∧
        (∀ x y, y ∈ P x → y-x ∈ box d (2*r)) ∧
        (∀ x, 2 ≤ (P x).card ∧ (boundarySize (axis d 0) (axis d 1) (P x):ℝ) ≤ a*(P x).card) ∧
        (∀ x y, y-x ∉ box d (4*r+1) → outside (axis d 0) (axis d 1) P x y = 0) := by
  intro a
  have ha : 0 < a := lt_min hp (sub_pos.mpr hq)
  have hn' : 0 < n := by
    have h : 0 < (n:ℝ) := lt_of_lt_of_le (by change 0 < 8/a; positivity) hn
    exact_mod_cast h
  obtain ⟨s,r,_,_,hs,_,hb⟩ := simultaneous_scale hd ha hη 1 (n^d)
  refine ⟨r,spill_probability hd ha hη hn hs hb,?_⟩
  filter_upwards [cell_local d r] with w hw
  intro P
  have he := fun q => (hw q).1
  have hm (x : Grid d) : x ∈ P x := piece_member hn' he a x
  have hc (x y : Grid d) (h : y ∈ P x) : P y = P x := piece_const hn' he h
  have hr (x y : Grid d) (h : y ∈ P x) := piece_radius he a n x y h
  refine ⟨hm,hc,hr,?_,fun _ _ h => outside_range hm hc hr h⟩
  intro x
  have h := piece_capacity hd ha hη hn he hs hb x
  exact ⟨feasible_card (φ:=φ) hd ⟨x,hm x⟩ h,h⟩

#print axioms piece_radius
#print axioms refined_parameters
end Paper1.Closure.Tiling
end
