import Pilot.Paper1Closure.TilePosition
import Pilot.Paper1Boxes.Averaging

/-! Uniform relative positions in retained boxes, with no division by a
conditioning probability.  The formula also covers zero total retained mass. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1.Boxes Paper1.Boxes.Greedy
open Paper1Full.Conservation (shift)
open Paper1.Closure.Voronoi
noncomputable section
namespace Paper1.Closure.Tiling
variable {d n : ℕ}

theorem atSite_meas (α : ℝ) (hn : 0 < n) (r : ℕ) (x : Grid d) (t : Option (Unit × Site d n)) :
    MeasurableSet {w : Tape d | atSite α hn r x w = t} := by
  let F (c : Grid d) (A : Finset (Grid d)) : Option (Unit × Site d n) :=
    if corner n c x ∈ kept α n c A then some ((),relative hn c x) else none
  have hF (c : Grid d) : MeasurableSet {w : Tape d | F c (region r w c) = t} := by
    have hm := region_meas r c (fun A => if F c A = t then (1:ℝ) else 0)
    simpa [Set.preimage] using hm (measurableSet_singleton (1:ℝ))
  have he : {w : Tape d | atSite α hn r x w = t} = ⋃ c : Grid d,
      {w : Tape d | cellOwner r w x = c} ∩ {w | F c (region r w c) = t} := by
    ext w
    simp [atSite,F]
  rw [he]
  exact MeasurableSet.iUnion fun c => (measurableSet_eq_fun (cell_meas r x) measurable_const).inter (hF c)

theorem retained_mass (α : ℝ) (hn : 0 < n) (r : ℕ) :
    shapeMass (tapeLaw d) (atSite α hn r 0) () = 1 - (tapeLaw d).real {w | inSpill α n r w} := by
  have h := part_total (μ:=tapeLaw d) (label:=atSite α hn r 0)
    (fun _ _ => atSite_meas α hn r 0 _)
  have he : {w : Tape d | atSite α hn r 0 w ≠ none} =ᵐ[tapeLaw d] {w | inSpill α n r w}ᶜ := by
    filter_upwards [cell_local d r] with w hw
    have hm : (0 : Grid d) ∈ region r w (cellOwner r w 0) := (in_region (fun q => (hw q).1)).mpr rfl
    apply propext
    change atSite α hn r 0 w ≠ none ↔ ¬ inSpill α n r w
    simp [atSite,inSpill,in_leftover hn hm]
  rw [measureReal_congr he,measureReal_compl (spill_meas α n r d),measureReal_univ_eq_one] at h
  simpa using h

theorem retained_location (α : ℝ) (hn : 0 < n) (r : ℕ) (i : Site d n) :
    partMass (tapeLaw d) (atSite α hn r 0) () i =
      (1 - (tapeLaw d).real {w | inSpill α n r w}) / (n:ℝ)^d := by
  have ht (u : Grid d) : MeasurePreserving (shift u) (tapeLaw d) (tapeLaw d) := priority_stationary u
  rw [position_formula ht (fun _ _ => atSite_meas α hn r 0 _) (retained_reroot α hn r),retained_mass]
  simp [Site,Fintype.card_fun]

#print axioms atSite_meas
#print axioms retained_mass
#print axioms retained_location
end Paper1.Closure.Tiling
end
