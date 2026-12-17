import Pilot.Paper1Closure.TileGeometry
import Pilot.Paper1Closure.Cancellation
import Pilot.Paper1Closure.Range

/-! A deterministic finite set containing every relevant displacement.
Only finite-dimensional measurability of random piece labels is needed. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1.Boxes Paper1.Boxes.Greedy
open Paper1.Boxes.OldGroups Paper1.Closure.Voronoi Paper1.Closure.Tiling Paper1.Closure.Flow
open scoped Classical
noncomputable section
namespace Paper1.Closure.Refined
variable {d n r : ℕ} {φ α : ℝ} {w : Tape d}

theorem piece_fiber (α : ℝ) (n r : ℕ) (x : Grid d) (A : Finset (Grid d)) :
    MeasurableSet {w : Tape d | piece α n r w x = A} := by
  have hr (c : Grid d) : MeasurableSet {w : Tape d | patch α n c (region r w c) x = A} := by
    have hf := region_meas r c (fun B => if patch α n c B x = A then (1:ℝ) else 0)
    simpa [Set.preimage] using hf (measurableSet_singleton (1:ℝ))
  have he : {w : Tape d | piece α n r w x = A} = ⋃ c : Grid d,
      {w : Tape d | cellOwner r w x = c} ∩ {w | patch α n c (region r w c) x = A} := by
    ext w
    simp [piece]
  rw [he]
  exact MeasurableSet.iUnion fun c => (measurableSet_eq_fun (cell_meas r x) measurable_const).inter (hr c)

theorem geometry_meas (α : ℝ) (n r : ℕ) (y : Grid d) (f : Finset (Grid d) → Finset (Grid d) → ℝ) :
    Measurable (fun w => f (piece α n r w 0) (piece α n r w y)) := by
  intro S _
  have he : (fun w => f (piece α n r w 0) (piece α n r w y)) ⁻¹' S =
      ⋃ A : Finset (Grid d), ⋃ B : Finset (Grid d), {w : Tape d | piece α n r w 0 = A} ∩
        {w | piece α n r w y = B} ∩ {w : Tape d | f A B ∈ S} := by
    ext w
    simp only [Set.mem_preimage,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_setOf_eq]
    constructor
    · exact fun h => ⟨_,_,⟨rfl,rfl⟩,h⟩
    · rintro ⟨A,B,⟨rfl,rfl⟩,h⟩
      exact h
  rw [he]
  refine MeasurableSet.iUnion fun A => MeasurableSet.iUnion fun B =>
    ((piece_fiber α n r 0 A).inter (piece_fiber α n r y B)).inter ?_
  by_cases h : f A B ∈ S <;> simp [h]

def windowSet (d n r : ℕ) := offsets d n ∪ box d (4*r+1)

theorem exterior_zero (hn : 0 < n) (hw : ∀ q, (available r w q).Nonempty)
    (α : ℝ) (y : Grid d) (hy : y ∉ windowSet d n r) :
    outside (axis d 0) (axis d 1) (piece α n r w) 0 y = 0 ∧
    uniformRow (axis d 0) (axis d 1) φ (piece α n r w) 0 y = 0 := by
  have hm := piece_member hn hw α
  have hs (x z : Grid d) (hz : z ∈ piece α n r w x) : piece α n r w z = piece α n r w x :=
    piece_const hn hw hz
  have hfar : y-0 ∉ box d (4*r+1) := by
    rw [sub_zero]
    exact fun h => hy (mem_union.mpr (Or.inr h))
  exact ⟨outside_range hm hs (piece_radius hw α n) hfar,uniform_range φ hm hs (piece_radius hw α n) hfar⟩

variable [NeZero n]

theorem row_support (μ : Measure (Field d)) (φ : ℝ) (hn : 0 < n) (r : ℕ) :
    ∀ᵐ w ∂tapeLaw d, ∀ y, y ∉ windowSet d n r → conditionalRow μ φ hn r w y = 0 := by
  filter_upwards [cell_local d r] with w hw
  intro y hy
  have h := exterior_zero (φ:=φ) hn (fun q => (hw q).1) (min φ (1-φ)) y hy
  have he : y ∉ offsets d n := fun he => hy (mem_union.mpr (Or.inl he))
  have hi : insideScore μ φ hn r w y = 0 := by
    unfold insideScore
    cases atSite (min φ (1-φ)) hn r 0 w with
    | none => rfl
    | some ij =>
      rcases ij with ⟨⟨⟩,i⟩
      exact position_support _ i y he
  simp only [conditionalRow,h.1,h.2,hi,add_zero,ite_self]

#print axioms piece_fiber
#print axioms geometry_meas
#print axioms windowSet
#print axioms exterior_zero
#print axioms row_support
end Paper1.Closure.Refined
end
