import Pilot.Paper1Closure.TileShift
import Pilot.Paper1Boxes.FiniteRead

/-! Reading complete Voronoi cells and their refined pieces from the
priority tape, including their values on exceptional inputs. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1.Boxes.Greedy Paper1.Boxes
open Paper1.Closure.Voronoi
noncomputable section
namespace Paper1.Closure.Tiling
variable {d : ℕ}

theorem region_local (r : ℕ) (c : Grid d) :
    ∀ᵐ w ∂tapeLaw d, ∃ s : Finset (Grid d), ∀ w' : Tape d, (∀ y ∈ s, w y = w' y) →
      region r w c = region r w' c := by
  filter_upwards [cell_local d r] with w hw
  choose s hs using fun x => (hw x).2
  let D := (box d r).image (fun z => c+z)
  refine ⟨D.biUnion s,fun w' h => ?_⟩
  apply filter_congr
  intro x hx
  rw [hs x w' (fun y hy => h y (mem_biUnion.mpr ⟨x,hx,hy⟩))]

theorem region_meas (r : ℕ) (c : Grid d) (F : Finset (Grid d) → ℝ) :
    Measurable (fun w : Tape d => F (region r w c)) := by
  let D := (box d r).image (fun z => c+z)
  let read (w : Tape d) (x : D) := cellOwner r w x.val
  have hm : Measurable read := measurable_pi_lambda _ fun x => cell_meas r x.val
  let proj (u : D → Grid d) := (D.attach.filter fun i => u i = c).image Subtype.val
  have he (w : Tape d) : region r w c = proj (read w) := by
    ext x
    simp [proj,read,D,region,and_comm]
  simp_rw [he]
  exact (measurable_of_countable (fun u => F (proj u))).comp hm

theorem piece_local (α : ℝ) (n r : ℕ) (x : Grid d) :
    ∀ᵐ w ∂tapeLaw d, ∃ s : Finset (Grid d), ∀ w' : Tape d, (∀ y ∈ s, w y = w' y) →
      piece α n r w x = piece α n r w' x := by
  filter_upwards [cell_local d r, ae_all_iff.mpr (region_local (d:=d) r)] with w hw hr
  obtain ⟨s,hs⟩ := (hw x).2
  obtain ⟨t,ht⟩ := hr (cellOwner r w x)
  refine ⟨s ∪ t,fun w' h => ?_⟩
  have h1 := hs w' (fun y hy => h y (mem_union_left _ hy))
  have h2 := ht w' (fun y hy => h y (mem_union_right _ hy))
  simp only [piece,← h1,h2]

theorem region_radius (r : ℕ) (w : Tape d) (c x : Grid d) (hx : x ∈ region r w c) :
    x-c ∈ box d r := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp (mem_filter.mp hx).1
  simpa using hz

theorem piece_radius_of_mem (α : ℝ) (n r : ℕ) (w : Tape d) (x y : Grid d) (hy : y ∈ piece α n r w x)
    (hw : ∀ q, (available r w q).Nonempty) : y-x ∈ box d (2*r) := by
  let c := cellOwner r w x
  have hx : x ∈ region r w c := (in_region hw).mpr rfl
  have hy' : y ∈ region r w c := patch_sub _ _ _ _ _ hy
  rw [box_mem]
  intro i
  have h1 := (box_mem _).mp (region_radius _ _ _ _ hx) i
  have h2 := (box_mem _).mp (region_radius _ _ _ _ hy') i
  simp only [Pi.sub_apply] at h1 h2 ⊢
  omega

#print axioms region_local
#print axioms region_meas
#print axioms piece_local
#print axioms region_radius
#print axioms piece_radius_of_mem
end Paper1.Closure.Tiling
end
