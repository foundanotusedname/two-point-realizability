import Pilot.Paper1Closure.SpillProbability
import Pilot.Paper1Closure.CapacitySize
import Pilot.Paper1Closure.CellCapacity

/-! A positive probability event of a center at zero, and its ownership
of every positive coordinate neighbor. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1.Boxes.Greedy Paper1.Boxes.OldGroups
open Paper1.Closure.Voronoi
noncomputable section
namespace Paper1.Closure.Tiling
variable {d r a : ℕ} {w : Tape d}

theorem center_positive (d r : ℕ) :
    0 < tapeLaw d {w | centers (Voronoi.ball d r) w 0} := by
  by_contra! hn
  have ha : ∀ᵐ w ∂tapeLaw d, ¬ centers (Voronoi.ball d r) w 0 := by
    rw [ae_iff]
    simpa only [not_not] using (nonpos_iff_eq_zero.mp hn)
  have hz : (fun w : Tape d => ((region r w 0).card:ℝ)) =ᵐ[tapeLaw d] (fun _ => (0:ℝ)) := by
    filter_upwards [cell_local d r,ha] with w hw h
    simp [region_vacant (fun q => (hw q).1) h]
  have h1 := expected_cell_size d r
  rw [integral_congr_ae hz] at h1
  simp at h1

def whole (r : ℕ) (w : Tape d) (x : Grid d) := region r w (cellOwner r w x)

theorem whole_part (hw : ∀ q, (available r w q).Nonempty) :
    (∀ x, x ∈ whole r w x) ∧ (∀ x y, y ∈ whole r w x → whole r w y = whole r w x) := by
  refine ⟨fun _ => (in_region hw).mpr rfl,fun x y h => ?_⟩
  have he : cellOwner r w y = cellOwner r w x := (in_region hw).mp h
  rw [whole,he,whole]

theorem whole_radius (hw : ∀ q, (available r w q).Nonempty) (x y : Grid d)
    (hy : y ∈ whole r w x) : y-x ∈ box d (2*r) := by
  let c := cellOwner r w x
  have hx : x ∈ region r w c := (in_region hw).mpr rfl
  rw [box_mem]
  intro i
  have h1 := (box_mem _).mp (region_radius r w c x hx) i
  have h2 := (box_mem _).mp (region_radius r w c y hy) i
  simp only [Pi.sub_apply] at h1 h2 ⊢
  omega

theorem owns_neighbor (hc : centers (Voronoi.ball d r) w 0)
    (hw : ∀ q, (available r w q).Nonempty) (ha : 0 < a)
    (hs : 4*(d:ℤ)*(a:ℤ)^2 ≤ (r:ℤ)^2) (i : Fin d) : axis d i.val ∈ whole r w 0 := by
  have hi : axis d i.val ∈ box d a := by
    rw [box_mem]
    intro j
    unfold axis
    split <;> omega
  have hz : cellOwner r w 0 = 0 := cell_inner hc (by simp [energy,sq_nonneg])
  rw [whole,hz,in_region hw]
  exact cell_inner hc (by rw [sub_zero];exact box_inside hs hi)

#print axioms center_positive
#print axioms whole
#print axioms whole_part
#print axioms whole_radius
#print axioms owns_neighbor
end Paper1.Closure.Tiling
end
