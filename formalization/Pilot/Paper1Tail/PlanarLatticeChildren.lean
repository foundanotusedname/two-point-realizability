import Pilot.Paper1Tail.PlanarLatticeSites

/-! Each discrete parent is exactly the disjoint union of its nonempty
children. Index the children by offsets to keep the voting rule covariant. -/
open MeasureTheory Paper1Full.Resampling Paper1Tail.Kernel Finset
open scoped Real Classical
noncomputable section
namespace Paper1Tail.Planar.Lattice
set_option maxHeartbeats 1900000
variable (B : ℝ) (r : Priorities)

def branch (j : ℕ) (c x : Site) := ancestor B r (j+1) x - c

def children (j : ℕ) (c : Site) :=
  (sites B r (j+1) c).image (branch B r j c)

def mass (j : ℕ) (c : Site) : ℝ := (sites B r j c).card

theorem children_event (j : ℕ) (c v : Site) : MeasurableSet {w | v ∈ children B w j c} := by
  have he : {w | v ∈ children B w j c} = ⋃ x, {w | x ∈ sites B w (j+1) c} ∩
      {w | ancestor B w (j+1) x = v+c} := by
    ext w
    simp only [children,branch,Set.mem_setOf_eq,mem_image,Set.mem_iUnion,Set.mem_inter_iff,sub_eq_iff_eq_add]
  rw [he]
  exact MeasurableSet.iUnion fun x => (sites_event B _ _ x).inter
    ((ancestor_meas B _ x) (measurableSet_singleton _))

theorem mass_meas (j : ℕ) (c : Site) : Measurable fun w => mass B w j c :=
  apply_finite (sites_event B j c) (fun s => (s.card:ℝ))

variable {B} (hB : 100 ≤ B)
include hB

theorem children_shift (b : Site) (j : ℕ) (c : Site) :
    children B r j (b+c) = children B (translated b r) j c := by
  rw [children,sites_shift r hB,image_image,children]
  apply image_congr
  intro x _
  simp only [Function.comp_apply,branch,ancestor_shift,add_sub_add_left_eq_sub]

theorem mass_shift (b : Site) (j : ℕ) (c : Site) :
    mass B r j (b+c) = mass B (translated b r) j c := by
  rw [mass,sites_shift r hB,card_image_of_injective _ (add_right_injective b),mass]

theorem child_parent {j : ℕ} {c v : Site} (hv : v ∈ children B r j c) :
    up B r (j+1) (c+v) = c := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
  rw [branch,add_sub_cancel]
  exact (sites_mem r hB).mp hx

theorem child_fiber {j : ℕ} {c v : Site} (hv : v ∈ children B r j c) :
    (sites B r (j+1) c).filter (fun x => branch B r j c x = v) = sites B r j (c+v) := by
  ext x
  rw [mem_filter,sites_mem r hB,sites_mem r hB,branch,sub_eq_iff_eq_add,add_comm v c]
  refine and_iff_right_of_imp fun hx => ?_
  rw [ancestor,hx]
  exact child_parent r hB hv

theorem children_total (j : ℕ) (c : Site) :
    ∑ v ∈ children B r j c, mass B r j (c+v) = mass B r (j+1) c := by
  have hm : (sites B r (j+1) c).toSet.MapsTo (branch B r j c) (children B r j c) :=
    fun _ hx => mem_image_of_mem _ hx
  unfold mass
  rw [card_eq_sum_card_fiberwise hm,Nat.cast_sum]
  apply sum_congr rfl
  intro v hv
  rw [child_fiber r hB hv]

#print axioms children_event
#print axioms mass_meas
#print axioms children_shift
#print axioms mass_shift
#print axioms child_parent
#print axioms child_fiber
#print axioms children_total
end Paper1Tail.Planar.Lattice
end
