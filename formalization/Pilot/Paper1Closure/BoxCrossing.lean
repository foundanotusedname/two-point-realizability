import Pilot.Paper1Closure.BoxTiling
import Pilot.Paper1Closure.CellLines

/-! Every partial box sees an endpoint of a coordinate line in the cell.
Connectivity is proved by decreasing the sum of distances to the corner. -/
open Finset Paper1Full.Resampling Paper1.Boxes.OldGroups Paper1.Closure.Voronoi
noncomputable section
namespace Paper1.Closure.Tiling
variable {d n : ℕ} {x y b c : Grid d} {A : Finset (Grid d)}

def lowerEnds (i : Fin d) (A : Finset (Grid d)) := A.filter fun t => t-axis d i.val ∉ A

def allEnds (A : Finset (Grid d)) :=
  (univ : Finset (Fin d)).biUnion fun i => upperEnds i A ∪ lowerEnds i A

theorem lower_card (i : Fin d) (A : Finset (Grid d)) :
    (lowerEnds i A).card = (upperEnds i A).card := by
  let u := axis d i.val
  have he : (A.filter (fun x => x+u ∈ A)).card = (A.filter (fun x => x-u ∈ A)).card := by
    refine card_bij (fun x _ => x+u) ?_ ?_ ?_
    · intro x hx
      exact mem_filter.mpr ⟨(mem_filter.mp hx).2,by simpa using (mem_filter.mp hx).1⟩
    · intro x _ y _ h
      exact add_right_cancel h
    · intro y hy
      exact ⟨y-u,mem_filter.mpr ⟨(mem_filter.mp hy).2,by simpa using (mem_filter.mp hy).1⟩,
        sub_add_cancel y u⟩
  have hcount (f : Grid d → Prop) [DecidablePred f] :
      (A.filter fun x => ¬ f x).card + (A.filter f).card = A.card := by
    have hs : A.filter (fun x => ¬ f x) = A \ A.filter f := by
      ext x
      by_cases hx : x ∈ A <;> simp [hx]
    rw [hs,card_sdiff_add_card_eq_card (filter_subset _ _)]
  have h1 := hcount (fun x => x+u ∈ A)
  have h2 := hcount (fun x => x-u ∈ A)
  change (A.filter fun x => x-u ∉ A).card = (A.filter fun x => x+u ∉ A).card
  omega

theorem edge_const (h : Disjoint (tile n b) (allEnds A)) (i : Fin d)
    (hx : x ∈ tile n b) (hy : x+axis d i.val ∈ tile n b) :
    x ∈ A ↔ x+axis d i.val ∈ A := by
  constructor
  · intro ha
    by_contra hb
    exact disjoint_left.mp h hx (mem_biUnion.mpr ⟨i,mem_univ _,mem_union_left _
      (mem_filter.mpr ⟨ha,hb⟩)⟩)
  · intro ha
    by_contra hb
    exact disjoint_left.mp h hy (mem_biUnion.mpr ⟨i,mem_univ _,mem_union_right _
      (mem_filter.mpr ⟨ha,by simpa using hb⟩)⟩)

def height (b x : Grid d) := ∑ i, (x i-b i).toNat

theorem step_down (hx : x ∈ tile n b) (hne : x ≠ b) :
    ∃ i : Fin d, x-axis d i.val ∈ tile n b ∧ height b (x-axis d i.val) < height b x := by
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ b i := not_forall.mp fun h => hne (funext h)
  have hlt := in_tile.mp hx i
  refine ⟨i,in_tile.mpr ?_,?_⟩
  · intro j
    have hj := in_tile.mp hx j
    by_cases he : j = i
    · subst j
      simp only [Pi.sub_apply,axis,if_pos rfl]
      omega
    · have hv : j.val ≠ i.val := fun e => he (Fin.ext e)
      simpa [axis,hv] using hj
  · unfold height
    apply sum_lt_sum
    · intro j _
      simp only [Pi.sub_apply,axis]
      split <;> omega
    · refine ⟨i,mem_univ i,?_⟩
      simp only [Pi.sub_apply,axis,if_pos rfl]
      have hpos : b i < x i := lt_of_le_of_ne hlt.1 (Ne.symm hi)
      have h1 : 0 ≤ x i - 1 - b i := by omega
      have h2 : 0 ≤ x i - b i := by omega
      have he : ((x i - 1 - b i).toNat:ℤ) < ((x i - b i).toNat:ℤ) := by
        rw [Int.toNat_of_nonneg h1,Int.toNat_of_nonneg h2]
        omega
      exact_mod_cast he

theorem corner_membership (h : Disjoint (tile n b) (allEnds A)) (hx : x ∈ tile n b) :
    x ∈ A ↔ b ∈ A := by
  induction x using WellFounded.induction (measure (height b)).wf with
  | h x ih =>
    by_cases he : x = b
    · rw [he]
    obtain ⟨i,hi,hl⟩ := step_down hx he
    have hf := edge_const h i hi (by simpa using hx)
    rw [sub_add_cancel] at hf
    exact hf.symm.trans (ih _ hl hi)

theorem partial_crossing (hn : 0 < n) (hb : b ∈ hits n c A) (hbad : ¬tile n b ⊆ A) :
    b ∈ (allEnds A).image (corner n c) := by
  by_contra h
  have hd : Disjoint (tile n b) (allEnds A) := by
    apply disjoint_left.mpr
    intro x hx ha
    exact h (mem_image.mpr ⟨x,ha,corner_of_hit hb hx⟩)
  apply hbad
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
  intro y hy
  exact (corner_membership hd hy).mpr ((corner_membership hd (in_own hn c x)).mp hx)

#print axioms lowerEnds
#print axioms allEnds
#print axioms lower_card
#print axioms edge_const
#print axioms height
#print axioms step_down
#print axioms corner_membership
#print axioms partial_crossing
end Paper1.Closure.Tiling
end
