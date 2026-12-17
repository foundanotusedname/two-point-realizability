import Pilot.Paper1Closure.LineConvex
import Pilot.Paper1Boxes.PlanePartition

/-! Each coordinate line has at most one outgoing positive edge in a cell. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1.Boxes.Greedy Paper1.Boxes.OldGroups
open scoped Classical
noncomputable section
namespace Paper1.Closure.Voronoi
variable {d r : ℕ} {w : Tape d} {x y c : Grid d}

def region (r : ℕ) (w : Tape d) (c : Grid d) : Finset (Grid d) :=
  ((box d r).image (fun z => c + z)).filter fun x => cellOwner r w x = c

theorem in_region (hw : ∀ q, (available r w q).Nonempty) :
    x ∈ region r w c ↔ cellOwner r w x = c := by
  rw [region,mem_filter]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  have h1 := (cell_member (hw x)).2
  rw [h] at h1
  exact mem_image.mpr ⟨x-c,inside_box (by simpa using ball_neg h1),by abel⟩

theorem region_lower {a : ℕ} (hw : ∀ q, (available r w q).Nonempty)
    (hc : centers (ball d r) w c) (ha : 4*(d:ℤ)*(a:ℤ)^2 ≤ (r:ℤ)^2) :
    (2*a+1)^d ≤ (region r w c).card := by
  have he : ((a:ℤ) + 1 + a).toNat = 2*a+1 := by omega
  have hsub : (box d a).image (fun z => c + z) ⊆ region r w c := by
    intro t ht
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
    rw [in_region hw]
    exact cell_inner hc (by rw [add_sub_cancel_left]; exact box_inside ha hz)
  have h := card_le_card hsub
  rw [card_image_of_injective _ (add_right_injective c)] at h
  simpa [box,Fintype.card_piFinset,Int.card_Icc,he] using h

def upperEnds (i : Fin d) (A : Finset (Grid d)) := A.filter fun t => t+axis d i.val ∉ A

def drop (i : Fin d) (c x : Grid d) : {j : Fin d // j ≠ i} → ℤ := fun j => x j.val - c j.val

theorem endpoint_maximal (hw : ∀ q, (available r w q).Nonempty) (i : Fin d)
    (hx : x ∈ upperEnds i (region r w c)) (hy : y ∈ region r w c)
    (he : ∀ j, j ≠ i → x j = y j) : y i ≤ x i := by
  obtain ⟨hx,hout⟩ := mem_filter.mp hx
  by_contra! hlt
  let z := x + axis d i.val
  have hzi : z i = x i + 1 := by simp [z,axis]
  have hz (j : Fin d) (hj : j ≠ i) : z j = x j := by
    have hne : j.val ≠ i.val := fun h => hj (Fin.ext h)
    simp [z,axis,hne]
  apply hout
  change z ∈ region r w c
  by_cases h : z i = y i
  · have eq : z = y := by
      funext j
      by_cases hj : j = i
      · subst j; exact h
      · exact (hz j hj).trans (he j hj)
    exact eq.symm ▸ hy
  · exact (in_region hw).mpr (cell_interval (x:=x) (y:=z) (z:=y) hw i (by omega) (by omega)
      (fun j hj => ⟨(hz j hj).symm, (he j hj).symm.trans (hz j hj).symm⟩)
      ((in_region hw).mp hx) ((in_region hw).mp hy))

theorem end_inj (hw : ∀ q, (available r w q).Nonempty) (i : Fin d) :
    Set.InjOn (drop i c) (upperEnds i (region r w c) : Set (Grid d)) := by
  intro a ha b hb hab
  have he (j : Fin d) (hj : j ≠ i) : a j = b j := by
    have hh := congrFun hab ⟨j,hj⟩
    change a j - c j = b j - c j at hh
    omega
  funext j
  by_cases hj : j = i
  · subst j
    exact le_antisymm (endpoint_maximal hw i hb (mem_filter.mp ha).1 (fun l hl => (he l hl).symm))
      (endpoint_maximal hw i ha (mem_filter.mp hb).1 he)
  · exact he j hj

theorem endpoint_bound (hw : ∀ q, (available r w q).Nonempty) (i : Fin d) (c : Grid d) :
    (upperEnds i (region r w c)).card ≤ (2*r+1)^(d-1) := by
  let W := Fintype.piFinset (fun _ : {j : Fin d // j ≠ i} => Icc (-(r:ℤ)) (r:ℤ))
  have hsub : (upperEnds i (region r w c)).image (drop i c) ⊆ W := by
    intro t ht
    obtain ⟨a,ha,rfl⟩ := mem_image.mp ht
    obtain ⟨z,hz,he⟩ := mem_image.mp (mem_filter.mp (mem_filter.mp ha).1).1
    rw [← he]
    apply Fintype.mem_piFinset.mpr
    intro j
    rw [mem_Icc]
    simpa only [drop,Pi.add_apply,add_sub_cancel_left] using (box_mem z).mp hz j.val
  have h := card_le_card hsub
  rw [card_image_of_injOn (end_inj hw i)] at h
  have he : ((r:ℤ) + 1 + r).toNat = 2*r+1 := by omega
  simpa [W,Fintype.card_piFinset,Int.card_Icc,he,Fintype.card_subtype_compl] using h

#print axioms region
#print axioms in_region
#print axioms region_lower
#print axioms upperEnds
#print axioms drop
#print axioms endpoint_maximal
#print axioms end_inj
#print axioms endpoint_bound
end Paper1.Closure.Voronoi
end
