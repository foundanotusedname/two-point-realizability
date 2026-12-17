import Pilot.Paper1Tail.QuartetSwitchGeometry
import Pilot.Paper1Tail.QuartetReserve

/-! Positions of the two old and two new edges. A start at a strict local
minimum cannot overlap any other triggered four-vertex set. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1Full.AnchorDensity
open Paper1Tail.Reserve
noncomputable section
namespace Paper1Tail.QuartetSwitch
variable {d : ℕ} {H : Type} {i : Fin d} {h : H → Grid d}
set_option maxHeartbeats 1800000

abbrev Corner := Bool × Bool

def vertex (i : Fin d) (z : Grid d) (b : Corner) : Grid d :=
  (if b.1 then z else 0) + (if b.2 then unitVec i else 0)

def across (b : Corner) : Corner := (!b.1,b.2)
def along (b : Corner) : Corner := (b.1,!b.2)

theorem vertex_injective {z : Grid d} (hz : z ≠ 0) (he : z ≠ unitVec i) (hn : z ≠ -unitVec i) :
    Function.Injective (vertex i z) := by
  have h₁ : z+unitVec i ≠ 0 := fun h => hn (eq_neg_of_add_eq_zero_left h)
  have h₂ : unitVec i ≠ z+unitVec i := fun h => hz (add_right_cancel (h.symm.trans (zero_add _).symm))
  have h₃ : z ≠ z+unitVec i := fun h => unit_ne i (add_left_cancel (h.symm.trans (add_zero _).symm))
  rintro ⟨a,b⟩ ⟨c,f⟩
  cases a <;> cases b <;> cases c <;> cases f <;>
    simp [vertex,unit_ne i,(unit_ne i).symm,hz,hz.symm,he,he.symm,h₁,h₁.symm,h₂,h₂.symm,h₃,h₃.symm]

theorem vertex_bound {m : ℕ} {z : Grid d} (hz : z ∈ box d m) (i : Fin d) (b : Corner) :
    vertex i z b ∈ box d (m+1) := by
  rw [box_mem] at hz ⊢
  intro k
  have hk := hz k
  rcases b with ⟨a,c⟩
  cases a <;> cases c <;>
    simp only [vertex,Bool.false_eq_true,if_false,if_true,Pi.add_apply,Pi.zero_apply,unitVec]
    <;> (try split_ifs) <;> omega

theorem vertex_disjoint {m : ℕ} {z z' x y : Grid d} {u : Grid d → ℝ} {b b' : Corner}
    (hz : z ∈ box d m) (hz' : z' ∈ box d m)
    (hx : u ∈ start x (4*(m+1))) (hy : u ∈ start y (4*(m+1)))
    (he : x + vertex i z b = y + vertex i z' b') : y = x := by
  apply start_excludes hx hy
  rw [window_mem,box_mem]
  intro k
  have h₁ := (box_mem _).mp (vertex_bound hz i b) k
  have h₂ := (box_mem _).mp (vertex_bound hz' i b') k
  have hk := congrFun he k
  simp only [Pi.sub_apply,Pi.add_apply] at hk ⊢
  omega

theorem exists_scale [Fintype H] (h : H → Grid d) : ∃ m : ℕ, ∀ j, h j ∈ box d m := by
  let s := Finset.univ (α:=H × Fin d)
  let f := fun j : H × Fin d => (h j.1 j.2).natAbs
  refine ⟨s.sup f,fun j => (box_mem _).mpr fun k => ?_⟩
  have hb : (h j k).natAbs ≤ s.sup f := Finset.le_sup (f:=f) (show (j,k) ∈ s from mem_univ _)
  omega

#print axioms Corner
#print axioms vertex
#print axioms across
#print axioms along
#print axioms vertex_injective
#print axioms vertex_bound
#print axioms vertex_disjoint
#print axioms exists_scale
end Paper1Tail.QuartetSwitch
end
