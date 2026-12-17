import Pilot.Paper1Tail.PlanarLatticeEncoding

/-! Identification of a nonzero discrete table entry with its four-color
mass, using the first actual exit of each of its four representatives. -/
open MeasureTheory Metric Paper1Full.Resampling Paper1Tail.Kernel Finset
open scoped Real Classical
noncomputable section
namespace Paper1Tail.Planar.Lattice
set_option maxHeartbeats 550000
variable (B : ℝ) (r : Priorities) (z : Scene B r)

def row (ε S : ℝ) (j : ℕ) (c : Fin 4) (q : Fin 4 → Bottom B r) :=
  Bridge.rowMass (fun y : Bottom B r => voter B r y.val) (fun y => offset B r y.val)
    (fun y => options B r y.val) (fun y => weight B r y.val) (fun y => area B r y.val)
    j c q z ε (S*100^j)

variable {B r z} {ε J : ℝ} (hr : regular B r) (hB : 100 ≤ B) (hc : completed B r z.1)

include hc in
theorem exit_at (q : Bottom B r) (c : Fin 4) (j : ℕ) :
    z.1 ∈ leaves (voter B r q.val) (offset B r q.val) (options B r q.val) (weight B r q.val) c j ↔
    grade B r z (c,q) = j := by
  rw [leaves_iff,and_iff_left (hc q.val c)]
  rfl

include hr hB hc in
theorem row_formula (ε S : ℝ) (j : ℕ) (c : Fin 4) (q : Fin 4 → Bottom B r)
    (hg : ∀ t, grade B r z (t,q t) = Bridge.levels j c t) :
    row B r z ε S j c q = mass4 (pay B r (q c).val j)
      (fun t => pay B r (q (c.succAbove t)).val (j+1)) *
      candidate ε (S*100^j) (z.2 (c,q c)) (fun t => z.2 (c.succAbove t,q (c.succAbove t))) := by
  exact Bridge.rowMass_eq (ε:=ε) (R:=S*100^j) (fun y : Bottom B r => voter B r y.val)
    (fun y => offset B r y.val) (fun y => options B r y.val) (fun y => weight B r y.val)
    (fun y => area B r y.val) j c q z (fun y => area_pos hB hr y.val)
    (fun y k => (area_ratio hB hr y.val k).2) (fun t => (exit_at hc (q t) t _).mpr (hg t))

include hc in
theorem pack_grade {n : Node B r} {b : Triple} (hb : b ∈ choices B J r z n) (c : Fin 4) :
    grade B r z (c,Bridge.pack n (target B r n b) c) = Bridge.levels (grade B r z n) n.1 c := by
  induction c using n.1.succAboveCases with
  | x => rw [Bridge.pack_source,Bridge.levels,if_pos rfl,Prod.mk.eta]
  | p t =>
    rw [Bridge.pack_target,Bridge.levels,if_neg (Fin.succAbove_ne _ _)]
    exact (target_spec hc hb t).2.1

include hr hB hc in
theorem mass_matching {n : Node B r} {b : Triple} (hb : b ∈ choices B J r z n) :
    values B J r z ε n b = row B r z ε (J*B) (grade B r z n) n.1 (Bridge.pack n (target B r n b)) := by
  refine (values_eq hc ε hb).trans (Eq.trans ?_ (row_formula hr hB hc ε (J*B) _ _ _ (pack_grade hc hb)).symm)
  simp only [Bridge.pack_source,Bridge.pack_target,mul_assoc J B,Prod.mk.eta]
  rfl

include hc in
theorem row_grades {j : ℕ} {c : Fin 4} {q : Fin 4 → Bottom B r}
    (hne : row B r z ε (J*B) j c q ≠ 0) : ∀ i, grade B r z (i,q i) = Bridge.levels j c i := by
  intro i
  by_contra hn
  apply hne
  unfold row
  apply Bridge.rowMass_zero
  intro hh
  exact hn ((exit_at hc _ _ _).mp (hh i))

#print axioms exit_at
#print axioms row_formula
#print axioms pack_grade
#print axioms mass_matching
#print axioms row_grades
end Paper1Tail.Planar.Lattice
end
