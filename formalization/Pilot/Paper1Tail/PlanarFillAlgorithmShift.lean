import Pilot.Paper1Tail.PlanarLatticeData
import Pilot.Paper1Tail.PlanarCountShift
import Pilot.Paper1Tail.PlanarReadEvent

/-! Equivariance on the whole input space, including histories in which
no exit is certified. The candidate tables use relative displacements. -/
open MeasureTheory Paper1Tail.Kernel Finset
open scoped Classical
noncomputable section
namespace Paper1Tail.Planar.Lattice.Algorithm
open Paper1Tail.Planar.Lattice.Field (move move_injective)
set_option maxHeartbeats 2900000
variable {B : ℝ} (J ε φ Λ : ℝ) (r : Priorities) (w : Marks) (v : Aux)

def moveMarks (d : Site) (w : Marks) : Marks := (movePool d w.1,moveCloud d w.2)
def moveAux (d : Site) (v : Aux) : Aux := (v.1 ∘ move d,v.2 ∘ move d)

theorem move_recipient (d : Site) (n : Post) (b : Triple) (t : Fin 3) :
    recipient (move d n) b t = move d (recipient n b t) := by simp [move,recipient,add_assoc]

theorem candidate_translate (R : ℝ) (h x : Plane) (y : Triangle) :
    candidate ε R (h+x) (fun t => h+y t) = candidate ε R x y := by
  have he (r : ℝ) : normalized (h+x) r (fun t => h+y t) = normalized x r y := by
    funext t
    simp only [normalized,add_sub_add_left_eq_sub]
  simp only [candidate,cost,he]

variable (hB : 100 ≤ B) (d : Site)
include hB

theorem ticket_shift (c : Fin 4) (x : Site) (j : ℕ) :
    ticket B r w.1 c (d+x) j ↔ ticket B (translated d r) (moveMarks d w).1 c x j := by
  rw [ticket,ticket,← certifiedExit_iff,← certifiedExit_iff,← mesh_shift,certifiedExit_shift hB]
  rfl

theorem L_shift (n : Post) : L B r w (move d n) = L B (translated d r) (moveMarks d w) n :=
  level_shift hB d n.2 n.1

theorem X_shift (n : Post) :
    X B r w (move d n) = point d + X B (translated d r) (moveMarks d w) n :=
  spot_shift r hB d w.2 n.1 n.2

theorem P_shift (n : Post) : P B J r w (move d n) =
    (P B J (translated d r) (moveMarks d w) n).image (move d) := by
  unfold P
  rw [L_shift r w hB d]
  cases L B (translated d r) (moveMarks d w) n with
  | zero => simp [incoming]
  | succ j =>
    ext m
    obtain ⟨k,rfl⟩ : ∃ k, move d k = m := ⟨(m.1,m.2-d),by simp [move]⟩
    simp only [mem_image,(move_injective d).eq_iff,exists_eq_right]
    simp only [incoming,mem_filter,mem_product,mem_univ,around_mem,move,translate_dist,
      ticket_shift r w hB d]

theorem T_shift (n : Post) : T B J r w (move d n) = T B J (translated d r) (moveMarks d w) n := by
  unfold T
  rw [L_shift r w hB d]
  ext b
  simp only [triples,Fintype.mem_piFinset,search,mem_filter,move,add_assoc,ticket_shift r w hB d]

theorem pay_shift (x : Site) (j : ℕ) : pay B r (d+x) j = pay B (translated d r) x j := by
  simp only [pay,area_shift r hB]

theorem W_shift (n : Post) (b : Triple) : W B J ε r w (move d n) b =
    W B J ε (translated d r) (moveMarks d w) n b := by
  simp only [W,L_shift r w hB d,chargeWeight,entry,move_recipient,X_shift r w hB d]
  rw [candidate_translate]
  simp only [move,pay_shift r hB d]

theorem rates_shift (n : Post) (b : Triple) (m : Post) :
    rates B r w (move d n) b (move d m) = rates B (translated d r) (moveMarks d w) n b m := by
  have he : displacement (X B r w) recipient (move d n) b =
      displacement (X B (translated d r) (moveMarks d w)) recipient n b := by
    funext t
    simp only [displacement,move_recipient,X_shift r w hB d,add_sub_add_left_eq_sub]
  simp only [rates,arrows,move_recipient,(move_injective d).eq_iff,he]

theorem beta_shift (n m : Post) : beta B J ε r w v.1 (move d n) (move d m) =
    beta B J ε (translated d r) (moveMarks d w) (moveAux d v).1 n m := by
  rw [beta,beta,rates_shift r w hB d,Planar.select,Planar.select,T_shift J r w hB d,
    funext (W_shift J ε r w hB d n)]
  rfl

theorem V_shift (n : Post) : V B J ε Λ r w (move d n) =
    V B J ε Λ (translated d r) (moveMarks d w) n := by
  simp only [V,variance,T_shift J r w hB d,W_shift J ε r w hB d]

theorem total_shift (k : ℕ) (a : Site) : total B J ε φ Λ r w k v (d+a) =
    total B J ε φ Λ (translated d r) (moveMarks d w) k (moveAux d v) a := by
  apply Field.count_shift k (L_shift r w hB d) (P_shift J r w hB d)
    (fun i j _ => beta_shift J ε r w v hB d j i) _ (V_shift J ε Λ r w hB d) (fun _ => rfl)
  intro i
  rw [baseLoad,baseLoad,move,mass_shift r hB]

#print axioms move_recipient
#print axioms candidate_translate
#print axioms ticket_shift
#print axioms L_shift
#print axioms X_shift
#print axioms P_shift
#print axioms T_shift
#print axioms pay_shift
#print axioms W_shift
#print axioms rates_shift
#print axioms beta_shift
#print axioms V_shift
#print axioms total_shift
end Paper1Tail.Planar.Lattice.Algorithm
end
