import Pilot.Paper1Tail.PlanarBallot
import Pilot.Paper1Tail.PlanarRandomTable

/-! Voting in the random hierarchy is measurable and commutes with lattice
translations. Sites in one bottom cell read exactly the same four lines. -/
open MeasureTheory Set Paper1Phase.FluxReal Paper1Full.Resampling
noncomputable section
namespace Paper1Tail.Planar.Lattice
set_option maxHeartbeats 1600000
variable (B : ℝ) (x : Site)

theorem voter_meas (j : ℕ) : Measurable (fun r => voter B r x j) := ancestor_meas B (j+2) x

theorem offset_meas (j : ℕ) : Measurable (fun r => offset B r x j) :=
  (ancestor_meas B (j+1) x).sub (voter_meas B x j)

theorem options_event (j : ℕ) (i : Site) : MeasurableSet {r | i ∈ options B r x j} := by
  have he : {r | i ∈ options B r x j} = ⋃ y : Site, {r | voter B r x j = y} ∩
      {r | i ∈ children B r j y} := by
    ext r
    simp only [options,mem_iUnion,mem_inter_iff,mem_setOf_eq]
    exact ⟨fun h => ⟨_,rfl,h⟩,by rintro ⟨y,hy,h⟩; rwa [hy]⟩
  rw [he]
  exact MeasurableSet.iUnion fun y => ((voter_meas B x j) (measurableSet_singleton y)).inter
    (children_event B j y i)

theorem weight_meas (j : ℕ) (i : Site) : Measurable (fun r => weight B r x j i) :=
  read_site (voter_meas B x j) (f:=fun r y => mass B r j (y+i)) (fun y => mass_meas B j (y+i))

theorem level_meas (c : Fin 4) : Measurable (fun z : Priorities × Pool Site => level B z.1 z.2 c x) :=
  joint_slot_meas (p:=fun r => voter B r x) (a:=fun r => offset B r x)
    (S:=fun r => options B r x) (V:=fun r => weight B r x)
    (voter_meas B x) (offset_meas B x) (options_event B x) (weight_meas B x) c

def movePool (b : Site) (u : Pool Site) : Pool Site := fun k => u (k.1,k.2.1,b+k.2.2)

variable {B x} {r : Priorities} {u : Pool Site}

theorem level_shift (hB : 100 ≤ B) (b x : Site) (c : Fin 4) :
    level B r u c (b+x) = level B (translated b r) (movePool b u) c x := by
  have he : readLine (voter B r (b+x)) c u = readLine (voter B (translated b r) x) c (movePool b u) := by
    funext j
    rw [readLine,readLine,voter_shift]
    rfl
  rw [level,level,slot,slot,he,funext (offset_shift B r b x),funext (options_shift r hB b x),
    funext (fun j => funext (weight_shift r hB b x j))]

theorem common_path {y : Site} (h : ancestor B r 1 x = ancestor B r 1 y) (j : ℕ) :
    ancestor B r (j+1) x = ancestor B r (j+1) y := by
  induction j with
  | zero => exact h
  | succ j ih => exact congrArg (up B r (j+1)) ih

theorem common_level {y : Site} (h : ancestor B r 1 x = ancestor B r 1 y) (c : Fin 4) :
    level B r u c x = level B r u c y := by
  have hp : voter B r x = voter B r y := funext fun j => common_path h (j+1)
  have ha : offset B r x = offset B r y := by
    funext j
    rw [offset,offset,Lattice.branch,Lattice.branch,hp,common_path h j]
  have hs : options B r x = options B r y := by funext j; rw [options,options,hp]
  have hw : weight B r x = weight B r y := by funext j i; rw [weight,weight,hp]
  rw [level,level,hp,ha,hs,hw]

#print axioms voter_meas
#print axioms offset_meas
#print axioms options_event
#print axioms weight_meas
#print axioms level_meas
#print axioms level_shift
#print axioms common_path
#print axioms common_level
end Paper1Tail.Planar.Lattice
end
