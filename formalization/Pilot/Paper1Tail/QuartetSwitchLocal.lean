import Pilot.Paper1Tail.QuartetSwitchMatching
import Pilot.Paper1Tail.QuartetLocal

/-! A translated switch uses the translated sample. The local decision
reads only the first round, plus a fixed neighborhood of the given site. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1Full.AnchorDensity
open Paper1Full.RiskSummability Paper1Full.Conservation Paper1Tail.Reserve Paper1Tail.Pairing
open Paper1Tail.Pivotal (scale)
noncomputable section
namespace Paper1Tail.QuartetSwitch
variable {d m : ℕ} {H : Type} {i : Fin d} {D : Finset (Grid d)} {h : H → Grid d} {t : H → ℝ}
  {x y : Grid d} {j : H} {b : Corner} {ω ω' : SwitchField d H}
set_option maxHeartbeats 1800000

def translate (a : Grid d) (ω : SwitchField d H) : SwitchField d H :=
  (shift a ω.1,shift a ω.2.1,shift a ω.2.2.1,shift a ω.2.2.2)

theorem touch_shift (a : Grid d) : ω ∈ touch D i m h t (a+x) j b ↔
    translate a ω ∈ touch D i m h t x j b := by
  simp only [touch,trigger,Set.mem_prod,Set.mem_setOf_eq,add_sub_assoc,first_shift D i _ _ a,
    Set.mem_preimage,start_shift _ a,translate]
  rfl

theorem involved_shift (a : Grid d) : ω ∈ involved D i m h t (a+x) ↔
    translate a ω ∈ involved D i m h t x := by
  simp only [involved,changed,Set.mem_iUnion,touch_shift a]

theorem rewired_shift (a : Grid d) : ω ∈ rewired D i m h t (a+x) (a+y) ↔
    translate a ω ∈ rewired D i m h t x y := by
  simp only [rewired,Set.mem_setOf_eq,involved_shift a,edge_shift D x y a,Set.mem_preimage,
    touch_shift a,partner,add_sub_assoc,add_assoc,add_right_inj]
  rfl

def agree (ω ω' : SwitchField d H) (x : Grid d) (r : ℕ) :=
  ∀ v, v - x ∈ box d r → ω.1 v = ω'.1 v ∧ ω.2.1 v = ω'.2.1 v ∧
    ω.2.2.1 v = ω'.2.2.1 v ∧ ω.2.2.2 v = ω'.2.2.2 v

theorem touch_local (hD : D ⊆ box d 1) (hm : ∀ j, h j ∈ box d m)
    (ha : agree ω ω' x (6*(m+1)+8)) : ω ∈ touch D i m h t x j b ↔ ω' ∈ touch D i m h t x j b := by
  let z := x - vertex i (h j) b
  have near (v : Grid d) (hv : v-z ∈ box d (4*(m+1)+8)) : v-x ∈ box d (6*(m+1)+8) := by
    apply (box_mem _).mpr
    intro k
    have h₁ := (box_mem _).mp (vertex_bound (hm j) i b) k
    have h₂ := (box_mem _).mp hv k
    simp only [z,Pi.sub_apply] at h₂ ⊢
    omega
  have hz := ha z (near z (window_mem.mp (window_center _ _)))
  have hs : ω.2.1 ∈ start z (4*(m+1)) ↔ ω'.2.1 ∈ start z (4*(m+1)) := by
    apply start_local
    intro v hv
    exact (ha v (near v (box_mono (by omega : 4*(m+1) ≤ 4*(m+1)+8) (window_mem.mp hv)))).2.1
  have h₁ : nextMate D ω.1 0 z = nextMate D ω'.1 0 z := by
    apply nextMate_local hD
    intro v hv
    apply (ha _ (near _ ?_)).1
    rw [add_sub_cancel_left]
    exact box_mono (by unfold scale; omega : 4*scale 0 ≤ 4*(m+1)+8) hv
  have h₂ : nextMate D ω.1 0 (z+h j) = nextMate D ω'.1 0 (z+h j) := by
    apply nextMate_local hD
    intro v hv
    apply (ha _ (near _ ?_)).1
    rw [add_assoc,add_sub_cancel_left]
    exact box_mono (by unfold scale; omega : m+4*scale 0 ≤ 4*(m+1)+8)
      (Paper1Full.TorusCoupling.box_add (hm j) hv)
  change ω ∈ trigger D i _ h z j (t j) ↔ ω' ∈ trigger D i _ h z j (t j)
  simp only [trigger,Set.mem_prod,Set.mem_setOf_eq,firstPair,hs,h₁,h₂,hz.2.2.1,hz.2.2.2]

theorem involved_local (hD : D ⊆ box d 1) (hm : ∀ j, h j ∈ box d m)
    (ha : agree ω ω' x (6*(m+1)+8)) : ω ∈ involved D i m h t x ↔ ω' ∈ involved D i m h t x := by
  simp only [involved,changed,Set.mem_iUnion,touch_local hD hm ha]

theorem rewired_local (hD : D ⊆ box d 1) (hm : ∀ j, h j ∈ box d m)
    (ha : agree ω ω' x (6*(m+1)+8)) (hedge : ∀ y, ω.1 ∈ edge D x y ↔ ω'.1 ∈ edge D x y) :
    ω ∈ rewired D i m h t x y ↔ ω' ∈ rewired D i m h t x y := by
  simp only [rewired,Set.mem_setOf_eq,involved_local hD hm ha,hedge,touch_local hD hm ha]

#print axioms translate
#print axioms touch_shift
#print axioms involved_shift
#print axioms rewired_shift
#print axioms agree
#print axioms touch_local
#print axioms involved_local
#print axioms rewired_local
end Paper1Tail.QuartetSwitch
end
