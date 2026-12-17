import Pilot.Paper1Tail.PlanarLatticeTable
import Pilot.Paper1Tail.PlanarBridgeDiscrete

/-! Fixed-geometry graph. Every raw predecessor has a unique lift to
an actual bottom cell. Unused offsets have a total default value. -/
open MeasureTheory Metric Paper1Full.Resampling Paper1Tail.Kernel Finset
open scoped Real Classical
noncomputable section
namespace Paper1Tail.Planar.Lattice
set_option maxHeartbeats 2200000
variable (B J : ℝ) (r : Priorities) (z : Scene B r)

def grade (n : Node B r) := level B r z.1 n.1 n.2.val

def asNode (q : Bottom B r) (n : Post) : Node B r :=
  (n.1,if h : mesh point B r 1 n.2 then ⟨n.2,h⟩ else q)

def target (n : Node B r) (b : Triple) (t : Fin 3) := asNode B r n.2 (recipient (raw B r n) b t)

def parents (n : Node B r) :=
  (incoming B J r z.1 (raw B r n) (grade B r z n)).image (asNode B r n.2)

def choices (n : Node B r) := triples B J r z.1 (raw B r n) (grade B r z n)

def values (ε : ℝ) (n : Node B r) (b : Triple) := chargeWeight B J ε r
  (fun m => z.2 (asNode B r n.2 m)) (raw B r n) (grade B r z n) b

theorem raw_as (q : Bottom B r) {p : Post} (h : mesh point B r 1 p.2) :
    raw B r (asNode B r q p) = p := by simp [raw,asNode,h]

theorem as_raw (q : Bottom B r) (n : Node B r) : asNode B r q (raw B r n) = n := by
  simp [asNode,raw,n.2.property]

theorem raw_inj : Function.Injective (raw B r) := by
  intro n m h
  have he := congrArg (asNode B r n.2) h
  simpa only [as_raw] using he

theorem target_color (n : Node B r) (b : Triple) (t : Fin 3) : (target B r n b t).1 = n.1.succAbove t := rfl

variable {B J r z} (hc : completed B r z.1)
include hc

theorem target_spec {n : Node B r} {b : Triple} (hb : b ∈ choices B J r z n) (t : Fin 3) :
    raw B r (target B r n b t) = recipient (raw B r n) b t ∧
    grade B r z (target B r n b t) = grade B r z n + 1 ∧
    dist (point (target B r n b t).2.val) (point n.2.val) ≤ span B J (grade B r z n) := by
  obtain ⟨hd,hm,hl⟩ := (triples_iff hc (raw B r n) b).mp hb t
  have he := raw_as B r n.2 hm
  refine ⟨he,?_,?_⟩
  · change level B r z.1 (raw B r (target B r n b t)).1 (raw B r (target B r n b t)).2 = _
    rw [target,he]
    exact hl
  · change dist (point (raw B r (target B r n b t)).2) _ ≤ _
    rw [target,he]
    exact hd

theorem parents_iff (n m : Node B r) : m ∈ parents B J r z n ↔
    grade B r z m + 1 = grade B r z n ∧
    dist (point m.2.val) (point n.2.val) ≤ span B J (grade B r z m) := by
  rw [parents,mem_image]
  cases he : grade B r z n with
  | zero => simp [incoming]
  | succ j =>
    constructor
    · rintro ⟨p,hp,rfl⟩
      obtain ⟨hd,hm,hl⟩ := (incoming_iff hc _ _).mp hp
      have hs : grade B r z (asNode B r n.2 p) = j := by
        change level B r z.1 (raw B r (asNode B r n.2 p)).1 (raw B r (asNode B r n.2 p)).2 = j
        rw [raw_as B r n.2 hm]
        exact hl
      rw [hs]
      exact ⟨rfl,by simpa [raw,asNode,hm] using hd⟩
    · rintro ⟨hl,hd⟩
      have h := Nat.succ.inj hl
      rw [h] at hd
      exact ⟨raw B r m,(incoming_iff hc _ _).mpr ⟨hd,m.2.property,h⟩,as_raw B r _ _⟩

theorem graph_layered (J : ℝ) : Layered (grade B r z) (parents B J r z) :=
  fun n m hm => ((parents_iff hc n m).mp hm).1

theorem target_parent {n : Node B r} {b : Triple} (hb : b ∈ choices B J r z n) (t : Fin 3) :
    n ∈ parents B J r z (target B r n b t) := by
  obtain ⟨_,hl,hd⟩ := target_spec hc hb t
  exact (parents_iff hc _ _).mpr ⟨hl.symm,by rw [dist_comm]; exact hd⟩

theorem target_injective {n : Node B r} {b d : Triple} (hb : b ∈ choices B J r z n)
    (hd : d ∈ choices B J r z n) (he : target B r n b = target B r n d) : b = d := by
  funext t
  have h := (target_spec hc hb t).1.symm.trans
    ((congrArg (raw B r) (congrFun he t)).trans (target_spec hc hd t).1)
  exact add_left_cancel (congrArg Prod.snd h)

#print axioms raw_as
#print axioms as_raw
#print axioms raw_inj
#print axioms target_color
#print axioms target_spec
#print axioms parents_iff
#print axioms graph_layered
#print axioms target_parent
#print axioms target_injective
end Paper1Tail.Planar.Lattice
end
