import Pilot.Paper1Tail.PlanarLatticeGraph
import Pilot.Paper1Tail.PlanarBridgeArrows
import Pilot.Paper1Tail.PlanarBridgeFiber

/-! Compare the actual levels, incoming lists, triple weights and charged
arrows with their restrictions to bottom centers. Unused offsets need
not name valid bottom centers. -/
open MeasureTheory Finset Paper1Tail.Kernel Paper1Tail.Planar.Lattice
noncomputable section
namespace Paper1Tail.Planar.Bridge
set_option maxHeartbeats 2300000
variable (B J ε : ℝ) (r : Priorities) (u : Pool Site)

def centerMap : Bottom B r ↪ Site := ⟨Subtype.val,Subtype.val_injective⟩

def siteLevel (n : Post) := level B r u n.1 n.2

def siteParents (n : Post) := incoming B J r u n (siteLevel B r u n)

def siteTable (n : Post) := triples B J r u n (siteLevel B r u n)

def siteValue (Y : Post → Plane) (n : Post) := chargeWeight B J ε r Y n (siteLevel B r u n)

def siteArrow (Y : Post → Plane) := arrows recipient (fun t v => bary (displacement Y recipient t v))

variable {B J r} {z : Scene B r} (hc : completed B r z.1)
include hc

theorem siteParents_map (J : ℝ) (n : Lattice.Node B r) :
    siteParents B J r z.1 (Lattice.raw B r n) =
      (parents B J r z n).map (embedNode (centerMap B r)) := by
  let N := incoming B J r z.1 (Lattice.raw B r n) (grade B r z n)
  have ht (p : Post) (hp : p ∈ N) : mesh point B r 1 p.2 := by
    unfold N at hp
    cases h : grade B r z n with
    | zero => simp [h,incoming] at hp
    | succ j => rw [h] at hp; exact ((incoming_iff hc _ _).mp hp).2.1
  change N = (N.image (asNode B r n.2)).map (embedNode (centerMap B r))
  ext p
  rw [Finset.mem_map]
  constructor
  · intro hp
    exact ⟨_,mem_image_of_mem _ hp,raw_as B r n.2 (ht p hp)⟩
  · rintro ⟨q,hq,rfl⟩
    obtain ⟨t,ht',rfl⟩ := mem_image.mp hq
    change Lattice.raw B r (asNode B r n.2 t) ∈ N
    rwa [raw_as B r n.2 (ht t ht')]

variable {Y : Post → Plane} (hY : ∀ n, Y (Lattice.raw B r n) = z.2 n)
include hY

theorem siteValue_eq {n : Lattice.Node B r} {p : Triple} (hp : p ∈ choices B J r z n) :
    siteValue B J ε r z.1 Y (Lattice.raw B r n) p = values B J r z ε n p := by
  have hx : Y (Lattice.raw B r n) = z.2 (asNode B r n.2 (Lattice.raw B r n)) := by
    rw [as_raw,hY]
  have hy : (fun t => Y (recipient (Lattice.raw B r n) p t)) =
      (fun t => z.2 (asNode B r n.2 (recipient (Lattice.raw B r n) p t))) := by
    funext t
    exact (congrArg Y (target_spec hc hp t).1.symm).trans (hY _)
  unfold siteValue values chargeWeight Paper1Tail.Planar.entry
  refine congrArg₂ (· * ·) rfl ?_
  exact congrArg₂ (candidate ε (J * (B * 100 ^ grade B r z n))) hx hy

theorem siteArrow_eq {n : Lattice.Node B r} {p : Triple} (hp : p ∈ choices B J r z n)
    (m : Lattice.Node B r) : siteArrow Y (Lattice.raw B r n) p (Lattice.raw B r m) =
      arrows (target B r) (fun t v => bary (displacement z.2 (target B r) t v)) n p m := by
  exact arrows_embed (embedNode (centerMap B r)) z.2 Y (target B r) recipient (hY n)
    (fun t => (target_spec hc hp t).1.symm) (fun _ => hY _) m

#print axioms centerMap
#print axioms siteLevel
#print axioms siteParents
#print axioms siteTable
#print axioms siteValue
#print axioms siteArrow
#print axioms siteParents_map
#print axioms siteValue_eq
#print axioms siteArrow_eq
end Paper1Tail.Planar.Bridge
end
