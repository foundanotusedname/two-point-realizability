import Pilot.Paper1Tail.PlanarKernelCharge

/-! Enumerate one source and its three differently colored recipients
by one base-cell label per color. -/
noncomputable section
namespace Paper1Tail.Planar.Bridge
variable {Q J : Type}

abbrev Node (Q : Type) := Fin 4 × Q

def pack (n : Node Q) (y : Fin 3 → Node Q) : Fin 4 → Q :=
  Fin.insertNth (α := fun _ => Q) n.1 n.2 (fun k => (y k).2)

@[simp] theorem pack_source (n : Node Q) (y : Fin 3 → Node Q) :
    pack n y n.1 = n.2 := Fin.insertNth_apply_same _ _ _

@[simp] theorem pack_target (n : Node Q) (y : Fin 3 → Node Q) (k : Fin 3) :
    pack n y (n.1.succAbove k) = (y k).2 := Fin.insertNth_apply_succAbove _ _ _ _

theorem pack_eq {c : Fin 4} {q : Fin 4 → Q} {y : Fin 3 → Node Q}
    (hy : ∀ k, y k = (c.succAbove k, q (c.succAbove k))) :
    pack (c,q c) y = q := by
  funext b
  induction b using c.succAboveCases with
  | x => exact pack_source (c,q c) y
  | p k => exact (pack_target (c,q c) y k).trans (congrArg Prod.snd (hy k))

theorem unpack_source {n m : Node Q} {y t : Fin 3 → Node Q}
    (hc : n.1 = m.1) (hq : pack n y = pack m t) : n = m := by
  refine Prod.ext hc ?_
  exact (pack_source n y).symm.trans ((congrArg₂ (fun f b => f b) hq hc).trans (pack_source m t))

theorem unpack_target {n : Node Q} {y t : Fin 3 → Node Q}
    (hy : ∀ k, (y k).1 = n.1.succAbove k) (ht : ∀ k, (t k).1 = n.1.succAbove k)
    (hq : pack n y = pack n t) : y = t := by
  funext k
  refine Prod.ext ((hy k).trans (ht k).symm) ?_
  exact (pack_target n y k).symm.trans ((congrFun hq _).trans (pack_target n t k))

#print axioms Node
#print axioms pack
#print axioms pack_source
#print axioms pack_target
#print axioms pack_eq
#print axioms unpack_source
#print axioms unpack_target
end Paper1Tail.Planar.Bridge
end
