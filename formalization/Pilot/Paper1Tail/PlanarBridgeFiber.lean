import Pilot.Paper1Tail.PlanarBridgePack

/-! Four differently colored nodes over one bottom center. -/
open Finset
noncomputable section
namespace Paper1Tail.Planar.Bridge
variable {Q X : Type}

def fiber (q : Q) : Finset (Node Q) :=
  univ.map ⟨fun c => (c,q),fun _ _ h => congrArg Prod.fst h⟩

def embedNode (g : Q ↪ X) : Node Q ↪ Node X :=
  ⟨fun n => (n.1,g n.2),fun _ _ h => Prod.ext (congrArg (fun z : Node X => z.1) h)
    (g.injective (congrArg (fun z : Node X => z.2) h))⟩

theorem fiber_card (q : Q) : (fiber q).card = 4 := by
  rw [fiber,card_map,card_univ,Fintype.card_fin]

theorem fiber_mem {n : Node Q} {q : Q} : n ∈ fiber q ↔ n.2 = q := by
  rw [fiber,mem_map]
  exact ⟨by rintro ⟨c,_,h⟩; exact (congrArg Prod.snd h).symm,
    fun h => ⟨n.1,mem_univ _,Prod.ext rfl h.symm⟩⟩

theorem fiber_map (g : Q ↪ X) (q : Q) : (fiber q).map (embedNode g) = fiber (g q) := by
  rw [fiber,Finset.map_map]
  rfl

theorem fiber_sum (q : Q) {b : Node Q → ℝ} {x : ℝ} (hb : ∀ c, b (c,q) = x/4) :
    ∑ n ∈ fiber q, b n = x := by
  rw [fiber,Finset.sum_map]
  change (∑ c : Fin 4, b (c,q)) = x
  simp only [hb,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num
  ring

#print axioms fiber
#print axioms embedNode
#print axioms fiber_card
#print axioms fiber_mem
#print axioms fiber_map
#print axioms fiber_sum
end Paper1Tail.Planar.Bridge
end
