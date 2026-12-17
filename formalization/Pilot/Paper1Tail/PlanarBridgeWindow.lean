import Pilot.Paper1Tail.PlanarCount

/-! The dependency set of a finite group of nodes. A layered graph
needs no more than the starting level many predecessor steps. -/
open Finset
noncomputable section
namespace Paper1Tail.Planar.Bridge
variable {I : Type} [DecidableEq I] (L : I → ℕ) (P : I → Finset I)
set_option maxHeartbeats 1200000

def past : ℕ → I → Finset I
  | 0, i => {i}
  | n+1, i => insert i ((P i).biUnion (past n))

def window (A : Finset I) := A.biUnion fun i => past P (L i) i

theorem self_past (n : ℕ) (i : I) : i ∈ past P n i := by
  cases n <;> simp [past]

theorem self_window (A : Finset I) : A ⊆ window L P A := fun i hi =>
  mem_biUnion.mpr ⟨i,hi,self_past P (L i) i⟩

theorem past_closed (h : Layered L P) {n : ℕ} {i : I} (hi : L i = n) :
    ∀ j ∈ past P n i, P j ⊆ past P n i := by
  induction n generalizing i with
  | zero =>
    intro j hj t ht
    have hji : j = i := by simpa only [past,mem_singleton] using hj
    subst j
    have := h i t ht
    omega
  | succ n ih =>
    intro j hj t ht
    rw [past] at hj ⊢
    refine mem_insert_of_mem (mem_biUnion.mpr ?_)
    rcases mem_insert.mp hj with rfl | hj
    · exact ⟨t,ht,self_past P n t⟩
    obtain ⟨v,hv,hh⟩ := mem_biUnion.mp hj
    exact ⟨v,hv,ih (Nat.succ.inj ((h i v hv).trans hi)) j hh ht⟩

theorem window_closed (h : Layered L P) (A : Finset I) : ∀ j ∈ window L P A, P j ⊆ window L P A := by
  intro j hj t ht
  obtain ⟨i,hi,hj'⟩ := mem_biUnion.mp hj
  exact mem_biUnion.mpr ⟨i,hi,past_closed L P h rfl j hj' ht⟩

#print axioms past
#print axioms window
#print axioms self_past
#print axioms self_window
#print axioms past_closed
#print axioms window_closed
end Paper1Tail.Planar.Bridge
end
