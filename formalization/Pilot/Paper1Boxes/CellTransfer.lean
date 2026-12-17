import Pilot.Paper1Boxes.ShellGroups

/-! Transfer distinct sites in a cell to the prescribed neighbors. All inputs
are finite tables expressed in coordinates relative to the source center. -/
open Finset Paper1Full.Resampling
open scoped Classical
noncomputable section
namespace Paper1.Boxes.Transfer
set_option maxHeartbeats 1200000
variable {X : Type} {q : ℕ} {N C : Finset X}

def Assigned (N C : Finset X) (m : X → ℕ) (P : X → Finset X) : Prop :=
  (∀ x ∈ N, P x ⊆ C ∧ (P x).card = m x) ∧
  ∀ x ∈ N, ∀ y ∈ N, x ≠ y → Disjoint (P x) (P y)

theorem allocate {m : X → ℕ} (h : ∑ x ∈ N, m x ≤ C.card) : ∃ P, Assigned N C m P := by
  induction N using Finset.induction_on generalizing C with
  | empty => exact ⟨fun _ => ∅,by simp [Assigned]⟩
  | @insert x N hx ih =>
    rw [sum_insert hx] at h
    obtain ⟨B,hb,hc⟩ := Finset.exists_subset_card_eq (show m x ≤ C.card by omega)
    have ht : ∑ y ∈ N, m y ≤ (C \ B).card := by rw [card_sdiff hb,hc]; omega
    obtain ⟨P,hp,hd⟩ := ih ht
    refine ⟨fun y => if y=x then B else P y,?_,?_⟩
    · intro y hy
      dsimp only
      by_cases he : y = x
      · subst y
        simpa using And.intro hb hc
      · rw [if_neg he]
        have hy' := (mem_insert.mp hy).resolve_left he
        exact ⟨Subset.trans (hp y hy').1 sdiff_subset,(hp y hy').2⟩
    · intro y hy z hz hyz
      dsimp only
      by_cases he : y = x
      · subst y
        have hne := Ne.symm hyz
        rw [if_pos rfl,if_neg hne]
        apply disjoint_left.mpr
        intro t ht ht'
        exact (mem_sdiff.mp ((hp z ((mem_insert.mp hz).resolve_left hne)).1 ht')).2 ht
      · rw [if_neg he]
        have hy' := (mem_insert.mp hy).resolve_left he
        by_cases hf : z = x
        · subst z
          rw [if_pos rfl]
          exact disjoint_left.mpr fun t ht ht' => (mem_sdiff.mp ((hp y hy').1 ht)).2 ht'
        · rw [if_neg hf]
          exact hd y hy' z ((mem_insert.mp hz).resolve_left hf) hyz

def table (N C : Finset X) (m : X → ℕ) : X → Finset X :=
  if h : ∑ x ∈ N, m x ≤ C.card then (allocate h).choose else fun _ => ∅

theorem table_spec {m : X → ℕ} (h1 : N.card ≤ 15) (h2 : 16*q ≤ C.card)
    (h3 : ∀ y ∈ N, m y < q) : Assigned N C m (table N C m) := by
  have h : ∑ x ∈ N, m x ≤ C.card := by
    apply le_trans (sum_le_sum (s:=N) (g:=fun _ => q) (fun x hx => (h3 x hx).le))
    rw [sum_const,smul_eq_mul]
    exact (Nat.mul_le_mul_right q (show N.card ≤ 16 by omega)).trans h2
  rw [table,dif_pos h]
  exact (allocate h).choose_spec

theorem table_congr {m m' : X → ℕ} (he : ∀ y ∈ N, m y = m' y) :
    table N C (fun y => if y ∈ N then m y else 0) = table N C (fun y => if y ∈ N then m' y else 0) := by
  apply congrArg (table N C)
  funext y
  split_ifs with hy
  · exact he y hy
  · rfl

theorem assigned_card [DecidableEq X] {m : X → ℕ} {P : X → Finset X} (hp : Assigned N C m P) :
    N.biUnion P ⊆ C ∧ (N.biUnion P).card = ∑ x ∈ N, m x := by
  constructor
  · intro x hx
    obtain ⟨y,hy,ht⟩ := mem_biUnion.mp hx
    exact (hp.1 y hy).1 ht
  · rw [card_biUnion]
    · exact sum_congr rfl (fun y hy => (hp.1 y hy).2)
    · exact fun x hx y hy hxy => hp.2 x hx y hy hxy

/-- Once a finite number of cells exchange the indicated residues, the new
cell is divisible by q. Only the outgoing transfers use the cell's own sites. -/
theorem reassigned_dvd [DecidableEq X] {m u : X → ℕ} {P J : X → Finset X}
    (hp : Assigned N C m P)
    (hj : ∀ x ∈ N, (J x).card = u x ∧ Disjoint C (J x))
    (hd : ∀ x ∈ N, ∀ y ∈ N, x ≠ y → Disjoint (J x) (J y))
    (hr : (C.card : ZMod q) = ∑ x ∈ N, ((m x : ZMod q) - (u x : ZMod q))) :
    q ∣ ((C \ N.biUnion P) ∪ N.biUnion J).card := by
  obtain ⟨hs,he⟩ := assigned_card hp
  have hji : Disjoint (C \ N.biUnion P) (N.biUnion J) := by
    apply disjoint_left.mpr
    intro t ht ht'
    obtain ⟨x,hx,hxt⟩ := mem_biUnion.mp ht'
    exact disjoint_left.mp (hj x hx).2 (mem_sdiff.mp ht).1 hxt
  have hcard : (N.biUnion J).card = ∑ x ∈ N, u x := by
    rw [card_biUnion]
    · exact sum_congr rfl fun x hx => (hj x hx).1
    · exact fun x hx y hy hxy => hd x hx y hy hxy
  rw [card_union_of_disjoint hji,card_sdiff hs,hcard]
  rw [← CharP.cast_eq_zero_iff (ZMod q) q]
  rw [Nat.cast_add,Nat.cast_sub (card_le_card hs),he,Nat.cast_sum,Nat.cast_sum,hr,sum_sub_distrib]
  abel

#print axioms Assigned
#print axioms allocate
#print axioms table
#print axioms table_spec
#print axioms table_congr
#print axioms assigned_card
#print axioms reassigned_dvd
end Paper1.Boxes.Transfer
end
