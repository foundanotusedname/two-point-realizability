import Pilot.Paper1Tail.PivotalRun
import Mathlib.GroupTheory.Perm.Basic

/-! A finite matching with at most one unmatched active vertex. An
ordered pair can be specified first. Every valid nomination is honored. -/
open Finset Function
noncomputable section
namespace Paper1Tail.Pairing
variable {I : Type} [DecidableEq I]

def covers (S : Finset I) (p : I → I) :=
  Involutive p ∧ (∀ i, i ∉ S → p i = i) ∧
    ∀ i ∈ S, ∀ j ∈ S, p i = i → p j = j → i = j

omit [DecidableEq I] in
theorem preserves {S : Finset I} {p : I → I} (hp : covers S p) {i : I} (hi : i ∈ S) :
    p i ∈ S := by
  by_contra h
  have he := (hp.1 i).symm.trans (hp.2.1 _ h)
  exact h (he ▸ hi)

theorem extend {S : Finset I} {i j : I} (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j)
    {p : I → I} (hp : covers ((S.erase i).erase j) p) :
    covers S (Equiv.swap i j ∘ p) ∧ (Equiv.swap i j ∘ p) i = j := by
  have h1 : p i = i := hp.2.1 _ (by simp)
  have h2 : p j = j := hp.2.1 _ (by simp)
  have he (x : I) (hx : x ≠ i) (hy : x ≠ j) : (Equiv.swap i j ∘ p) x = p x :=
    Equiv.swap_apply_of_ne_of_ne (fun h => hx (hp.1.injective (h.trans h1.symm)))
      (fun h => hy (hp.1.injective (h.trans h2.symm)))
  have ha : (Equiv.swap i j ∘ p) i = j := by simp [h1]
  have hb : (Equiv.swap i j ∘ p) j = i := by simp [h2]
  have hf (x : I) (hx : x ∈ S) (h : (Equiv.swap i j ∘ p) x = x) :
      x ∈ (S.erase i).erase j ∧ p x = x := by
    have hx1 : x ≠ i := by rintro rfl; exact hne (h.symm.trans ha)
    have hx2 : x ≠ j := by rintro rfl; exact hne (hb.symm.trans h)
    exact ⟨mem_erase.mpr ⟨hx2,mem_erase.mpr ⟨hx1,hx⟩⟩,(he x hx1 hx2).symm.trans h⟩
  refine ⟨⟨?_,?_,?_⟩,ha⟩
  · intro x
    by_cases hx : x = i
    · rw [hx,ha,hb]
    by_cases hy : x = j
    · rw [hy,hb,ha]
    rw [he x hx hy]
    change Equiv.swap i j (p (p x)) = x
    rw [hp.1 x,Equiv.swap_apply_of_ne_of_ne hx hy]
  · intro x hx
    exact (he x (fun h => hx (h.symm ▸ hi)) (fun h => hx (h.symm ▸ hj))).trans
      (hp.2.1 x (by simp [hx]))
  · intro x hx y hy h1' h2'
    exact hp.2.2 x (hf x hx h1').1 y (hf y hy h2').1 (hf x hx h1').2 (hf y hy h2').2

theorem exists_cover (S : Finset I) : ∃ p, covers S p := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hc : 1 < S.card
    · obtain ⟨i,hi,j,hj,hn⟩ := one_lt_card.mp hc
      have hsub : (S.erase i).erase j ⊂ S := Finset.ssubset_of_subset_of_ssubset (erase_subset _ _) (erase_ssubset hi)
      obtain ⟨p,hp⟩ := ih _ hsub
      exact ⟨_,(extend hi hj hn hp).1⟩
    · exact ⟨id,fun _ => rfl,fun _ _ => rfl,fun _ hx _ hy _ _ => card_le_one.mp (not_lt.mp hc) _ hx _ hy⟩

theorem nominated (S : Finset I) (i j : I) :
    ∃ p, covers S p ∧ (i ∈ S → j ∈ S → i ≠ j → p i = j) := by
  by_cases h : i ∈ S ∧ j ∈ S ∧ i ≠ j
  · obtain ⟨p,hp⟩ := exists_cover ((S.erase i).erase j)
    obtain ⟨hc,he⟩ := extend h.1 h.2.1 h.2.2 hp
    exact ⟨_,hc,fun _ _ _ => he⟩
  · obtain ⟨p,hp⟩ := exists_cover S
    exact ⟨p,hp,fun hi hj hn => (h ⟨hi,hj,hn⟩).elim⟩

def matching (S : Finset I) (i j : I) := Classical.choose (nominated S i j)

theorem matching_spec (S : Finset I) (i j : I) : covers S (matching S i j) ∧
    (i ∈ S → j ∈ S → i ≠ j → matching S i j i = j) := Classical.choose_spec (nominated S i j)

#print axioms preserves
#print axioms extend
#print axioms exists_cover
#print axioms nominated
#print axioms matching_spec
end Paper1Tail.Pairing
end
