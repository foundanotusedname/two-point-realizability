import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.Basic
import Mathlib.Tactic.Linarith

/-! Recover a partition into constant blocks on every two-sided line.
A point belongs to the block beginning at the site obtained by stepping
backwards by the complement of its residue. -/
namespace Paper1Phase.Spectral
variable {Λ : Type*} [AddCommGroup Λ] {u : Λ} {m : ℕ} {J : Λ → ℕ}

theorem phase_backwards (hc : ∀ a, (J (a+u) + 1) % m = J a)
    (a : Λ) (n : ℕ) (h : J a + n < m) : J (a - n • u) = J a + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hl : J a + n < m := by omega
    have hl' : J a + n + 1 < m := by omega
    have he := hc (a - (n+1) • u)
    rw [succ_nsmul,sub_add_eq_sub_sub,sub_add_cancel,ih hl,Nat.mod_eq_of_lt hl'] at he
    rw [succ_nsmul,sub_add_eq_sub_sub]
    exact he.symm

theorem phase_forwards (hbd : ∀ a, J a < m) (hc : ∀ a, (J (a+u) + 1) % m = J a)
    {b : Λ} (hb : J b = m-1) (n : ℕ) (hn : n < m) : J (b+n • u) = m-1-n := by
  induction n with
  | zero => simpa using hb
  | succ n ih =>
    have hl : n < m := by omega
    have he := hc (b + n • u)
    rw [ih hl] at he
    rw [succ_nsmul,← add_assoc]
    have hh := hbd (b + n • u + u)
    by_cases ht : J (b + n • u + u) + 1 < m
    · rw [Nat.mod_eq_of_lt ht] at he
      omega
    · have h' : J (b + n • u + u) + 1 = m := by omega
      rw [h',Nat.mod_self] at he
      omega

theorem unique_block_origin {E : Type*} {X : Λ → E}
    (hbd : ∀ a, J a < m) (hc : ∀ a, (J (a+u) + 1) % m = J a)
    (hcopy : ∀ b, J b = m-1 → ∀ i < m, X (b + i • u) = X b) (a : Λ) :
    ∃! i : ℕ, i < m ∧ J (a - i • u) = m-1 ∧
      ∀ k < m, X ((a - i • u) + k • u) = X a := by
  let i := m - 1 - J a
  have ha := hbd a
  have hlt : i < m := by unfold i; omega
  have hi : J (a - i • u) = m-1 := by
    rw [phase_backwards hc a i (by unfold i; omega)]
    unfold i
    omega
  refine ⟨i,⟨hlt,hi,?_⟩,?_⟩
  · intro k hk
    have he := hcopy _ hi i hlt
    rw [sub_add_cancel] at he
    exact (hcopy _ hi k hk).trans he.symm
  · rintro j ⟨hj,hj',_⟩
    have he := phase_forwards hbd hc hj' j hj
    rw [sub_add_cancel] at he
    unfold i
    omega

#print axioms phase_backwards
#print axioms phase_forwards
#print axioms unique_block_origin
end Paper1Phase.Spectral
