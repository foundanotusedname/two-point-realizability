import Pilot.Paper1Closure.SpectralHessian

/-! Finite ANOVA for equally sized fibres. The gap in the pair-square
inequality is exactly the sum of squared differences of the block totals. -/
open Finset
noncomputable section
namespace Paper1.RankPhase
variable {S T : Type} [Fintype S] [Fintype T] [DecidableEq T] {m : ℕ}

omit [Fintype S] in
theorem pair_square (A : Finset S) (z : S → ℝ) :
    (∑ x ∈ A, ∑ y ∈ A, (z y - z x)^2) =
    2 * A.card * (∑ x ∈ A, (z x)^2) - 2 * (∑ x ∈ A, z x)^2 := by
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,
    ← sum_mul,← mul_sum]
  ring

def total (π : S → T) (z : S → ℝ) (u : T) := ∑ x ∈ univ.filter (fun x => π x = u), z x

theorem sum_total (π : S → T) (z : S → ℝ) : (∑ u, total π z u) = ∑ x, z x := by
  simp only [total,sum_filter]
  rw [sum_comm]
  simp

theorem sum_within (π : S → T) (z : S → ℝ)
    (hf : ∀ u, (univ.filter fun x => π x = u).card = m) :
    (∑ x, ∑ y, if π x = π y then (z y - z x)^2 else 0) =
    2 * m * (∑ x, (z x)^2) - 2 * (∑ u, (total π z u)^2) := by
  let B (u : T) := univ.filter (fun x => π x = u)
  calc
    _ = ∑ u, ∑ x ∈ B u, ∑ y ∈ B u, (z y - z x)^2 := by
      simp only [B,sum_filter]
      rw [sum_comm (s:=univ) (t:=univ) (f:=fun (u : T) (x : S) =>
        if π x = u then ∑ y, if π y = u then (z y - z x)^2 else 0 else 0)]
      apply sum_congr rfl
      intro x _
      rw [sum_ite_eq,if_pos (mem_univ _)]
      simp only [eq_comm (a:=π x)]
    _ = ∑ u, (2 * m * total π (fun x => (z x)^2) u - 2 * (total π z u)^2) := by
      exact sum_congr rfl fun u _ => by rw [pair_square, show (B u).card = m from hf u]; rfl
    _ = _ := by rw [sum_sub_distrib,← mul_sum,← mul_sum,sum_total]

theorem between_identity (π : S → T) (z : S → ℝ)
    (hf : ∀ u, (univ.filter fun x => π x = u).card = m)
    (hc : Fintype.card T * m = Fintype.card S) :
    (∑ x, ∑ y, (z y - z x)^2) - Fintype.card T *
    (∑ x, ∑ y, if π x = π y then (z y - z x)^2 else 0) =
    ∑ u, ∑ v, (total π z v - total π z u)^2 := by
  rw [pair_square,sum_within π z hf,pair_square,card_univ,card_univ,← hc,Nat.cast_mul,sum_total]
  ring

theorem between_pos (π : S → T) (z : S → ℝ)
    (hf : ∀ u, (univ.filter fun x => π x = u).card = m)
    (hc : Fintype.card T * m = Fintype.card S)
    (hn : ∃ u v, total π z u ≠ total π z v) :
    Fintype.card T * (∑ x, ∑ y, if π x = π y then (z y - z x)^2 else 0) <
    ∑ x, ∑ y, (z y - z x)^2 := by
  rw [← sub_pos,between_identity π z hf hc]
  obtain ⟨u,v,h⟩ := hn
  apply sum_pos' (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
  exact ⟨v,mem_univ _,sum_pos' (fun _ _ => sq_nonneg _) ⟨u,mem_univ _,
    sq_pos_of_ne_zero (sub_ne_zero.mpr h)⟩⟩

#print axioms pair_square
#print axioms sum_total
#print axioms sum_within
#print axioms between_identity
#print axioms between_pos
end Paper1.RankPhase
end
