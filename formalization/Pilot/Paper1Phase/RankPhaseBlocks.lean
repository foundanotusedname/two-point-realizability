import Pilot.Paper1Closure.RationalBoxes

/-! Push a fixed-count law through a partition into equally sized blocks.
Both the count and the two-site moments are computed before box averaging. -/
open Finset Paper1.Boxes Paper1.Closure
noncomputable section
namespace Paper1.RankPhase
variable {S T : Type} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
  {m l : ℕ} {φ : ℝ}

def inflate (π : S → T) (X : Finset T) := univ.filter (fun x => π x ∈ X)

def push (π : S → T) (p : Finset T → ℝ) (Y : Finset S) : ℝ :=
  ∑ X, p X * atom (inflate π X) Y

omit [DecidableEq S] [Fintype T] in
theorem inflate_card (π : S → T) (hf : ∀ y, (univ.filter fun x => π x = y).card = m)
    (X : Finset T) : (inflate π X).card = X.card*m := by
  have he (x : S) : (if π x ∈ X then 1 else 0 : ℕ) =
      ∑ y ∈ X, if π x = y then 1 else 0 := by simp
  calc
    _ = ∑ x : S, if π x ∈ X then 1 else 0 := by simp [inflate,← sum_filter]
    _ = ∑ y ∈ X, ∑ x : S, if π x = y then 1 else 0 := by simp_rw [he]; rw [sum_comm]
    _ = _ := by simp [← sum_filter,hf]

theorem push_avg (π : S → T) (p : Finset T → ℝ) (g : Finset S → ℝ) :
    avg (push π p) g = avg p (fun X => g (inflate π X)) := by
  simp only [avg,push,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro X _
  simp [atom,mul_ite,ite_mul]

omit [Fintype T] in
theorem inflate_occ (π : S → T) (x : S) (X : Finset T) :
    occ x (inflate π X) = occ (π x) X := by simp [occ,inflate]

theorem push_legal (π : S → T) (hf : ∀ y, (univ.filter fun x => π x = y).card = m)
    {p : Finset T → ℝ} (hp : Legal l φ p) : Legal (l*m) φ (push π p) := by
  refine ⟨fun Y => sum_nonneg fun X _ => mul_nonneg (hp.1 X) (atom_range _ _).1,?_,?_,?_⟩
  · intro Y hY
    apply sum_eq_zero
    intro X _
    by_cases hx : X.card = l
    · have he : inflate π X ≠ Y := fun e => hY (by rw [← e,inflate_card π hf,hx])
      simp [atom,he]
    · rw [hp.2.1 X hx,zero_mul]
  · rw [push_avg]
    exact hp.2.2.1
  · intro x
    rw [push_avg]
    simp only [inflate_occ]
    exact hp.2.2.2 (π x)

theorem uniform_cov (hl : l ≤ Fintype.card T) (ht : 2 ≤ Fintype.card T) (x y : T) :
    let K := (Fintype.card T:ℝ)
    let ρ := (l:ℝ)/K
    avg (uniform l) (fun X => occ x X * occ y X) - ρ^2 =
      ρ*(1-ρ) * (K*(if x = y then 1 else 0)-1) / (K-1) := by
  intro K ρ
  by_cases h : x = y
  · subst y
    have ht' : (2:ℝ) ≤ K := by unfold K; exact_mod_cast ht
    have he : (fun X => occ x X * occ x X) = occ x := by
      funext X
      by_cases hx : x ∈ X <;> simp [occ,hx]
    rw [he,(uniform_legal hl (by omega)).2.2.2 x,if_pos rfl,mul_one,
      mul_div_cancel_right₀ _ (by linarith : K-1 ≠ 0)]
    change ρ - ρ^2 = _
    ring
  · rw [if_neg h,mul_zero,zero_sub,mul_neg,mul_one]
    exact uniform_pair_cov hl ht h

theorem push_cov (π : S → T) (hl : l ≤ Fintype.card T) (ht : 2 ≤ Fintype.card T)
    (x y : S) :
    let K := (Fintype.card T:ℝ)
    let ρ := (l:ℝ)/K
    avg (push π (uniform l)) (fun X => occ x X * occ y X) - ρ^2 =
      ρ*(1-ρ) * (K*(if π x = π y then 1 else 0)-1) / (K-1) := by
  intro K ρ
  rw [push_avg]
  simp only [inflate_occ]
  exact uniform_cov hl ht _ _

#print axioms inflate_card
#print axioms push_avg
#print axioms inflate_occ
#print axioms push_legal
#print axioms uniform_cov
#print axioms push_cov
end Paper1.RankPhase
end
