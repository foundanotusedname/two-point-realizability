import Pilot.Paper1Tail.PivotalCell
import Mathlib.Data.Fin.Tuple.Basic

/-! A deterministic evaluation of the cell on independent real marks.
The selection order depends only on the set of fractional offsets. -/
open Finset
noncomputable section
namespace Paper1Tail.Pivotal
variable {I : Type} [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
theorem pair_exists (S : Finset I) (h : 1 < S.card) :
    ∃ p : I × I, p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2 := by
  obtain ⟨i,hi,j,hj,hn⟩ := one_lt_card.mp h
  exact ⟨(i,j),hi,hj,hn⟩

def select (S : Finset I) : Option (I × I) :=
  if h : 1 < S.card then some (Classical.choose (pair_exists S h)) else none

omit [Fintype I] [DecidableEq I] in
theorem select_some {S : Finset I} {p : I × I} (hp : select S = some p) :
    p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2 := by
  unfold select at hp
  split at hp
  · rename_i h
    cases Option.some.inj hp
    exact Classical.choose_spec (pair_exists S h)
  · contradiction

omit [Fintype I] [DecidableEq I] in
theorem select_none {S : Finset I} (hp : select S = none) : S.card ≤ 1 := by
  by_contra! h
  simp [select,h] at hp

def marked (p : Option (I × I)) (x : I → ℝ) (t : ℝ) : I → ℝ :=
  match p with
  | none => x
  | some (i,j) => if t < weight (x i) (x j) then update x i j true else update x i j false

def step (x : I → ℝ) (t : ℝ) := marked (select (fractional x)) x t

def run : (n : ℕ) → (I → ℝ) → (Fin n → ℝ) → I → ℝ
  | 0, x, _ => x
  | n+1, x, t => run n (step x (t 0)) (fun j => t j.succ)

theorem step_spec {x : I → ℝ} (hx : ∀ k, 0 ≤ x k ∧ x k ≤ 1) (t : ℝ) :
    (∀ k, 0 ≤ step x t k ∧ step x t k ≤ 1) ∧
    (∑ k, step x t k) = (∑ k, x k) ∧
    (∀ k, k ∉ fractional x → step x t k = x k) ∧
    ((fractional x).card ≤ 1 ∧ step x t = x ∨
      (fractional (step x t)).card < (fractional x).card) := by
  unfold step
  cases hp : select (fractional x) with
  | none => exact ⟨hx,rfl,fun _ _ => rfl,Or.inl ⟨select_none hp,rfl⟩⟩
  | some p =>
    rcases p with ⟨i,j⟩
    obtain ⟨hi,hj,hn⟩ := select_some hp
    have h (u : Bool) : (∀ k, 0 ≤ update x i j u k ∧ update x i j u k ≤ 1) ∧
        (∑ k, update x i j u k) = (∑ k, x k) ∧
        (∀ k, k ∉ fractional x → update x i j u k = x k) ∧
        (fractional (update x i j u)).card < (fractional x).card := by
      obtain ⟨hr,hd⟩ := update_progress hx hi hj hn u
      refine ⟨hr,update_sum _ _ _ _,?_,card_lt_card hd⟩
      intro k hk
      exact update_else x (i:=i) (j:=j) (k:=k) (fun e => hk (e.symm ▸ hi)) (fun e => hk (e.symm ▸ hj)) u
    have he : marked (some (i,j)) x t = update x i j (decide (t < weight (x i) (x j))) := by
      by_cases ht : t < weight (x i) (x j) <;> simp [marked,ht]
    rw [he]
    obtain ⟨ha,hb,hc,hd⟩ := h (decide (t < weight (x i) (x j)))
    exact ⟨ha,hb,hc,Or.inr hd⟩

theorem run_spec {x : I → ℝ} (hx : ∀ k, 0 ≤ x k ∧ x k ≤ 1) (n : ℕ) (t : Fin n → ℝ) :
    (∀ k, 0 ≤ run n x t k ∧ run n x t k ≤ 1) ∧
    (∑ k, run n x t k) = (∑ k, x k) ∧
    (∀ k, k ∉ fractional x → run n x t k = x k) ∧
    ((fractional x).card ≤ n+1 → (fractional (run n x t)).card ≤ 1) := by
  induction n generalizing x with
  | zero => exact ⟨hx,rfl,fun _ _ => rfl,fun h => h⟩
  | succ n ih =>
    obtain ⟨ha,hb,hc,hd⟩ := step_spec hx (t 0)
    obtain ⟨hr,hs,hf,hl⟩ := ih ha (fun i => t i.succ)
    rw [run]
    refine ⟨hr,hs.trans hb,?_,?_⟩
    · intro k hk
      have he := hc k hk
      have hnf : k ∉ fractional (step x (t 0)) := by simpa [fractional,he] using hk
      exact (hf k hnf).trans he
    · intro h
      apply hl
      rcases hd with ⟨hc',he⟩ | hlt
      · rw [he]; omega
      · omega

theorem cell_terminal {x : I → ℝ} (hx : ∀ k, 0 ≤ x k ∧ x k ≤ 1)
    (t : Fin (Fintype.card I) → ℝ) :
    (fractional (run (Fintype.card I) x t)).card ≤ 1 :=
  (run_spec hx _ t).2.2.2 ((card_le_univ _).trans (Nat.le_succ _))

#print axioms pair_exists
#print axioms select_some
#print axioms select_none
#print axioms step_spec
#print axioms run_spec
#print axioms cell_terminal
end Paper1Tail.Pivotal
end
