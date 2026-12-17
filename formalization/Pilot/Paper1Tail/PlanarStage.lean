import Pilot.Paper1Tail.PlanarRound

/-! Recursion over levels for the conditional graph. Nodes can be an
infinite set. Only finite incoming lists are used at each operation. -/
open MeasureTheory Finset
noncomputable section
namespace Paper1Tail.Planar
variable {I : Type} (k : ℕ) (L : I → ℕ) (P : I → Finset I)
  (β : I → I → ℝ) (b V : I → ℝ)

def stage (ω : I → ℝ) : ℕ → I → ℝ
  | 0, i => error k (b i) (V i) (ω i)
  | n+1, i => error k (b i - ∑ j ∈ P i, β j i * stage ω n j) (V i) (ω i)

def noise (i : I) (ω : I → ℝ) := stage k P β b V ω (L i) i

def load (i : I) (ω : I → ℝ) := b i - ∑ j ∈ P i, β j i * noise k L P β b V j ω

def Layered : Prop := ∀ i, ∀ j ∈ P i, L j + 1 = L i

theorem noise_eq (h : Layered L P) (i : I) (ω : I → ℝ) :
    noise k L P β b V i ω = error k (load k L P β b V i ω) (V i) (ω i) := by
  unfold load noise
  cases he : L i with
  | zero =>
    have ht : P i = ∅ := by
      ext j
      simp
      intro hj
      have := h i j hj
      omega
    simp [stage,ht]
  | succ n =>
    rw [stage]
    congr 2
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Nat.succ.inj ((h i j hj).trans he)]

theorem noise_meas (i : I) : Measurable (noise k L P β b V i) := by
  suffices ∀ n i, Measurable fun ω => stage k P β b V ω n i from this (L i) i
  intro n
  induction n with
  | zero =>
    intro i
    simp only [stage]
    exact error_meas k measurable_const measurable_const (measurable_pi_apply i)
  | succ n ih =>
    intro i
    simp only [stage]
    exact error_meas k (measurable_const.sub (Finset.measurable_sum (P i)
      (fun j _ => measurable_const.mul (ih j)))) measurable_const (measurable_pi_apply i)

theorem noise_bound (i : I) (ω : I → ℝ) : |noise k L P β b V i ω| ≤ (k:ℝ)+1 := by
  unfold noise
  cases L i <;> rw [stage] <;> exact (error_support _ _ _ _).2

theorem noise_integer (h : Layered L P) (i : I) (ω : I → ℝ) :
    ∃ z : ℤ, load k L P β b V i ω + noise k L P β b V i ω = (z:ℝ) := by
  rw [noise_eq k L P β b V h i]
  exact (error_support _ _ _ _).1

#print axioms noise_eq
#print axioms noise_meas
#print axioms noise_bound
#print axioms noise_integer
end Paper1Tail.Planar
end
