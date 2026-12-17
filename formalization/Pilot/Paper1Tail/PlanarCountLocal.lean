import Pilot.Paper1Tail.PlanarCountField

/-! Total displacement of the recursive predecessors is controlled by
one geometric scale. The second input need not satisfy the layer rule. -/
open Finset
noncomputable section
namespace Paper1Tail.Planar.Lattice.Field
set_option maxHeartbeats 2100000
variable {J : ℕ} {D s : ℝ} {L L' : N → ℕ} {P P' : N → Finset N} {β β' : N → N → ℝ}
  {b b' V V' ω ω' : N → ℝ}

def within (L : N → ℕ) (J : ℕ) (D s : ℝ) (i : N) := L i ≤ J ∧
  dist (point i.2) 0 + D*(s*100^(L i)) ≤ (D+1)*(s*100^J)

variable (hD : 0 ≤ D) (hs : 0 ≤ s) (hl : Layered L P)
  (hd : ∀ i, ∀ j ∈ P i, dist (point j.2) (point i.2) ≤ D*(s*100^(L j)))
include hD hs

theorem within_bound {i : N} (hi : within L J D s i) : dist (point i.2) 0 ≤ (D+1)*(s*100^J) :=
  le_trans (le_add_of_nonneg_right (by positivity)) hi.2

theorem within_start {a : Site} (ha : dist (point a) 0 ≤ s*100^J) {i : N}
    (hi : i ∈ fiber a) (hj : L i ≤ J) : within L J D s i := by
  have hp : D*(s*100^(L i)) ≤ D*(s*100^J) := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hj) hs) hD
  refine ⟨hj,?_⟩
  rw [fiber_mem.mp hi]
  linarith

include hl hd

theorem within_step {i j : N} (hi : within L J D s i) (hj : j ∈ P i) : within L J D s j := by
  have he := hl i j hj
  have h := hi.2
  rw [← he,pow_succ] at h
  have ht := dist_triangle (point j.2) (point i.2) 0
  refine ⟨(Nat.le_succ _).trans (he.trans_le hi.1),?_⟩
  have hpos : 0 ≤ D*(s*100^(L j)) := by positivity
  linarith [hd i j hj]

theorem count_local (k : ℕ) {a : Site} (ha : dist (point a) 0 ≤ s*100^J)
    (hj : ∀ i ∈ fiber a, L i ≤ J)
    (he : ∀ i, L i ≤ J → dist (point i.2) 0 ≤ (D+1)*(s*100^J) →
      L i = L' i ∧ P i = P' i ∧ b i = b' i ∧ V i = V' i ∧ ω i = ω' i ∧
      ∀ j ∈ P i, β j i = β' j i) :
    Planar.count k L P β b V (fiber a) ω = Planar.count k L' P' β' b' V' (fiber a) ω' := by
  have hh (n : ℕ) (i : N) (hi : within L J D s i) :
      stage k P β b V ω n i = stage k P' β' b' V' ω' n i := by
    induction n generalizing i with
    | zero =>
      obtain ⟨_,_,h₁,h₂,h₃,_⟩ := he i hi.1 (within_bound hD hs hi)
      rw [stage,stage,h₁,h₂,h₃]
    | succ n ih =>
      obtain ⟨_,h₀,h₁,h₂,h₃,h₄⟩ := he i hi.1 (within_bound hD hs hi)
      have ht : (∑ j ∈ P i, β j i * stage k P β b V ω n j) =
          ∑ j ∈ P' i, β' j i * stage k P' β' b' V' ω' n j :=
        sum_congr h₀ fun j h => by
          rw [← h₀] at h
          exact congrArg₂ (· * ·) (h₄ j h) (ih j (within_step hD hs hl hd hi h))
      rw [stage,stage,h₁,h₂,h₃,ht]
  have hn (i : N) (hi : within L J D s i) : noise k L P β b V i ω = noise k L' P' β' b' V' i ω' := by
    rw [noise,noise,← (he i hi.1 (within_bound hD hs hi)).1]
    exact hh _ i hi
  apply sum_congr rfl
  intro i h
  have hi := within_start hD hs ha h (hj i h)
  obtain ⟨_,h₀,h₁,_,_,h₄⟩ := he i hi.1 (within_bound hD hs hi)
  have ht : (∑ j ∈ P i, β j i * noise k L P β b V j ω) =
      ∑ j ∈ P' i, β' j i * noise k L' P' β' b' V' j ω' :=
    sum_congr h₀ fun j hh' => by
      rw [← h₀] at hh'
      exact congrArg₂ (· * ·) (h₄ j hh') (hn j (within_step hD hs hl hd hi hh'))
  rw [load,load,h₁,ht,hn i hi]

#print axioms within_bound
#print axioms within_start
#print axioms within_step
#print axioms count_local
end Paper1Tail.Planar.Lattice.Field
end
