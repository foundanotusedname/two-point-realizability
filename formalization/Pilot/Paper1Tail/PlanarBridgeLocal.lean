import Pilot.Paper1Tail.PlanarBridgeWindow

/-! Recursion along an embedding on a predecessor-closed window. Neither
the large graph nor the marks outside the image need any regularity. -/
open Finset
noncomputable section
namespace Paper1Tail.Planar.Bridge
variable {I K : Type} (e : I ↪ K) (k : ℕ) {L : I → ℕ} {P : I → Finset I}
  {β : I → I → ℝ} {b V : I → ℝ} {L' : K → ℕ} {P' : K → Finset K}
  {β' : K → K → ℝ} {b' V' : K → ℝ} {u : I → ℝ} {u' : K → ℝ} {U : Finset I}
  (hc : ∀ i ∈ U, P i ⊆ U) (hp : ∀ i ∈ U, P' (e i) = (P i).map e)
  (hb : ∀ i ∈ U, b' (e i) = b i) (hv : ∀ i ∈ U, V' (e i) = V i)
  (hβ : ∀ i ∈ U, ∀ j ∈ P i, β' (e j) (e i) = β j i) (hu : ∀ i ∈ U, u' (e i) = u i)
include hc hp hb hv hβ hu
set_option maxHeartbeats 1100000

theorem stage_local (n : ℕ) (i : I) (hi : i ∈ U) :
    stage k P' β' b' V' u' n (e i) = stage k P β b V u n i := by
  induction n generalizing i with
  | zero => rw [stage,stage,hb i hi,hv i hi,hu i hi]
  | succ n ih =>
    rw [stage,stage,hb i hi,hv i hi,hu i hi,hp i hi,Finset.sum_map]
    congr 2
    refine sum_congr rfl fun j hj => ?_
    rw [hβ i hi j hj,ih j (hc i hi hj)]

variable (hl : ∀ i ∈ U, L' (e i) = L i)
include hl

theorem noise_local (i : I) (hi : i ∈ U) :
    noise k L' P' β' b' V' (e i) u' = noise k L P β b V i u := by
  rw [noise,noise,hl i hi]
  exact stage_local e k hc hp hb hv hβ hu _ i hi

theorem count_local (A : Finset I) (ha : A ⊆ U) :
    count k L' P' β' b' V' (A.map e) u' = count k L P β b V A u := by
  have hn := noise_local e k hc hp hb hv hβ hu hl
  rw [count,count,Finset.sum_map]
  refine sum_congr rfl fun i hi => ?_
  rw [hn i (ha hi),load,load,hb i (ha hi),hp i (ha hi),Finset.sum_map]
  congr 2
  refine sum_congr rfl fun j hj => ?_
  rw [hβ i (ha hi) j hj,hn j (hc i (ha hi) hj)]

#print axioms stage_local
#print axioms noise_local
#print axioms count_local
end Paper1Tail.Planar.Bridge
end
