import Pilot.Paper1Tail.PlanarBridgeLocal
import Pilot.Paper1Tail.PlanarVoteLocal
import Pilot.Paper1Tail.PlanarAveragedCounts

/-! The tables only need to agree on their finite lists. The coefficient
comparison may be restricted to selected entries. -/
open MeasureTheory Finset Paper1Phase.FluxReal Paper1Full.Resampling
noncomputable section
namespace Paper1Tail.Planar.Bridge
attribute [local instance] Paper1Phase.FluxReal.uniform_prob
variable {I K J : Type} (e : I ↪ K) (k : ℕ) (d : J) (Λ : ℝ)
  {L : I → ℕ} {P : I → Finset I} {β : I → J → I → ℝ} {b : I → ℝ}
  {T : I → Finset J} {W : I → J → ℝ}
  {L' : K → ℕ} {P' : K → Finset K} {β' : K → J → K → ℝ} {b' : K → ℝ}
  {T' : K → Finset J} {W' : K → J → ℝ}
  {ω u : I → ℝ} {ω' u' : K → ℝ} {U : Finset I}
  (ht : ∀ i ∈ U, T' (e i) = T i) (hw : ∀ i ∈ U, ∀ p ∈ T i, W' (e i) p = W i p)
include ht hw
set_option maxHeartbeats 1800000

theorem variance_local (i : I) (hi : i ∈ U) :
    variance Λ T' W' (e i) = variance Λ T W i := by
  rw [variance,variance,ht i hi,sum_congr rfl (hw i hi)]

theorem select_local (hω : ∀ i ∈ U, ω' (e i) = ω i) (i : I) (hi : i ∈ U) :
    Paper1Tail.Planar.select d T' W' ω' (e i) = Paper1Tail.Planar.select d T W ω i := by
  rw [Paper1Tail.Planar.select,Paper1Tail.Planar.select,ht i hi,hω i hi]
  exact table_congr d _ _ (hw i hi)

def raw (L : I → ℕ) (P : I → Finset I) (β : I → J → I → ℝ) (b : I → ℝ)
    (T : I → Finset J) (W : I → J → ℝ) (A : Finset I) (ω u : I → ℝ) :=
  count k L P (fun j => β j (Paper1Tail.Planar.select d T W ω j)) b (variance Λ T W) A u

theorem raw_local (hc : ∀ i ∈ U, P i ⊆ U) (hp : ∀ i ∈ U, P' (e i) = (P i).map e)
    (hb : ∀ i ∈ U, b' (e i) = b i) (hl : ∀ i ∈ U, L' (e i) = L i)
    (hω : ∀ i ∈ U, ω' (e i) = ω i) (hu : ∀ i ∈ U, u' (e i) = u i)
    (hβ : ∀ i ∈ U, ∀ j ∈ P i, let p := Paper1Tail.Planar.select d T W ω j
      β' (e j) p (e i) = β j p i) (A : Finset I) (ha : A ⊆ U) :
    raw k d Λ L' P' β' b' T' W' (A.map e) ω' u' = raw k d Λ L P β b T W A ω u := by
  refine count_local e k hc hp hb (variance_local e Λ ht hw) ?_ hu hl A ha
  intro i hi j hj
  rw [select_local e d ht hw hω j (hc i hi hj)]
  exact hβ i hi j hj

#print axioms variance_local
#print axioms select_local
#print axioms raw
#print axioms raw_local
end Paper1Tail.Planar.Bridge
end
