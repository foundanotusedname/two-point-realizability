import Pilot.Paper1Tail.PlanarBridgeShell
import Pilot.Paper1Tail.PlanarBridgeSeries

/-! Full geometric expectation of the candidate table. The absolute series
is integrable before taking expectations and summing over all levels. -/
open MeasureTheory Metric Set Paper1Tail.Kernel
open scoped ENNReal Function
noncomputable section
namespace Paper1Tail.Planar.Bridge
variable {E F : Set Plane} {ε S : ℝ}
variable {Q P I : Type}
  (p : Q → ℕ → P) (i : Q → ℕ → I) (s : Q → ℕ → Finset I) (w : Q → ℕ → I → ℝ)
  (a : Q → ℕ → ℝ)
set_option maxHeartbeats 1800000

def columns (ε S : ℝ) (E F : Set Plane) (j : ℕ) :=
  entry p i s w a (weighted ε (S*100^j) E F) j

variable [MeasurableSpace I] [MeasurableSingletonClass I] [DecidableEq I] [Countable Q]
    (A : Q → Set Plane) (h : ∀ q, 0 < volume.real (A q))
    (ha : ∀ q k, 0 < a q k) (hi : ∀ q k, i q k ∈ s q k)
    (hw : ∀ q k, ∀ l ∈ s q k, 0 ≤ w q k l) (hx : ∀ q k, w q k (i q k) = a q k)
    (ht : ∀ q k, ∑ l ∈ s q k, w q k l = a q (k+1)) (hzero : ∀ q, a q 0 = volume.real (A q))
    (hm : ∀ q, MeasurableSet (A q)) (hd : Pairwise (Disjoint on A)) (hc : ⋃ q, A q = Set.univ)
    (hb : ∀ q j, 2*a q j ≤ a q (j+1))
include h ha hi hw hx ht hzero hm hd hc hb

theorem geometric_integral (he : 0 < ε) (hε : closedBall equilateral ε ⊆ {u | Good u})
    (hs : 0 < S) (hE : MeasurableSet E) (hF : MeasurableSet F) (hv : volume E ≠ ⊤) (Λ : ℝ) :
    let μ := (poolLaw P).prod (locations A h)
    let f := columns p i s w a ε S E F
    (∀ᵐ z ∂μ, Summable (fun j => ‖variation f Λ j z‖)) ∧
    Integrable (fun z => ∑' j, variation f Λ j z) μ ∧
    (∀ᵐ z ∂μ, Summable (fun j => ‖total f Λ j z‖)) ∧
    Integrable (fun z => ∑' j, total f Λ j z) μ ∧
    (∫ z, ∑' j, total f Λ j z ∂μ) = 4*Λ*H ε S E F := by
  intro μ f
  have hh (j : ℕ) (c : Fin 4) := shell p i s w a A h ha hi hw hx ht hzero hm hd hc hb he hε
    (show 0 < S*100^j by positivity) hE hF hv j c
  have h₁ (j c) := (hh j c).1
  have h₂ (j c) := (hh j c).2.2.1
  have h₃ (j c) := (hh j c).2.2.2.1
  have h₄ (j c) := (hh j c).2.2.2.2.1
  have h₅ (j c) := (hh j c).2.2.2.2.2
  obtain ⟨ha₁,ha₂,ha₃,ha₄,heq⟩ := series_int f Λ (M:=2 * volume.real E) (S:=S) h₁ h₂ h₃ h₄
  refine ⟨ha₁,ha₂,ha₃,ha₄,heq.trans ?_⟩
  rw [← (H_series he hε hs hE hF hv Λ).tsum_eq]
  refine tsum_congr fun j => ?_
  have hint (c) : Integrable (fun z => Λ * ∑' q, f j c q z) μ := (h₄ j c).const_mul Λ
  unfold total
  rw [integral_finset_sum _ (fun c _ => hint c)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [integral_const_mul]
  exact congrArg (Λ * ·) (h₅ j c)

#print axioms columns
#print axioms geometric_integral
end Paper1Tail.Planar.Bridge
end
