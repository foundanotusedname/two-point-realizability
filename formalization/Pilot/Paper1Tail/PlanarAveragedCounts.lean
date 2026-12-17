import Pilot.Paper1Tail.PlanarCovariance
import Pilot.Paper1Tail.PlanarChoice

/-! Averaging over recipient choices. The conditional variance at a
source is the complete mass of its table times the same scalar Λ for
all sources. This exactly cancels the normalizing factor in its law. -/
open MeasureTheory Finset Paper1Phase.FluxReal Paper1Full.Resampling
noncomputable section
namespace Paper1Tail.Planar
attribute [local instance] Paper1Phase.FluxReal.uniform_prob
variable {I J : Type} [DecidableEq I]
  (P : I → Finset I) (β : I → J → I → ℝ)

def charge (A : Finset I) (i : I) (p : J) :=
  (if i ∈ A then (1:ℝ) else 0) - ∑ j ∈ A, if i ∈ P j then β i p j else 0

def variance (Λ : ℝ) (T : I → Finset J) (w : I → J → ℝ) (i : I) := Λ * ∑ p ∈ T i, w i p

omit [DecidableEq I] in
theorem variance_range (T : I → Finset J) (w : I → J → ℝ) {z Z : ℝ} (hz : 0 < z)
    (hl : ∀ i, z ≤ ∑ p ∈ T i, w i p) (hu : ∀ i, ∑ p ∈ T i, w i p ≤ Z)
    {k : ℕ} (hk : Z / z ≤ (k:ℝ)^2) (i : I) :
    1 ≤ variance (1/z) T w i ∧ variance (1/z) T w i ≤ (k:ℝ)^2 := by
  rw [variance,one_div,← div_eq_inv_mul]
  exact ⟨(one_le_div hz).mpr (hl i),(div_le_div_of_nonneg_right (hu i) hz.le).trans hk⟩

variable [MeasurableSpace J] [Countable J] [MeasurableSingletonClass J]

theorem averaged_counts (k : ℕ) (L : I → ℕ) (b : I → ℝ) (d : J) (T : I → Finset J)
    (w : I → J → ℝ) (Λ : ℝ) (h : Layered L P) (hk : 1 ≤ k)
    (hv : ∀ i, 1 ≤ variance Λ T w i ∧ variance Λ T w i ≤ (k:ℝ)^2)
    (hz : ∀ i, 0 < ∑ p ∈ T i, w i p) (hw : ∀ i, ∀ p ∈ T i, 0 ≤ w i p)
    (A B S : Finset I) (ha : touch P A ⊆ S) (hb : touch P B ⊆ S) :
    let M := fun ω => count k L P (fun i => β i (select d T w ω i)) b (variance Λ T w)
    (∫ ω, ∫ u, (M ω A u - ∑ i ∈ A, b i) * (M ω B u - ∑ j ∈ B, b j)
      ∂iid uniform I ∂iid uniform I) =
      ∑ i ∈ S, ∑ p ∈ T i, Λ * w i p * (charge P β A i p * charge P β B i p) := by
  intro M
  let f := fun i p => charge P β A i p * charge P β B i p
  have hi (i) := select_integral d T w i (hz i) (hw i) Λ (f i)
  have he (ω) : (∫ u, (M ω A u - ∑ i ∈ A, b i) * (M ω B u - ∑ j ∈ B, b j) ∂iid uniform I) =
      ∑ i ∈ S, (Λ * ∑ p ∈ T i, w i p) * f i (select d T w ω i) := by
    refine (count_covariance k L P (fun i => β i (select d T w ω i)) b (variance Λ T w)
      h hk hv A B S ha hb).trans ?_
    exact sum_congr rfl fun _ _ => mul_assoc _ _ _
  simp_rw [he]
  rw [integral_finset_sum S (fun i _ => (hi i).1)]
  exact sum_congr rfl fun i _ => (hi i).2

#print axioms variance_range
#print axioms averaged_counts
end Paper1Tail.Planar
end
