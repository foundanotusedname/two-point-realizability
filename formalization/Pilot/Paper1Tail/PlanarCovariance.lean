import Pilot.Paper1Tail.PlanarCollect
import Pilot.Paper1Tail.PlanarMoments

/-! Cell moments on the conditional graph. Contributions of all incoming
and outgoing edges are derived from the recursively rounded counts. -/
open MeasureTheory Finset Paper1Phase.FluxReal Paper1Full.Resampling
noncomputable section
namespace Paper1Tail.Planar
attribute [local instance] Paper1Phase.FluxReal.uniform_prob
variable {I : Type} [DecidableEq I] (k : ℕ) (L : I → ℕ) (P : I → Finset I)
  (β : I → I → ℝ) (b V : I → ℝ)
  (h : Layered L P) (hk : 1 ≤ k) (hv : ∀ i, 1 ≤ V i ∧ V i ≤ (k:ℝ)^2)
local notation "ξ" => noise k L P β b V
include h hk hv

theorem count_centered (A : Finset I) :
    (∫ ω, count k L P β b V A ω - ∑ i ∈ A, b i ∂iid uniform I) = 0 := by
  simp_rw [count_collect P β k L b V A (touch P A) (Finset.Subset.refl _)]
  rw [integral_finset_sum _ (fun i _ => (noise_int k L P β b V i).const_mul _)]
  simp only [integral_const_mul,noise_mean k L P β b V h hk hv,mul_zero,sum_const_zero]

theorem count_covariance (A B S : Finset I) (ha : touch P A ⊆ S) (hb : touch P B ⊆ S) :
    (∫ ω, (count k L P β b V A ω - ∑ i ∈ A, b i) * (count k L P β b V B ω - ∑ j ∈ B, b j)
      ∂iid uniform I) = ∑ i ∈ S, V i * coeff P β A i * coeff P β B i := by
  let f := fun i j ω => (coeff P β A i * coeff P β B j) * (ξ i ω * ξ j ω)
  have hi (i j) : Integrable (f i j) (iid uniform I) := (noise_product_int k L P β b V i j).const_mul _
  have he (ω : I → ℝ) : (count k L P β b V A ω - ∑ i ∈ A, b i) *
      (count k L P β b V B ω - ∑ j ∈ B, b j) = ∑ i ∈ S, ∑ j ∈ S, f i j ω := by
    rw [count_collect P β k L b V A S ha,count_collect P β k L b V B S hb,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by unfold f; ring
  simp_rw [he]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum S (fun j _ => hi i j))]
  refine sum_congr rfl fun i hi' => ?_
  rw [integral_finset_sum _ (fun j _ => hi i j),sum_eq_single_of_mem i hi']
  · unfold f
    rw [integral_const_mul,noise_product k L P β b V h hk hv,if_pos rfl]
    ring
  · intro j _ hji
    unfold f
    rw [integral_const_mul,noise_product k L P β b V h hk hv,if_neg (Ne.symm hji),mul_zero]

#print axioms count_centered
#print axioms count_covariance
end Paper1Tail.Planar
end
