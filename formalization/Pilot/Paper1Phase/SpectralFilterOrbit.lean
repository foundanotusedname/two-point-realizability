import Pilot.Paper1Phase.SpectralFilterSpan
import Pilot.Paper1Phase.SpectralFilter

/-! The explicit approximants use differences between neighboring shifts
of the centered process. The same real linear combination is used in both
Hilbert spaces, including their limits. -/
open Finset Filter
open scoped InnerProductSpace Topology
noncomputable section
namespace Paper1Phase.Spectral
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def orbitApprox (x : ℕ → E) (m n : ℕ) : E :=
  (n : ℝ)⁻¹ • (∑ r ∈ range n, ∑ k ∈ range r, (x (m*k) - x (m*k+1)))

theorem graph_orbitApprox (x : ℕ → E) (y : ℕ → F) (m n : ℕ) :
    (orbitApprox x m n, orbitApprox y m n) ∈ graphSpan x y := by
  let H := graphSpan x y
  have h : (n : ℝ)⁻¹ • (∑ r ∈ range n, ∑ k ∈ range r,
      ((x (m*k), y (m*k)) - (x (m*k+1),y (m*k+1)))) ∈ H := by
    apply H.smul_mem
    refine H.sum_mem fun r _ => H.sum_mem fun k _ => ?_
    exact H.sub_mem (orbit_mem x y _) (orbit_mem x y _)
  have expand (a : E × F) (ha : a ∈ H) : (a.1,a.2) ∈ H := ha
  have hx := expand _ h
  simpa only [Prod.smul_fst,Prod.smul_snd,Prod.fst_sum,Prod.snd_sum,Prod.fst_sub,
    Prod.snd_sub] using hx

theorem orbit_monomial (m n : ℕ) (z : ℂ) :
    orbitApprox (fun i => z^i) m n = inverseApprox m n z := by
  have he (k : ℕ) : z^(m*k) - z^(m*k+1) = (1-z) * (z^m)^k := by
    rw [pow_succ, pow_mul]
    ring
  unfold orbitApprox inverseApprox
  simp_rw [he,Finset.mul_sum]
  rw [Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast,div_eq_mul_inv,mul_comm]

theorem lift_inverse_limit [CompleteSpace E] {x : ℕ → E} {y : ℕ → F}
    (h : ∀ i j, ⟪x i,x j⟫_ℝ = ⟪y i,y j⟫_ℝ) {m : ℕ} {g : F}
    (hv : Tendsto (orbitApprox y m) atTop (𝓝 g)) :
    ∃ f : E, Tendsto (orbitApprox x m) atTop (𝓝 f) ∧ ‖f‖ = ‖g‖ :=
  graph_complete h (fun n => graph_orbitApprox x y m n) hv

#print axioms graph_orbitApprox
#print axioms orbit_monomial
#print axioms lift_inverse_limit
end Paper1Phase.Spectral
end
