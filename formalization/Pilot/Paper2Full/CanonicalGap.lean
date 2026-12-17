import Pilot.Paper2Full.CanonicalAtomic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-! A comparison of insertion weights at two locations. The expectation
of the tangent inequality controls the squared difference of square roots.
One common sequence of distant locations then detects the equality case. -/
open MeasureTheory Real Filter
open scoped Topology
noncomputable section
namespace Paper2.Canonical
set_option maxHeartbeats 1400000

def tiltGap (x y : ℝ) : ℝ := exp (-x) * y - exp (-x) * x + exp (-y) - exp (-x)

theorem root_gap (x y : ℝ) : (exp (-x / 2) - exp (-y / 2))^2 ≤ tiltGap x y := by
  have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((x-y)/2)) (Real.exp_pos (-x)).le
  have h1 : exp (-x) * exp ((x-y)/2) = exp (-x / 2) * exp (-y / 2) := by
    rw [← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  rw [h1] at he
  have hsq (z : ℝ) : exp (-z / 2)^2 = exp (-z) := by
    rw [sq,← Real.exp_add]
    congr 1
    ring
  unfold tiltGap
  nlinarith only [he,hsq x,hsq y]

theorem gap_nonneg (x y : ℝ) : 0 ≤ tiltGap x y := (sq_nonneg _).trans (root_gap x y)

theorem root_triangle (x y z : ℝ) :
    (exp (-x / 2) - exp (-y / 2))^2 ≤ 2 * (tiltGap x z + tiltGap y z) := by
  nlinarith only [root_gap x z,root_gap y z,sq_nonneg (exp (-x / 2) + exp (-y / 2) - 2 * exp (-z / 2))]

variable {E : Type} [MeasurableSpace E] {σ : Measure E} {X Y : E → ℝ} {Z : ℕ → E → ℝ}

theorem integrated_gap (hx : Integrable (fun u => exp (-X u)) σ)
    (hy : Integrable (fun u => exp (-Y u)) σ)
    (hxx : Integrable (fun u => exp (-X u) * X u) σ)
    (hxy : Integrable (fun u => exp (-X u) * Y u) σ)
    (hm : (∫ u, exp (-X u) ∂σ) = ∫ u, exp (-Y u) ∂σ) :
    Integrable (fun u => tiltGap (X u) (Y u)) σ ∧
    (∫ u, tiltGap (X u) (Y u) ∂σ) =
      (∫ u, exp (-X u) * Y u ∂σ) - ∫ u, exp (-X u) * X u ∂σ := by
  have h1 : Integrable (fun u => exp (-X u) * Y u - exp (-X u) * X u) σ := hxy.sub hxx
  have h2 : Integrable (fun u => exp (-X u) * Y u - exp (-X u) * X u + exp (-Y u)) σ := h1.add hy
  refine ⟨h2.sub hx,?_⟩
  unfold tiltGap
  rw [integral_sub h2 hx,integral_add h1 hy,integral_sub hxy hxx,hm,add_sub_cancel_right]

theorem far_gap_rigidity (hx : Measurable X) (hy : Measurable Y)
    (hi : ∀ n, Integrable (fun u => tiltGap (X u) (Z n u)) σ)
    (hj : ∀ n, Integrable (fun u => tiltGap (Y u) (Z n u)) σ)
    (hl : Tendsto (fun n => ∫ u, tiltGap (X u) (Z n u) ∂σ) atTop (𝓝 0))
    (hr : Tendsto (fun n => ∫ u, tiltGap (Y u) (Z n u) ∂σ) atTop (𝓝 0)) :
    X =ᵐ[σ] Y := by
  let F := fun u => (exp (-X u / 2) - exp (-Y u / 2))^2
  let G := fun n u => 2 * (tiltGap (X u) (Z n u) + tiltGap (Y u) (Z n u))
  have hg (n : ℕ) : Integrable (G n) σ := ((hi n).add (hj n)).const_mul 2
  have hf : Measurable F := ((hx.neg.div_const _).exp.sub (hy.neg.div_const _).exp).pow_const 2
  have hp : ∀ u, 0 ≤ F u := fun u => sq_nonneg _
  have he (n : ℕ) : ∀ u, F u ≤ G n u := fun u => root_triangle _ _ _
  have hfi : Integrable F σ := (hg 0).mono' hf.aestronglyMeasurable (ae_of_all _ fun u => by
    rw [Real.norm_eq_abs,abs_of_nonneg (hp u)]
    exact he 0 u)
  have ht : Tendsto (fun n => ∫ u, G n u ∂σ) atTop (𝓝 0) := by
    have hh := (hl.add hr).const_mul 2
    simp only [G,integral_const_mul,integral_add (hi _) (hj _)]
    simpa only [add_zero,mul_zero] using hh
  have hzero : (∫ u, F u ∂σ) = 0 := le_antisymm
    (ge_of_tendsto ht (Eventually.of_forall fun n => integral_mono hfi (hg n) (he n)))
    (integral_nonneg hp)
  have hae := (integral_eq_zero_iff_of_nonneg (fun u => hp u) hfi).mp hzero
  filter_upwards [hae] with u hu
  change (exp (-X u / 2) - exp (-Y u / 2))^2 = 0 at hu
  have heq : exp (-X u / 2) = exp (-Y u / 2) := sub_eq_zero.mp (sq_eq_zero_iff.mp hu)
  linarith [Real.exp_injective heq]

#print axioms root_gap
#print axioms gap_nonneg
#print axioms root_triangle
#print axioms integrated_gap
#print axioms far_gap_rigidity
end Paper2.Canonical
end
