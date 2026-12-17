import Pilot.Paper2Full.WindowEntropy

/-! A nonnegative continuous compactly supported test function on whose
support the prescribed pair correlation stays uniformly above one. -/
open MeasureTheory Set Filter Paper3.PoissonMarked Paper2.PairProcess
open scoped Topology
noncomputable section
namespace Paper2.Rare
variable {d : ℕ} {k : Space d → ℝ} {α : ℝ}

theorem excess_test (ha : 0 < α) (hs : Continuous k) (hc : HasCompactSupport k)
    (hm : (∫ x, k x) = 1) :
    ∃ (f : Space d → ℝ) (c : ℝ), Continuous f ∧ HasCompactSupport f ∧ (∀ x, 0 ≤ f x) ∧
      0 < (∫ x, f x) ∧ 1 < c ∧ ∀ x y, f x ≠ 0 → f y ≠ 0 → c ≤ 1+α*targetKernel k (x-y) := by
  let b := targetKernel k 0 / 2
  have hb : 0 < b := half_pos (kernel_origin hs hc hm)
  have hn : {u | b < targetKernel k u} ∈ 𝓝 (0 : Space d) :=
    (targetKernel_continuous hs hc).continuousAt.preimage_mem_nhds
      (lt_mem_nhds (half_lt_self (kernel_origin hs hc hm)))
  obtain ⟨r,hr,hrb⟩ := Metric.mem_nhds_iff.mp hn
  let f := fun x : Space d => max (r/2 - ‖x‖) 0
  have hf : Continuous f := (continuous_const.sub continuous_norm).max continuous_const
  have hp : ∀ x, 0 ≤ f x := fun _ => le_max_right _ _
  have hu (x) (hx : f x ≠ 0) : ‖x‖ < r/2 := by
    by_contra! h
    exact hx (max_eq_right (sub_nonpos.mpr h))
  have hcomp : HasCompactSupport f := by
    change IsCompact (closure (Function.support f))
    apply (isCompact_closedBall (0 : Space d) (r/2)).of_isClosed_subset isClosed_closure
    apply closure_minimal _ Metric.isClosed_closedBall
    intro x hx
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (hu x hx).le
  refine ⟨f,1+α*b,hf,hcomp,hp,?_,lt_add_of_pos_right _ (mul_pos ha hb),?_⟩
  · have hz : 0 < f 0 := by simpa [f] using (half_pos hr)
    rw [integral_pos_iff_support_of_nonneg hp (hf.integrable_of_hasCompactSupport hcomp)]
    have hzero : IsClosed {x | f x = 0} := isClosed_eq hf continuous_const
    have hopen : IsOpen (Function.support f) := hzero.isOpen_compl
    exact hopen.measure_pos volume ⟨0,hz.ne'⟩
  intro x y hx hy
  have hxy : x-y ∈ Metric.ball (0 : Space d) r := by
    rw [Metric.mem_ball,dist_zero_right]
    linarith [norm_sub_le x y,hu x hx,hu y hy]
  exact add_le_add_left (mul_le_mul_of_nonneg_left
    (show b < targetKernel k (x-y) from hrb hxy).le ha.le) _

#print axioms excess_test
end Paper2.Rare
end
