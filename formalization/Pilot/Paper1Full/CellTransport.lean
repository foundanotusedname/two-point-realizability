import Pilot.Paper1Full.CellRound
import Pilot.Paper1Full.CellVariance

/-! Relative ranks on a finite group. Translating a cell preserves its
set of displacements and hence the order used for the random rounding. -/
open MeasureTheory Finset Paper1Phase.FluxReal
open Paper1Full.Resampling Paper1Full.CellRound Paper1Full.CellVariance
noncomputable section
namespace Paper1Full.CellTransport
local instance : IsProbabilityMeasure uniform := uniform_prob
variable {I D : Type} [Fintype I] [AddCommGroup I] [DecidableEq I]
  [Fintype D] [DecidableEq D]

def root (e : D → I) (p : I → D) (i : I) := i - e (p i)

def offsets (e : D → I) (p : I → D) (z : I) : Finset D :=
  univ.filter fun u => root e p (z + e u) = z

omit [Fintype I] [DecidableEq D] in
theorem offset_mem (e : D → I) (p : I → D) (i : I) :
    p i ∈ offsets e p (root e p i) := by
  simp [offsets,root]

def draw (φ : ℝ) (e : D → I) (p : I → D) (i : I) (u : ℝ) :=
  fill φ (offsets e p (root e p i)) (p i) u

def fluct (φ : ℝ) (e : D → I) (p : I → D) (i : I) (u : ℝ) :=
  CellRound.val (draw φ e p i u) - φ

omit [Fintype I] in
theorem draw_meas (φ : ℝ) (e : D → I) (p : I → D) (i : I) :
    Measurable (draw φ e p i) := fill_meas _ _ _

omit [Fintype I] in
theorem draw_expectation {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ 1) (e : D → I) (p : I → D) (i : I) :
    (∫ u, CellRound.val (draw φ e p i u) ∂uniform) = φ := fill_mean h0 h1 (offset_mem e p i)

omit [Fintype I] in
theorem draw_int (φ : ℝ) (e : D → I) (p : I → D) (i : I) :
    Integrable (fun u => CellRound.val (draw φ e p i u)) uniform := by
  refine (integrable_const (μ := uniform) (1:ℝ)).mono'
    ((measurable_of_finite CellRound.val).comp (draw_meas φ e p i)).aestronglyMeasurable
    (ae_of_all _ fun u => ?_)
  change ‖CellRound.val (draw φ e p i u)‖ ≤ 1
  cases draw φ e p i u <;> norm_num [CellRound.val]

theorem cell_total (φ : ℝ) (e : D → I) (he : Function.Injective e)
    (p : I → D) (z : I) (u : ℝ) :
    (∑ i ∈ univ.filter (fun i => root e p i = z), fluct φ e p i u) =
      total φ (offsets e p z) u - (offsets e p z).card * φ := by
  have hr : ∀ d ∈ offsets e p z, root e p (z+e d) = z := fun d h => (mem_filter.mp h).2
  have hp : ∀ d ∈ offsets e p z, p (z+e d) = d := by
    intro d h
    apply he
    have hh := hr d h
    unfold root at hh
    exact (add_left_cancel (sub_eq_iff_eq_add.mp hh)).symm
  rw [show total φ (offsets e p z) u - (offsets e p z).card * φ =
      ∑ d ∈ offsets e p z, (CellRound.val (fill φ (offsets e p z) d u) - φ) by
        simp [total,sum_sub_distrib]]
  symm
  refine sum_bij (fun d _ => z+e d) (fun d h => mem_filter.mpr ⟨mem_univ _,hr d h⟩) ?_ ?_ ?_
  · intro d _ d' _ h
    exact he (add_left_cancel h)
  · intro i hi
    have h := (mem_filter.mp hi).2
    refine ⟨p i,h ▸ offset_mem e p i,?_⟩
    change z + e (p i) = i
    rw [← h]
    exact sub_add_cancel i _
  · intro d hd
    simp only [fluct,draw,hr d hd,hp d hd]

theorem random_partition_bound {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (e : D → I) (he : Function.Injective e) (p : Ω → I → D)
    (hm : ∀ z, MeasurableSet {w | z ∈ univ.image (root e (p w))})
    (b : ℝ) (hb : ∀ z, ν.real {w | z ∈ univ.image (root e (p w))} ≤ b)
    {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ 1) :
    (∫ w, ∫ ω, (∑ i, fluct φ e (p w) i (ω (root e (p w) i)))^2 ∂iid uniform I ∂ν) ≤
      (Fintype.card I : ℝ) * b / 4 := by
  apply average_bound uniform ν (fun w => root e (p w)) hm b hb (fun w => fluct φ e (p w))
  · intro w i
    exact ((measurable_of_finite CellRound.val).comp (draw_meas φ e (p w) i)).sub measurable_const
  · intro w i
    exact (draw_int φ e (p w) i).sub (integrable_const _)
  · intro w i
    unfold fluct
    rw [integral_sub (draw_int φ e (p w) i) (integrable_const φ),draw_expectation h0 h1]
    simp
  · intro w z u
    rw [cell_total φ e he,total_eq h0 h1]
    generalize (↑(offsets e (p w) z).card : ℝ) * φ = a
    have hl := Int.floor_le a
    have hu := Int.lt_floor_add_one a
    rcases adjacent a u with h|h
    · rw [h,abs_le]
      constructor <;> linarith
    · rw [h,abs_le,Int.cast_add,Int.cast_one]
      constructor <;> linarith
  · intro w z
    simp_rw [cell_total φ e he]
    rw [total_second h0 h1]
    nlinarith [sq_nonneg (Int.fract ((offsets e (p w) z).card * φ) - 1/2)]

#print axioms offset_mem
#print axioms draw_meas
#print axioms draw_expectation
#print axioms draw_int
#print axioms cell_total
#print axioms random_partition_bound
end Paper1Full.CellTransport
end
