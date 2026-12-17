import Pilot.Paper3Full.PoissonMarkLaw
import Pilot.Paper3Full.PoissonSlotSum

/-! Conditional expectations, first for one proposal and then for an
ordered pair of different proposals. All weights may have infinite mass. -/
open MeasureTheory Paper3.PoissonSweep Paper3.PoissonSimple Paper3.PoissonSlotSum Set
open scoped ENNReal
noncomputable section
namespace Paper3.PoissonMarked
variable {E : Type} {p : E → ℝ} {g : E → E → ℝ}

theorem average_one (hp : ∀ x, p x ∈ Icc 0 1) (hg : ∀ a x, g a x ∈ Icc 0 1)
    (w : E → ℝ≥0∞) (ω : Table E) :
    (∫⁻ u, sum_one p g w (ω,u) ∂marks) = sweep (fun a _ =>
      (w a * ENNReal.ofReal (p a)) * ENNReal.ofReal (tableProduct (g a) ω)) ω := by
  change (∫⁻ u, ∑' s : Slot ω, w (point ω s) * kept p g ω s u ∂marks) = _
  have hm (s : Slot ω) : Measurable (fun u => w (point ω s) * kept p g ω s u) :=
    measurable_const.mul (kept_meas ω s)
  rw [lintegral_tsum (fun s => (hm s).aemeasurable),
    sweep_eq_tsum]
  apply tsum_congr
  intro s
  rw [lintegral_const_mul _ (kept_meas ω s),test_single hp hg,mul_assoc]

theorem average_two (hp : ∀ x, p x ∈ Icc 0 1) (hg : ∀ a x, g a x ∈ Icc 0 1)
    (w : E → E → ℝ≥0∞) (ω : Table E) :
    (∫⁻ u, sum_two p g w (ω,u) ∂marks) = sweep (fun a => sweep (fun b _ =>
      (w a b * ENNReal.ofReal (p a * p b)) * ENNReal.ofReal
        (tableProduct (g a) ω * tableProduct (g b) ω))) ω := by
  let F (s t : Slot ω) (u : Marks) : ℝ≥0∞ := if key s = key t then 0 else
    w (point ω s) (point ω t) * (kept p g ω s u * kept p g ω t u)
  have hm (s t : Slot ω) : Measurable (F s t) := by
    by_cases h : key s = key t
    · simp only [F,if_pos h]; exact measurable_const
    simp only [F,if_neg h]
    exact measurable_const.mul ((kept_meas ω s).mul (kept_meas ω t))
  change (∫⁻ u, ∑' s, ∑' t, F s t u ∂marks) = _
  rw [lintegral_tsum (fun s => (Measurable.ennreal_tsum (hm s)).aemeasurable),sweep_two_eq_tsum]
  apply tsum_congr
  intro s
  rw [lintegral_tsum (fun t => (hm s t).aemeasurable)]
  apply tsum_congr
  intro t
  by_cases h : s = t
  · subst t; simp [F]
  have hk : key s ≠ key t := fun e => h (key_inj ω e)
  simp only [F,if_neg hk,if_neg h]
  rw [lintegral_const_mul _ ((kept_meas ω s).mul (kept_meas ω t)),test_pair hp hg ω s t hk,mul_assoc]

#print axioms average_one
#print axioms average_two
end Paper3.PoissonMarked
end
