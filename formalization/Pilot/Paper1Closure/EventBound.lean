import Pilot.Paper1Closure.EventRows
import Pilot.Paper1Closure.IntegralRows

/-! Integrability and absolute-sum control for the two event contributions. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1.Boxes Paper1.Boxes.Greedy
open Paper1.Boxes.OldGroups Paper1.Closure.Voronoi Paper1.Closure.Tiling Paper1.Closure.Flow
open scoped Classical
noncomputable section
namespace Paper1.Closure.Refined
variable {d n r : ℕ} {φ : ℝ}

def average (f : Tape d → Grid d → ℝ) (h : Grid d) := ∫ w, f w h ∂tapeLaw d

theorem event_estimate {B : ℝ} (hB : 0 ≤ B) {E : Set (Tape d)} (hE : MeasurableSet E)
    {D : Finset (Grid d)} {f : Tape d → Grid d → ℝ} (hm : ∀ h, Measurable (fun w => f w h))
    (hs : ∀ᵐ w ∂tapeLaw d, ∀ y, y ∉ D → f w y = 0)
    (hb : ∀ᵐ w ∂tapeLaw d, (∑' y, |f w y|) = E.indicator (fun _ => B) w) :
    (∀ y, Integrable (fun w => f w y) (tapeLaw d)) ∧ Summable (average f) ∧
    (∑' y, |average f y|) ≤ (tapeLaw d).real E * B := by
  have hi (y) : Integrable (fun w => f w y) (tapeLaw d) := by
    apply (integrable_const B).mono' (hm y).aestronglyMeasurable
    filter_upwards [hs,hb] with w hw h
    rw [Real.norm_eq_abs]
    by_cases hy : y ∈ D
    · rw [tsum_eq_sum (s:=D) (fun z hz => by rw [hw z hz,abs_zero])] at h
      refine (single_le_sum (f:=fun z => |f w z|) (fun _ _ => abs_nonneg _) hy).trans (h.le.trans ?_)
      by_cases he : w ∈ E <;> simp [Set.indicator,he,hB]
    · rw [hw y hy,abs_zero]
      exact hB
  exact ⟨hi,finite_row_norm hi hs hE (hb.mono fun _ h => h.le)⟩

theorem decomposition (hd : 2 ≤ d) (hp : 0 < φ) (hq : φ < 1) (hn : 0 < n)
    (hc : ∀ᵐ w ∂tapeLaw d, ∀ x, FlowInput.feasible φ (piece (min φ (1-φ)) n r w x)) :
    (∀ y, Integrable (fun w : Tape d => crossRow φ n r w y) (tapeLaw d)) ∧
    (∀ y, Integrable (fun w : Tape d => spillRow φ n r w y) (tapeLaw d)) ∧
    Summable (average (d:=d) (crossRow φ n r)) ∧ Summable (average (d:=d) (spillRow φ n r)) ∧
    (∑' y, |average (d:=d) (crossRow φ n r) y|) ≤ 1/(3*(n:ℝ)) ∧
    (∑' y, |average (d:=d) (spillRow φ n r) y|) ≤ (tapeLaw d).real (bad φ d n r)*(2*(φ*(1-φ))) := by
  have hs : ∀ᵐ w ∂tapeLaw d, ∀ y, y ∉ windowSet d n r →
      crossRow φ n r w y = 0 ∧ spillRow φ n r w y = 0 := by
    filter_upwards [cell_local d r] with w hw
    exact event_support hn φ (fun z => (hw z).1)
  have he := ((cell_local d r).and hc).mono (fun w hw =>
    event_norm hd hp hq hn (fun x => (hw.1 x).1) (hw.2 0))
  have hB : 0 ≤ 1/(3*(n:ℝ)) := by positivity
  obtain ⟨hxi,hxs,hxb⟩ := event_estimate hB (bad_meas φ d n r).compl (cross_meas φ n r)
    (hs.mono (fun _ h y hy => (h y hy).1)) (he.mono (fun _ h => h.1))
  have hv := mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (mul_nonneg hp.le (sub_nonneg.mpr hq.le))
  obtain ⟨hri,hrs,hrb⟩ := event_estimate hv (bad_meas φ d n r) (spill_measurable φ n r)
    (hs.mono (fun _ h y hy => (h y hy).2)) (he.mono (fun _ h => h.2))
  have ht : (tapeLaw d).real (bad φ d n r)ᶜ ≤ 1 := le_trans (measureReal_mono (Set.subset_univ _))
    (measureReal_univ_eq_one (μ:=tapeLaw d)).le
  exact ⟨hxi,hri,hxs,hrs,hxb.trans (mul_le_of_le_one_left hB ht),hrb⟩

#print axioms average
#print axioms event_estimate
#print axioms decomposition
end Paper1.Closure.Refined
end
