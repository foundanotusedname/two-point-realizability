import Pilot.Paper1Closure.Nonempty
import Pilot.Paper1Closure.EventBound
import Pilot.Paper1Closure.ConditionalEquality

/-! Assemble the actual iid process and the explicit approximation estimate. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1.Boxes Paper1.Boxes.Greedy
open Paper1.Boxes.OldGroups Paper1.Closure.Voronoi Paper1.Closure.Tiling Paper1.Closure.Flow
open scoped Classical
noncomputable section
namespace Paper1.Closure.Refined
variable {d n r : ℕ} {φ η : ℝ} {C : Grid d → ℝ} {μ : Measure (Field d)}
local instance realEstimateValueSpace (N : ℕ) : MeasurableSpace (Finset (Fin N)) := AllMarks.valueSpace N
local instance realEstimateSiteSpace (d n : ℕ) : MeasurableSpace (Finset (Site d n)) := ⊤
local instance realEstimateSiteSingle (d n : ℕ) : MeasurableSingletonClass (Finset (Site d n)) := ⟨fun _ => trivial⟩
set_option maxHeartbeats 3200000
set_option maxRecDepth 5000

theorem integrated_rows [NeZero n] (μ : Measure (Field d)) (hp : 0 < φ) (hq : φ < 1)
    (hd : 2 ≤ d) (hn : 0 < n)
    (hc : ∀ᵐ w ∂tapeLaw d, ∀ x, FlowInput.feasible φ (piece (min φ (1-φ)) n r w x)) :
    (∀ y, Integrable (fun w => conditionalRow μ φ hn r w y) (tapeLaw d)) ∧
    ∀ y, average (conditionalRow μ φ hn r) y = retained μ φ hn r y +
      average (crossRow φ n r) y + average (spillRow φ n r) y := by
  obtain ⟨hX,hR,_⟩ := decomposition hd hp hq hn hc
  let F := insideScore μ φ hn r
  have hi (y) : Integrable (fun w => F w y) (tapeLaw d) :=
    (Mixed.score_integral (ρ:=tapeLaw d) (byPosition y (correctedMoment (n:=n) μ (FlowInput.cubeLaw φ d n) φ))
      (atSite_meas (min φ (1-φ)) hn r 0)).1
  have he (y : Grid d) : (fun w => conditionalRow μ φ hn r w y) =ᵐ[tapeLaw d]
      fun w => F w y + crossRow φ n r w y + spillRow φ n r w y := by
    filter_upwards [cell_local d r] with w hw
    exact split_row μ φ hn (fun x => (hw x).1) y
  refine ⟨fun y => (((hi y).add (hX y)).add (hR y)).congr (he y).symm,?_⟩
  intro y
  unfold average
  refine (integral_congr_ae (he y)).trans ?_
  refine (integral_add ((hi y).add (hX y)) (hR y)).trans ?_
  exact congrArg (fun t : ℝ => t + ∫ w, spillRow φ n r w y ∂tapeLaw d)
    (integral_add (hi y) (hX y))

theorem real_estimate (hd : 2 ≤ d) (hp : 0 < φ) (hq : φ < 1) (h : Hyperuniform φ C)
    (hscale : 8/min φ (1-φ) ≤ (n:ℝ)) (hη : 0 < η) :
    ∃ D : Grid d → ℝ, FinitaryCovariance φ D ∧ (∑' y, |D y-C y|) ≤ error φ C n η := by
  obtain ⟨hc,hz,ν,hν⟩ := h
  letI := hν.1
  let α := min φ (1-φ)
  have ha : 0 < α := lt_min hp (sub_pos.mpr hq)
  have hn : 0 < n := by
    have hn' : 0 < (n:ℝ) := lt_of_lt_of_le (by change 0 < 8/α; positivity) hscale
    exact_mod_cast hn'
  haveI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨r,hr,hpce⟩ := refined_parameters hd hp hq hη hscale
  have hcap : ∀ᵐ w ∂tapeLaw d, ∀ x, FlowInput.feasible φ (piece α n r w x) := by
    filter_upwards [hpce] with w hw
    exact fun x => (hw.2.2.2.1 x).2
  obtain ⟨hi,he⟩ := integrated_rows ν hp hq hd hn hcap
  have hzero : ∀ᵐ w ∂tapeLaw d, (∑' y, conditionalRow ν φ hn r w y) = 0 := by
    filter_upwards [hpce,cell_local d r] with w hw hv
    exact conditionalRow_sum ν hd hp hq hn hscale (fun x => (hv x).1) (hw.2.2.2.1 0).1
  have hD := finite_row_zero hi (row_support ν φ hn r) hzero
  refine ⟨average (conditionalRow ν φ hn r),?_,?_⟩
  · exact finitary_of_readable hD.1 hD.2 (output_read ν hd φ α hn r 0)
      (actual_mean ν hd hn hcap 0) (actual_kernel ν hd hp hq hn hscale hcap)
  · obtain ⟨_,_,hsx,hsr,hx,hR⟩ := decomposition hd hp hq hn hcap
    simp_rw [he]
    exact unconditional_error hd hp hq hn hscale hν hc hz _ _ hsx hsr hr hx hR

#print axioms integrated_rows
#print axioms real_estimate
end Paper1.Closure.Refined
end
