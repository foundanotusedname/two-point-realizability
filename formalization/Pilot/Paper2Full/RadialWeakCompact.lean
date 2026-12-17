import Pilot.Paper1Closure.WeakLimit
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! Sequential extraction of laws on a compact second-countable space.
The positive functional is already represented by a probability law before
passing to a countable dense family of real continuous observables. -/
open MeasureTheory Filter Topology TopologicalSpace
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 1800000
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X]

omit [T2Space X] in
theorem mean_contraction (P : Measure X) [IsProbabilityMeasure P] (f g : C(X, ℝ)) :
    dist (∫ x, f x ∂P) (∫ x, g x ∂P) ≤ dist f g := by
  have hi (u : C(X, ℝ)) : Integrable u P :=
    u.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [dist_eq_norm, ← integral_sub (hi f) (hi g), dist_eq_norm]
  have h (x : X) : ‖f x - g x‖ ≤ ‖f - g‖ := (f - g).norm_coe_le_norm x
  simpa only [measureReal_def, measure_univ, ENNReal.toReal_one, mul_one] using
    norm_integral_le_of_norm_le_const (μ:=P) (f:=fun x => f x - g x) (Eventually.of_forall h)

theorem compact_law_subsequence [SecondCountableTopology X] (P : ℕ → Measure X)
    [∀ n, IsProbabilityMeasure (P n)] :
    ∃ (Q : Measure X) (ψ : ℕ → ℕ), IsProbabilityMeasure Q ∧ StrictMono ψ ∧
      ∀ f : X → ℝ, Continuous f → Tendsto (fun n => ∫ x, f x ∂P (ψ n)) atTop
        (𝓝 (∫ x, f x ∂Q)) := by
  let u : Ultrafilter ℕ := Ultrafilter.of atTop
  have hu : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨Q,hQ,hlim⟩ := Paper1.Closure.compact_probability_limit u P
  haveI : IsProbabilityMeasure Q := hQ
  obtain ⟨g,hg⟩ := TopologicalSpace.exists_dense_seq C(X, ℝ)
  let v (R : Measure X) (j : ℕ) := ∫ x, (g j) x ∂(R)
  have htop : Tendsto (v ∘ P) (u : Filter ℕ) (𝓝 (v Q)) :=
    tendsto_pi_nhds.mpr fun j => hlim (g j) (g j).continuous
  have hcl : MapClusterPt (v Q) atTop (v ∘ P) := by
    exact Filter.NeBot.mono (map_neBot (m:=v ∘ P) (f:=(u : Filter ℕ)))
      (le_inf htop (Filter.map_mono hu))
  obtain ⟨ψ,hψ,ht⟩ := FirstCountableTopology.tendsto_subseq hcl
  refine ⟨Q,ψ,hQ,hψ,?_⟩
  intro f hf
  let F : C(X,ℝ) := ⟨f,hf⟩
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨j,hj⟩ := hg.exists_dist_lt F (show 0 < ε/3 by linarith)
  have hmid : Tendsto (fun n => v (P (ψ n)) j) atTop (𝓝 (v Q j)) :=
    tendsto_pi_nhds.mp ht j
  filter_upwards [Metric.tendsto_nhds.mp hmid (ε/3) (by linarith)] with n hn
  have ha : dist (∫ x, f x ∂P (ψ n)) (v (P (ψ n)) j) < ε/3 :=
    lt_of_le_of_lt (mean_contraction (P (ψ n)) F (g j)) hj
  have hb : dist (v Q j) (∫ x, f x ∂Q) < ε/3 := by
    rw [dist_comm]
    exact lt_of_le_of_lt (mean_contraction Q F (g j)) hj
  exact lt_of_le_of_lt (dist_triangle4 _ (v (P (ψ n)) j) (v Q j) _) (by linarith)

#print axioms mean_contraction
#print axioms compact_law_subsequence
end Paper2.Selection
end
