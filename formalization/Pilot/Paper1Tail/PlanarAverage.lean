import Pilot.Paper1Tail.PlanarSpinIntegral
import Pilot.Paper1Tail.PlanarMeasurable

/-! Rotation invariance of the actual normalized triangle law permits the
extra angular integration, also for discontinuous bounded tests. -/
open MeasureTheory Metric Set Paper1Tail.Kernel
noncomputable section
namespace Paper1Tail.Planar
variable {ε S M : ℝ} {f : Plane → ℝ}

theorem triangles_good (he : 0 < ε) (ht : closedBall equilateral ε ⊆ {u | Good u}) :
    ∀ᵐ u ∂triangles ε, Good u := by
  apply Measure.ae_smul_measure
  filter_upwards [ae_restrict_mem (tube_open ε).measurableSet] with u hu
  exact tube_good he ht hu

theorem test_turn {R : Orth} (hr : Rotation R) {u : Triangle} (hu : Good u) (f : Plane → ℝ) (S : ℝ) :
    (template (turn R u)).test S f = (template u).test S (fun z => f (R z)) := by
  have hv := rotation_good hr hu
  have hq (i : Idx) : (template (turn R u)).q i = (template u).q i := by
    cases i using Fin.cases with
    | zero => rw [Template.center,Template.center]
    | succ i => simp [template,hu,hv,templateOf,rotation_bary hr]
  have hx (i : Idx) : (template (turn R u)).u i = R ((template u).u i) := by
    cases i using Fin.cases with
    | zero => rw [Template.origin,Template.origin,map_zero]
    | succ i => simp [template,hu,hv,templateOf]; rfl
  simp only [Template.test,hq,hx,map_sub,map_smul]

theorem action_rotate (he : 0 < ε) (ht : closedBall equilateral ε ⊆ {u | Good u})
    (S : ℝ) (hf : Measurable f) {R : Orth} (hr : Rotation R) :
    action ε S (fun z => f (R z)) = action ε S f := by
  have hm : Measurable fun u => (template u).test S f :=
    test_meas measurable_id (f:=fun _ => f) (hf.comp measurable_snd) S
  have hp := triangles_preserving he hr
  have h := integral_map (μ:=triangles ε) hp.measurable.aemeasurable hm.aestronglyMeasurable
  rw [hp.map_eq] at h
  refine Eq.trans ?_ h.symm
  apply integral_congr_ae
  filter_upwards [triangles_good he ht] with u hu
  exact (test_turn hr hu f S).symm

theorem action_circular (he : 0 < ε) (ht : closedBall equilateral ε ⊆ {u | Good u})
    (hs : 0 < S) (hf : Measurable f) (hb : ∀ z, |f z| ≤ M) :
    action ε S f = action ε S (fun z => circular f ‖z‖) := by
  letI := triangles_prob he ht
  let F (a : Circle) (u : Triangle) := (template u).test S (fun z => f (spin a z))
  have hm : Measurable (Function.uncurry F) := by
    refine test_meas (u:=fun p : Circle × Triangle => p.2) measurable_snd
      (f:=fun p z => f (spin p.1 z)) ?_ S
    have h₀ : Continuous (fun p : (Circle × Triangle) × Plane => (p.1.1,p.2)) :=
      (continuous_fst.comp continuous_fst).prodMk continuous_snd
    have h₁ := hf.comp (spin_continuous.comp h₀).measurable
    simpa only [Function.uncurry,Function.comp_def] using h₁
  have hi : Integrable (Function.uncurry F) (directions.prod (triangles ε)) := by
    refine (integrable_const (2*M/S^2)).mono' hm.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun p => ?_
    rw [Real.norm_eq_abs]
    exact test_bound hs (template p.2) (f:=fun z => f (spin p.1 z)) (fun _ => hb _)
  calc
    action ε S f = ∫ a, ∫ u, F a u ∂triangles ε ∂directions := by
      have heq (a : Circle) : (∫ u, F a u ∂triangles ε) = action ε S f :=
        action_rotate he ht S hf (spin_rotation a)
      simp_rw [heq]
      rw [integral_const,measureReal_univ_eq_one,one_smul]
    _ = ∫ u, ∫ a, F a u ∂directions ∂triangles ε := integral_integral_swap hi
    _ = _ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun u => test_spin hs hf hb (template u)

#print axioms triangles_good
#print axioms test_turn
#print axioms action_rotate
#print axioms action_circular
end Paper1Tail.Planar
end
