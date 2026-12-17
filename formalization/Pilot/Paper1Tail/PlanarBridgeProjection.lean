import Pilot.Paper1Tail.PlanarSlots

/-! Restricting an iid field to an arbitrary injection preserves its law.
We apply this twice, keeping the two independent uniforms separate. -/
open MeasureTheory ProbabilityTheory Finset Paper1Phase.FluxReal Paper1Full.Resampling
noncomputable section
namespace Paper1Tail.Planar.Bridge
attribute [local instance] Paper1Phase.FluxReal.uniform_prob
variable {I K : Type} (e : I ↪ K)
set_option maxHeartbeats 1300000

def project (u : K → ℝ) : I → ℝ := fun n => u (e n)

theorem project_law : MeasurePreserving (project e) (iid uniform K) (iid uniform I) := by
  have hh := (independent_labels uniform K).precomp e.injective
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hh
  have hm : Measurable (project e) := measurable_pi_lambda _ fun n => measurable_pi_apply (e n)
  refine ⟨hm,Measure.eq_infinitePi _ (fun s t ht => ?_)⟩
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet ht)]
  have he : project e ⁻¹' Set.pi (↑s) t = ⋂ i ∈ s, (fun u : K → ℝ => u (e i)) ⁻¹' t i := by
    ext u
    simp [Set.mem_pi,project]
  rw [he]
  refine (hh s (sets:=t) ht).trans (prod_congr rfl (fun i hi => ?_))
  change (iid uniform K) ((fun u : K → ℝ => u (e i)) ⁻¹' t i) = uniform (t i)
  rw [← Measure.map_apply (measurable_pi_apply (e i)) (ht i hi),eval_law]

theorem project_integral {f : (I → ℝ) → ℝ} (hf : Measurable f) :
    (∫ u, f (project e u) ∂iid uniform K) = ∫ u, f u ∂iid uniform I := by
  have h := project_law e
  exact (integral_map h.measurable.aemeasurable hf.aestronglyMeasurable).symm.trans
    (congrArg (fun μ => ∫ u, f u ∂μ) h.map_eq)

theorem project_pair {f : ((I → ℝ) × (I → ℝ)) → ℝ} (hf : Measurable f) :
    (∫ ω, ∫ u, f (project e ω,project e u) ∂iid uniform K ∂iid uniform K) =
      ∫ ω, ∫ u, f (ω,u) ∂iid uniform I ∂iid uniform I := by
  have h (ω : K → ℝ) := project_integral e
    (f:=fun u => f (project e ω,u)) (hf.comp (measurable_const.prodMk measurable_id))
  simp_rw [h]
  exact project_integral e (f:=fun ω => ∫ u, f (ω,u) ∂iid uniform I)
    (hf.stronglyMeasurable.integral_prod_right' (ν:=iid uniform I)).measurable

#print axioms project
#print axioms project_law
#print axioms project_integral
#print axioms project_pair
end Paper1Tail.Planar.Bridge
end
