import Pilot.Paper1Full.Resampling

/-! Two independent fields on an infinite lattice can be supplied as a single
field of paired iid marks. Restrict first to an arbitrary finite coordinate set. -/
open MeasureTheory Finset Paper1Full.Resampling
open scoped Classical
noncomputable section
namespace Paper1.Boxes.Layers
variable {A B I : Type} [MeasurableSpace A] [MeasurableSpace B]
  (μ : Measure A) (ν : Measure B) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

def join (p : (I → A) × (I → B)) (x : I) := (p.1 x,p.2 x)

theorem join_meas : Measurable (join (I:=I) (A:=A) (B:=B)) :=
  measurable_pi_lambda _ fun i => ((measurable_pi_apply i).comp measurable_fst).prodMk
    ((measurable_pi_apply i).comp measurable_snd)

theorem restricted (s : Finset I) :
    MeasurePreserving (fun p : (I → A) × (I → B) => s.restrict (join p))
      ((iid μ I).prod (iid ν I)) (Measure.pi fun _ : s => μ.prod ν) := by
  have hm : MeasurePreserving (s.restrict (π:=fun _ => A)) (iid μ I)
      (Measure.pi fun _ : s => μ) :=
    ⟨measurable_restrict s,Measure.infinitePi_map_restrict _⟩
  have hn : MeasurePreserving (s.restrict (π:=fun _ => B)) (iid ν I)
      (Measure.pi fun _ : s => ν) :=
    ⟨measurable_restrict s,Measure.infinitePi_map_restrict _⟩
  exact (MeasurePreserving.symm (MeasurableEquiv.arrowProdEquivProdArrow A B s)
    (measurePreserving_arrowProdEquivProdArrow A B s (fun _ => μ) (fun _ => ν))).comp
    (hm.prod hn)

theorem join_law (I : Type) : MeasurePreserving join ((iid μ I).prod (iid ν I))
    (iid (μ.prod ν) I) := by
  refine ⟨join_meas,?_⟩
  refine ((Measure.isProjectiveLimit_infinitePi (fun _ : I => μ.prod ν)).unique ?_).symm
  intro s
  rw [Measure.map_map (measurable_restrict s) join_meas]
  exact (restricted μ ν s).map_eq

theorem integrate (F : (I → A × B) → ℝ) (hF : Measurable F)
    (hi : Integrable F (iid (μ.prod ν) I)) :
    (∫ w, F w ∂iid (μ.prod ν) I) = ∫ x, ∫ y, F (join (x,y)) ∂iid ν I ∂iid μ I := by
  have hp := join_law μ ν I
  have h := integral_map (μ:=(iid μ I).prod (iid ν I)) hp.measurable.aemeasurable
    hF.aestronglyMeasurable
  rw [hp.map_eq] at h
  exact h.trans (integral_prod _ ((hp.integrable_comp hF.aestronglyMeasurable).mpr hi))

#print axioms join
#print axioms join_meas
#print axioms restricted
#print axioms join_law
#print axioms integrate
end Paper1.Boxes.Layers
end
