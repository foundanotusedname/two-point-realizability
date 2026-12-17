import Mathlib.Probability.Integration
import Mathlib.MeasureTheory.Measure.WithDensity

/-! Product density of an ordered list of independent locations. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace Paper2.Rare
variable {E : Type} [MeasurableSpace E] {μ ν : Measure E} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {n : ℕ}

theorem coord_eval (μ : Measure E) [IsProbabilityMeasure μ] (i : Fin n) :
    (Measure.pi (fun _ : Fin n => μ)).map (fun x => x i) = μ := by
  ext A ha
  let S := fun j => if j = i then A else (univ : Set E)
  have he : (fun x : Fin n → E => x i) ⁻¹' A = Set.pi univ S := by
    ext x
    rw [mem_preimage,mem_pi]
    constructor
    · intro h j _
      by_cases hj : j = i <;> simp [S,hj,h]
    · intro h
      simpa [S] using h i (mem_univ i)
  rw [Measure.map_apply (measurable_pi_apply i) ha,he,Measure.pi_pi,Finset.prod_eq_single i]
  · simp [S]
  · intro j _ hj
    simp [S,hj]
  · simp

theorem coord_indep (μ : Measure E) [IsProbabilityMeasure μ] (n : ℕ) :
    iIndepFun (fun i : Fin n => fun x : Fin n → E => x i) (Measure.pi (fun _ => μ)) := by
  apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (measurable_pi_apply i).aemeasurable)).mpr
  simp only [coord_eval]
  exact Measure.map_id

theorem location_ratio (n : ℕ) {f : E → ℝ≥0∞} (hf : Measurable f) (h : ν = μ.withDensity f) :
    Measure.pi (fun _ : Fin n => ν) = (Measure.pi (fun _ : Fin n => μ)).withDensity
      (fun x => ∏ i, f (x i)) := by
  apply Measure.pi_eq
  intro s hs
  have hu : MeasurableSet (Set.pi univ s) := .pi (to_countable _) (fun i _ => hs i)
  let F := fun (i : Fin n) (x : Fin n → E) => (s i).indicator f (x i)
  have hm (i : Fin n) : Measurable (F i) := (hf.indicator (hs i)).comp (measurable_pi_apply i)
  have hi : iIndepFun F (Measure.pi (fun _ => μ)) :=
    (coord_indep μ n).comp (fun i => (s i).indicator f) (fun i => hf.indicator (hs i))
  have he : (Set.pi univ s).indicator (fun x => ∏ i, f (x i)) = fun x => ∏ i, F i x := by
    funext x
    by_cases hx : x ∈ Set.pi univ s
    · rw [indicator_of_mem hx]
      exact Finset.prod_congr rfl fun i _ => (indicator_of_mem (hx i (mem_univ _)) f).symm
    · rw [indicator_of_not_mem hx]
      simp only [mem_pi,mem_univ,true_implies,not_forall] at hx
      obtain ⟨i,hi⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (show F i x = 0 from indicator_of_not_mem hi f)).symm
  rw [withDensity_apply _ hu,← lintegral_indicator hu,he,
    lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ F hi hm]
  apply Finset.prod_congr rfl
  intro i _
  unfold F
  rw [← lintegral_map (hf.indicator (hs i)) (measurable_pi_apply i),coord_eval,h,
    withDensity_apply _ (hs i),lintegral_indicator (hs i)]

#print axioms coord_eval
#print axioms coord_indep
#print axioms location_ratio
end Paper2.Rare
end
