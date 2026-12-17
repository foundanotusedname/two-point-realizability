import Pilot.Paper3Full.PoissonWindow
import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-! A finite-window Poisson sample, including its random number of locations.
The disjoint union retains the order for adding independent marks later. -/
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
namespace Paper3.PoissonSample

abbrev Batch (E : Type) := Σ n : ℕ, Fin n → E
variable {E : Type} [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ]

theorem include_meas (n : ℕ) : Measurable (fun x : Fin n → E => (⟨n,x⟩ : Batch E)) := by
  rw [measurable_iff_le_map]
  exact iInf_le (fun k : ℕ => MeasurableSpace.map (fun x : Fin k → E => (⟨k,x⟩ : Batch E)) inferInstance) n

def law (r : ℝ≥0) : Measure (Batch E) :=
  Measure.sum fun n : ℕ => (poissonPMF r n) •
    (Measure.pi (fun _ : Fin n => μ)).map (Sigma.mk n)

omit [IsProbabilityMeasure μ] in
theorem apply_law (r : ℝ≥0) {A : Set (Batch E)} (hA : MeasurableSet A) :
    law μ r A = ∑' n : ℕ, poissonPMF r n *
      Measure.pi (fun _ : Fin n => μ) ((fun x : Fin n → E => (⟨n,x⟩ : Batch E)) ⁻¹' A) := by
  rw [law,Measure.sum_apply _ hA]
  apply tsum_congr
  intro n
  rw [Measure.smul_apply,Measure.map_apply (include_meas (E:=E) n) hA]
  rfl

instance law_prob (r : ℝ≥0) : IsProbabilityMeasure (law μ r) := by
  constructor
  rw [apply_law μ r MeasurableSet.univ]
  simp only [Set.preimage_univ,measure_univ,mul_one]
  exact (poissonPMF r).tsum_coe

omit [IsProbabilityMeasure μ] in
theorem integrate (r : ℝ≥0) {f : Batch E → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, f z ∂law μ r) = ∑' n : ℕ, poissonPMF r n *
      ∫⁻ x : Fin n → E, f ⟨n,x⟩ ∂Measure.pi (fun _ => μ) := by
  rw [law,lintegral_sum_measure]
  apply tsum_congr
  intro n
  rw [lintegral_smul_measure,lintegral_map hf (include_meas (E:=E) n)]
  rfl

theorem size_law (r : ℝ≥0) : (law μ r).map Sigma.fst = poissonMeasure r := by
  have hm : Measurable (fun p : Batch E => p.1) := by
    rw [measurable_iff_comap_le]
    apply le_iInf
    intro n
    rw [← measurable_iff_le_map, measurable_iff_comap_le, MeasurableSpace.comap_comp]
    exact (measurable_const (a:=n)).comap_le
  ext A hA
  rw [Measure.map_apply hm hA,apply_law μ r (hm hA)]
  unfold poissonMeasure
  rw [PMF.toMeasure_apply _ A hA]
  apply tsum_congr
  intro n
  by_cases hn : n ∈ A
  · have he : (fun x : Fin n → E => (⟨n,x⟩ : Batch E)) ⁻¹' (Sigma.fst ⁻¹' A : Set (Batch E)) = Set.univ := by
      ext x
      simp [hn]
    simp [he,hn]
  · have he : (fun x : Fin n → E => (⟨n,x⟩ : Batch E)) ⁻¹' (Sigma.fst ⁻¹' A : Set (Batch E)) = ∅ := by
      ext x
      simp [hn]
    simp [he,hn]

#print axioms include_meas
#print axioms apply_law
#print axioms law_prob
#print axioms integrate
#print axioms size_law
end Paper3.PoissonSample
end
