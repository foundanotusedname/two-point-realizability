import Pilot.Paper1Tail.BarycentricKernel
import Pilot.Paper1Full.Resampling
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! A product of uniform locations, one for each bottom cell and color.
All identities allow arbitrary nonnegative measurable integrands. -/
open MeasureTheory Paper1Tail.Kernel
open scoped ENNReal
noncomputable section
namespace Paper1Tail.Planar
variable {Q : Type}

def cellLaw (A : Set Plane) : Measure Plane := (volume A)⁻¹ • volume.restrict A

theorem cell_prob {A : Set Plane} (h : 0 < volume.real A) : IsProbabilityMeasure (cellLaw A) := by
  obtain ⟨h₀,h₁⟩ := ENNReal.toReal_pos_iff.mp h
  constructor
  rw [cellLaw,Measure.smul_apply,Measure.restrict_apply_univ,smul_eq_mul,
    ENNReal.inv_mul_cancel h₀.ne' h₁.ne]

theorem cell_integral {A : Set Plane} (h : 0 < volume.real A) (f : Plane → ℝ≥0∞) :
    volume A * (∫⁻ x, f x ∂cellLaw A) = ∫⁻ x in A, f x := by
  obtain ⟨h₀,h₁⟩ := ENNReal.toReal_pos_iff.mp h
  rw [cellLaw,lintegral_smul_measure,smul_eq_mul,← mul_assoc,ENNReal.mul_inv_cancel h₀.ne' h₁.ne,one_mul]

abbrev Positions (Q : Type) := Fin 4 × Q → Plane

variable (A : Q → Set Plane) (h : ∀ q, 0 < volume.real (A q))

def locations : Measure (Positions Q) :=
  letI : ∀ k : Fin 4 × Q, IsProbabilityMeasure (cellLaw (A k.2)) := fun k => cell_prob (h k.2)
  Measure.infinitePi (fun k : Fin 4 × Q => cellLaw (A k.2))

instance locations_prob : IsProbabilityMeasure (locations A h) := by
  letI : ∀ k : Fin 4 × Q, IsProbabilityMeasure (cellLaw (A k.2)) := fun k => cell_prob (h k.2)
  unfold locations
  infer_instance

theorem location_law (c : Fin 4) (q : Q) :
    MeasurePreserving (fun z : Positions Q => z (c,q)) (locations A h) (cellLaw (A q)) := by
  letI : ∀ k : Fin 4 × Q, IsProbabilityMeasure (cellLaw (A k.2)) := fun k => cell_prob (h k.2)
  refine ⟨measurable_pi_apply (c,q),?_⟩
  ext D hD
  rw [Measure.map_apply (measurable_pi_apply (c,q)) hD]
  have he := Measure.infinitePi_pi (fun k : Fin 4 × Q => cellLaw (A k.2))
    (s:={(c,q)}) (t:=fun _ => D) (fun _ _ => hD)
  simpa [locations,Set.pi,Set.preimage] using he

theorem locations_integral (c : Fin 4) (q : Q) {f : Plane → ℝ≥0∞} (hf : Measurable f) :
    volume (A q) * (∫⁻ z, f (z (c,q)) ∂locations A h) = ∫⁻ x in A q, f x := by
  rw [← lintegral_map hf (show Measurable (fun z : Positions Q => z (c,q)) from measurable_pi_apply _),
    (location_law A h c q).map_eq,cell_integral (h q)]

theorem locations_mem [Countable Q] (hm : ∀ q, MeasurableSet (A q)) :
    ∀ᵐ z ∂locations A h, ∀ c q, z (c,q) ∈ A q := by
  simp only [ae_all_iff]
  intro c q
  apply (location_law A h c q).quasiMeasurePreserving.ae (p:=fun x => x ∈ A q)
  rw [ae_iff,cellLaw,Measure.smul_apply]
  have he : volume.restrict (A q) {x | x ∉ A q} = 0 := ae_iff.mp (ae_restrict_mem (μ:=volume) (hm q))
  rw [he,smul_zero]

#print axioms cell_prob
#print axioms cell_integral
#print axioms locations_prob
#print axioms location_law
#print axioms locations_integral
#print axioms locations_mem
end Paper1Tail.Planar
end
