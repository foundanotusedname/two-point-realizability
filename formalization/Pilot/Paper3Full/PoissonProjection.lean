import Pilot.Paper3Full.PoissonMarkedSum

/-! A measure on physical space obtained by retaining each proposal
exactly when its independent pass and all incoming edge tests succeed. -/
open MeasureTheory Paper3.PoissonSweep Paper3.PoissonSimple Paper3.PoissonPartition Set
open scoped ENNReal
noncomputable section
namespace Paper3.PoissonMarked
variable {E X : Type} [MeasurableSpace X]

def projected (π : E → X) (p : E → ℝ) (g : E → E → ℝ) (z : Sample E) : Measure X :=
  Measure.sum (fun s : Slot z.1 => kept p g z.1 s z.2 • Measure.dirac (π (point z.1 s)))

theorem projected_apply (π : E → X) (p : E → ℝ) (g : E → E → ℝ) (z : Sample E)
    {A : Set X} (hA : MeasurableSet A) :
    projected π p g z A = sum_one p g (fun a => A.indicator (fun _ => (1:ℝ≥0∞)) (π a)) z := by
  rw [projected,Measure.sum_apply _ hA]
  unfold sum_one
  apply tsum_congr
  intro s
  rw [Measure.smul_apply,Measure.dirac_apply' _ hA,smul_eq_mul,mul_comm]
  rfl

theorem projected_integral (π : E → X) (p : E → ℝ) (g : E → E → ℝ) (z : Sample E)
    {f : X → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ a, f a ∂projected π p g z) = sum_one p g (fun a => f (π a)) z := by
  rw [projected,lintegral_sum_measure]
  unfold sum_one
  apply tsum_congr
  intro s
  rw [lintegral_smul_measure,lintegral_dirac' _ hf,smul_eq_mul,mul_comm]

variable [MeasurableSpace E] [Nonempty E] {π : E → X} {p : E → ℝ} {g : E → E → ℝ}

theorem projected_meas (hπ : Measurable π) (hp : Measurable p)
    (hg : Measurable (Function.uncurry g)) {A : Set X} (hA : MeasurableSet A) :
    Measurable (fun z => projected π p g z A) := by
  simp_rw [projected_apply π p g _ hA]
  exact sum_one_meas hp hg ((measurable_const.indicator hA).comp hπ)

omit [MeasurableSpace E] [Nonempty E] in
theorem projected_singleton [MeasurableSingletonClass X] (z : Sample E)
    (hinj : Function.Injective (fun s : Slot z.1 => π (point z.1 s))) (a : X) :
    projected π p g z {a} = 0 ∨ projected π p g z {a} = 1 := by
  classical
  rw [projected_apply π p g z (measurableSet_singleton a)]
  unfold sum_one
  by_cases h : ∃ s : Slot z.1, π (point z.1 s) = a
  · obtain ⟨s,rfl⟩ := h
    rw [tsum_eq_single s]
    · by_cases ht : test p g z.1 s z.2 <;> simp [kept,Set.indicator_apply,ht]
    · intro t ht
      have hn : π (point z.1 t) ≠ π (point z.1 s) := fun e => ht (hinj e)
      simp [hn]
  · left
    push_neg at h
    have hz (s : Slot z.1) : ({a} : Set X).indicator (fun _ => (1:ℝ≥0∞)) (π (point z.1 s)) *
        kept p g z.1 s z.2 = 0 := by
      rw [Set.indicator_of_not_mem (show π (point z.1 s) ∉ ({a} : Set X) from h s),zero_mul]
    simp_rw [hz]
    simp

#print axioms projected_apply
#print axioms projected_integral
#print axioms projected_meas
#print axioms projected_singleton
end Paper3.PoissonMarked
end
