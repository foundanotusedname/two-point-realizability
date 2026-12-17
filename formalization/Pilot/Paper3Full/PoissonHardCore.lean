import Pilot.Paper3Full.PoissonLocal

/-! The closed hard core holds simultaneously for all atoms in a realization. -/
open MeasureTheory Paper3.PoissonSweep Paper3.PoissonSimple Paper3.PoissonPartition
open Paper3.PoissonExponent Paper3.PoissonTime Set Filter
open scoped ENNReal
noncomputable section
namespace Paper3.PoissonMarked
attribute [local instance] PoissonEdges.law_prob
variable {d : ℕ} {p : ℝ → ℝ} {b : Space d → ℝ}

theorem output_atom (z : Sample (SpaceTime d)) (x : Space d) (hx : output p b z {x} ≠ 0) :
    ∃ s : Slot z.1, (point z.1 s).1 = x ∧ test (fun a => p a.2) (escape b) z.1 s z.2 := by
  classical
  by_contra h
  push_neg at h
  apply hx
  rw [output, projected_apply _ _ _ _ (measurableSet_singleton _)]
  unfold sum_one
  apply ENNReal.tsum_eq_zero.mpr
  intro s
  by_cases hs : (point z.1 s).1 = x
  · simp [kept, Set.indicator_apply, h s hs]
  · simp [hs]

theorem later_separated (hcore : ∀ h, ‖h‖ ≤ 1 → b h = 1)
    {ω : Table (SpaceTime d)} {u : Marks} (hu : ∀ i, u i ∈ Ico (0:ℝ) 1)
    {s t : Slot ω} (hs : test (fun a => p a.2) (escape b) ω s u)
    (ht : (point ω t).2 < (point ω s).2) : 1 < dist (point ω s).1 (point ω t).1 := by
  rw [dist_eq_norm]
  by_contra! h
  have hu' := (hu (some (key t),key s)).2
  have hst := hs.2 t
  rw [escape, hazard, if_pos ht, hcore _ h, sub_self, sub_zero] at hst
  exact (not_lt_of_ge hst) hu'

theorem hard_core (hd : 0 < d) (p : ℝ → ℝ) (hcore : ∀ h, ‖h‖ ≤ 1 → b h = 1) :
    ∀ᵐ z ∂sampleLaw (intensity d), ∀ x y, output p b z {x} ≠ 0 → output p b z {y} ≠ 0 →
      x ≠ y → 1 < dist x y := by
  have hω : Measure.QuasiMeasurePreserving Prod.fst (sampleLaw (intensity d)) (processLaw (intensity d)) :=
    Measure.quasiMeasurePreserving_fst
  have hu : Measure.QuasiMeasurePreserving Prod.snd (sampleLaw (intensity d)) marks :=
    Measure.quasiMeasurePreserving_snd
  filter_upwards [hω.ae (ae_simple d hd), hu.ae (PoissonEdges.ae_range Edge)] with z hz hmarks x y hx hy hxy
  obtain ⟨s,rfl,hs⟩ := output_atom z x hx
  obtain ⟨t,rfl,ht⟩ := output_atom z y hy
  rcases lt_trichotomy (point z.1 s).2 (point z.1 t).2 with h|h|h
  · rw [dist_comm]
    exact later_separated hcore hmarks ht h
  · exact False.elim (hxy (congrArg (fun i => (point z.1 i).1) (hz.2.1 h)))
  · exact later_separated hcore hmarks hs h

#print axioms output_atom
#print axioms later_separated
#print axioms hard_core
end Paper3.PoissonMarked
end
