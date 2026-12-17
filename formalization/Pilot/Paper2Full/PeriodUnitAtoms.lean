import Pilot.Paper2Full.ParticlePairs
import Pilot.Paper2Full.RandomIntegral

/-! Represent the singleton mass measurably, and recover a simple counting
measure whenever almost every atom has mass one. -/
open Set MeasureTheory Metric Paper2.PairProcess Paper2.Particles Paper3.PoissonMarked
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Period
set_option maxHeartbeats 3400000
variable {d : ℕ}

theorem singleton_version (d : ℕ) :
    ∃ V : Space d × Measure (Space d) → ℝ≥0∞, Measurable V ∧
      ∀ a ξ, IsLocallyFiniteMeasure ξ → V (a,ξ) = ξ {a} := by
  let f (p : Space d × Measure (Space d)) (y : Space d) : ℝ≥0∞ := if y = p.1 then 1 else 0
  have hm : Measurable (Function.uncurry f) := Measurable.ite
    (measurableSet_eq_fun measurable_snd (measurable_fst.comp measurable_fst))
    measurable_const measurable_const
  obtain ⟨V,hV,he⟩ := measurable_version (Z:=fun p : Space d × Measure (Space d) => p.2)
    (f:=f) measurable_snd hm
  refine ⟨V,hV,?_⟩
  intro a ξ hξ
  rw [he (a,ξ) hξ,← lintegral_indicator_one (measurableSet_singleton a)]
  apply lintegral_congr
  intro y
  by_cases h : y = a <;> simp [f,h]

theorem unit_atoms_simple {ξ : Measure (Space d)} (hl : IsLocallyFiniteMeasure ξ)
    (h : ∀ᵐ a ∂ξ, ξ {a} = 1) :
    ∃ S : Set (Space d), S.Countable ∧ ξ = Measure.count.restrict S := by
  haveI := hl
  let S := {a : Space d | ξ {a} = 1}
  have hS : S.Countable := by
    have hd : Pairwise (fun a b : Space d => Disjoint ({a} : Set (Space d)) {b}) := by
      intro a b hab
      exact disjoint_singleton.mpr hab
    have hcount := Measure.countable_meas_pos_of_disjoint_iUnion (μ:=ξ) (As:=fun a : Space d => {a})
      (fun a : Space d => measurableSet_singleton a) hd
    refine hcount.mono fun a ha => ?_
    change 0 < ξ {a}
    rw [show ξ {a} = 1 from ha]
    exact zero_lt_one
  have hzero : ξ Sᶜ = 0 := by
    change ξ {a | ¬ ξ {a} = 1} = 0
    exact ae_iff.mp h
  have hor (a : Space d) : ξ {a} = 0 ∨ ξ {a} = 1 := by
    by_cases ha : a ∈ S
    · exact Or.inr ha
    · exact Or.inl (measure_mono_null (singleton_subset_iff.mpr ha) hzero)
  obtain ⟨hc,hr⟩ := countable_measure_atoms ξ hS hzero hor
  exact ⟨_,hc,hr⟩

#print axioms singleton_version
#print axioms unit_atoms_simple
end Paper2.Period
