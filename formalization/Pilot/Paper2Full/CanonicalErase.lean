import Pilot.Paper2Full.RandomIntegral
import Mathlib.MeasureTheory.Measure.Sub

/-! A Borel operation that removes exactly one copy of an observed point.
The off-domain value is zero. Multiplicities are allowed. -/
open MeasureTheory Set Paper3.PoissonMarked Paper2.PairProcess
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Canonical
variable {d : ℕ}

theorem local_domain (d : ℕ) : MeasurableSet {ξ : Measure (Space d) | IsLocallyFiniteMeasure ξ} := by
  let B (n : ℕ) := Metric.ball (0 : Space d) (n:ℝ)
  have he : {ξ : Measure (Space d) | IsLocallyFiniteMeasure ξ} =
      ⋂ n : ℕ, {ξ : Measure (Space d) | ξ (B n) < ∞} := by
    ext ξ
    simp only [mem_setOf_eq,mem_iInter]
    constructor
    · intro h n
      exact measure_ball_lt_top
    · intro h
      refine ⟨fun a => ?_⟩
      obtain ⟨n,hn⟩ := exists_nat_gt (dist a (0 : Space d))
      exact ⟨B n,Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr hn),h n⟩
  rw [he]
  exact MeasurableSet.iInter fun _ => measurableSet_lt
    (Measure.measurable_coe Metric.isOpen_ball.measurableSet) measurable_const

def removable (x : Space d × Measure (Space d)) : Prop :=
  IsLocallyFiniteMeasure x.2 ∧ 1 ≤ x.2 {x.1}

theorem measurable_removable (d : ℕ) : MeasurableSet {x : Space d × Measure (Space d) | removable x} := by
  let f (z : Space d × Measure (Space d)) (a : Space d) : ℝ≥0∞ := if a = z.1 then 1 else 0
  have hf : Measurable (Function.uncurry f) :=
    Measurable.ite (measurableSet_eq_fun measurable_snd measurable_fst.fst) measurable_const measurable_const
  obtain ⟨g,hg,eg⟩ := measurable_version (Z:=fun z : Space d × Measure (Space d) => z.2) measurable_snd hf
  have e : {x : Space d × Measure (Space d) | removable x} =
      (Prod.snd ⁻¹' {ξ | IsLocallyFiniteMeasure ξ}) ∩ {x | 1 ≤ g x} := by
    ext x
    change (_ ∧ _) ↔ (_ ∧ _)
    refine and_congr_right fun hx => ?_
    change 1 ≤ x.2 {x.1} ↔ 1 ≤ g x
    rw [eg x hx]
    have ef : f x = ({x.1} : Set (Space d)).indicator (fun _ => (1 : ℝ≥0∞)) := by
      funext a
      simp only [f,Set.indicator,mem_singleton_iff]
    rw [ef,lintegral_indicator (measurableSet_singleton _),setLIntegral_one]
  rw [e]
  exact ((local_domain d).preimage measurable_snd).inter (measurableSet_le measurable_const hg)

def eraseOne (x : Space d × Measure (Space d)) : Measure (Space d) :=
  if removable x then x.2 - Measure.dirac x.1 else 0

theorem measurable_erase (d : ℕ) : Measurable (eraseOne (d:=d)) := by
  refine Measure.measurable_of_measurable_coe _ (fun s hs => ?_)
  have he : (fun x : Space d × Measure (Space d) => eraseOne x s) =
      fun x => if removable x then x.2 s - Measure.dirac x.1 s else 0 := by
    funext x
    unfold eraseOne
    split_ifs with hx
    · apply Measure.sub_apply hs
      refine Measure.le_iff.mpr fun t ht => ?_
      rw [Measure.dirac_apply' _ ht]
      by_cases h : x.1 ∈ t
      · rw [indicator_of_mem h]
        exact hx.2.trans (measure_mono (singleton_subset_iff.mpr h))
      · rw [indicator_of_not_mem h]
        exact zero_le _
    · rfl
  rw [he]
  exact Measurable.ite (measurable_removable d) (((Measure.measurable_coe hs).comp measurable_snd).sub
    ((Measure.measurable_coe hs).comp (Measure.measurable_dirac.comp measurable_fst))) measurable_const

theorem erase_insert (a : Space d) (ξ : Measure (Space d)) [IsLocallyFiniteMeasure ξ] :
    eraseOne (a,ξ + Measure.dirac a) = ξ := by
  have hr : removable (a,ξ + Measure.dirac a) := by
    have hsum : IsLocallyFiniteMeasure (ξ + Measure.dirac a) := by
      refine ⟨fun b => ?_⟩
      obtain ⟨s,hs,ht⟩ := ξ.finiteAt_nhds b
      exact ⟨s,hs,by rw [Measure.add_apply]; exact ENNReal.add_lt_top.mpr ⟨ht,measure_lt_top _ _⟩⟩
    refine ⟨hsum,?_⟩
    change 1 ≤ (ξ + Measure.dirac a) {a}
    simp
  rw [eraseOne,if_pos hr]
  exact Measure.add_sub_cancel

#print axioms local_domain
#print axioms measurable_removable
#print axioms measurable_erase
#print axioms erase_insert
end Paper2.Canonical
end
