import Pilot.Paper3Full.PoissonHardCore
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.GiryMonad

/-! The marked output as a random counting measure. A deterministic packing
bound is uniform over all hard-core configurations and hence all laws. -/
open MeasureTheory Paper3.PoissonSweep Paper3.PoissonSimple Paper3.PoissonPartition
open Paper3.PoissonExponent Set Filter
open scoped ENNReal
noncomputable section
namespace Paper3.PoissonMarked
variable {d : ℕ} {p : ℝ → ℝ} {b : Space d → ℝ}

theorem output_measurable (hp : Measurable p) (hm : Measurable b) : Measurable (output p b) :=
  Measure.measurable_of_measurable_coe _ (fun _ hA => output_meas hp hm hA)

theorem countable_measure_atoms {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (μ : Measure X) {R : Set X} (hc : R.Countable) (hr : μ Rᶜ = 0)
    (hs : ∀ x, μ {x} = 0 ∨ μ {x} = 1) :
    {x | μ {x} ≠ 0}.Countable ∧ μ = Measure.count.restrict {x | μ {x} ≠ 0} := by
  let S := {x | μ {x} ≠ 0}
  have hS : S.Countable := by
    apply hc.mono
    intro x hx
    by_contra hn
    exact hx (measure_mono_null (singleton_subset_iff.mpr hn) hr)
  have hn : μ Sᶜ = 0 := by
    rw [← measure_inter_conull hr]
    apply (measure_null_iff_singleton (hc.mono inter_subset_right)).mpr
    exact fun x hx => not_ne_iff.mp hx.1
  refine ⟨hS,?_⟩
  ext A hA
  rw [Measure.restrict_apply hA,← measure_inter_conull (s:=A) hn]
  have hC : (A ∩ S).Countable := hS.mono inter_subset_right
  have eq (ν : Measure X) : (∑' a : (A ∩ S : Set X), ν {a.val}) = ν (A ∩ S) :=
    tsum_measure_preimage_singleton (μ:=ν) (f:=id) hC (fun x _ => measurableSet_singleton x)
  change μ (A ∩ S) = Measure.count (A ∩ S)
  rw [← eq μ,← eq Measure.count]
  apply tsum_congr
  intro x
  rw [Measure.count_singleton]
  exact (hs x.val).resolve_left x.property.2

/-- The proposal locations carry the whole output measure, for every table
and every mark field, without any local finiteness assumption. -/
theorem output_concentrated (p : ℝ → ℝ) (b : Space d → ℝ) (z : Sample (SpaceTime d)) :
    output p b z (range (fun i : Slot z.1 => (point z.1 i).1))ᶜ = 0 := by
  let f := fun i : Slot z.1 => (point z.1 i).1
  rw [output, projected_apply _ _ _ _ (countable_range f).measurableSet.compl]
  unfold sum_one
  apply ENNReal.tsum_eq_zero.mpr
  intro i
  change ((range f)ᶜ.indicator (fun _ => (1:ℝ≥0∞)) (f i)) * _ = 0
  rw [indicator_of_not_mem (show f i ∉ (range f)ᶜ from fun h => h (mem_range_self i)),zero_mul]

theorem output_counting (hd : 0 < d) (p : ℝ → ℝ) (b : Space d → ℝ) :
    ∀ᵐ z ∂sampleLaw (intensity d), {x | output p b z {x} ≠ 0}.Countable ∧
      output p b z = Measure.count.restrict {x | output p b z {x} ≠ 0} := by
  filter_upwards [output_simple hd p b] with z hz
  exact countable_measure_atoms _ (countable_range _) (output_concentrated p b z) hz

theorem separated_half_ball {S : Set (Space d)}
    (hs : ∀ x y, x ∈ S → y ∈ S → x ≠ y → 1 < dist x y) (a : Space d) :
    Measure.count.restrict S (Metric.ball a (1/2)) ≤ 1 := by
  rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet]
  rcases (Metric.ball a (1/2) ∩ S).eq_empty_or_nonempty with h|⟨x,hx⟩
  · rw [h,measure_empty]
    exact zero_le _
  have hsub : Metric.ball a (1/2) ∩ S ⊆ {x} := by
    intro y hy
    apply mem_singleton_iff.mpr
    apply Classical.byContradiction
    intro hne
    have hxy := hs y x hy.2 hx.2 hne
    have hya := Metric.mem_ball.mp hy.1
    have hax := Metric.mem_ball.mp hx.1
    rw [dist_comm x a] at hax
    linarith [dist_triangle y a x]
  exact (measure_mono hsub).trans (Measure.count_singleton x).le

/-- The bound is chosen before the separated set. Even a nonmeasurable
window is allowed since the cover consists of open balls. -/
theorem packing_bound {A : Set (Space d)} (hA : Bornology.IsBounded A) :
    ∃ N : ℕ, ∀ S : Set (Space d), (∀ x y, x ∈ S → y ∈ S → x ≠ y → 1 < dist x y) →
      Measure.count.restrict S A ≤ N := by
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Space d)).mp hA
  obtain ⟨U,_,hU,hu⟩ := (isCompact_closedBall (0 : Space d) R).finite_cover_balls
    (show (0:ℝ) < 1/2 by norm_num)
  refine ⟨hU.toFinset.card,fun S hs => ?_⟩
  have hcover : A ⊆ ⋃ x ∈ hU.toFinset, Metric.ball x (1/2) := by
    simpa using hR.trans hu
  refine le_trans (measure_mono hcover) ?_
  refine (measure_biUnion_finset_le hU.toFinset (fun x => Metric.ball x (1/2))).trans ?_
  refine (Finset.sum_le_sum fun i _ => separated_half_ball hs i).trans ?_
  simp

theorem output_packing (hd : 0 < d) (p : ℝ → ℝ) (hcore : ∀ h, ‖h‖ ≤ 1 → b h = 1)
    {A : Set (Space d)} (hA : Bornology.IsBounded A) :
    ∃ N : ℕ, ∀ᵐ z ∂sampleLaw (intensity d), output p b z A ≤ N := by
  obtain ⟨N,hN⟩ := packing_bound hA
  refine ⟨N,?_⟩
  filter_upwards [output_counting hd p b, hard_core hd p hcore] with z hz hs
  exact (congrArg (fun μ : Measure (Space d) => μ A) hz.2).le.trans (hN _ hs)

/-- The same bound works simultaneously for all laws, including laws on
other sample spaces and processes unrelated to the blocking construction. -/
theorem packing_mean_bound {A : Set (Space d)} (hA : Bornology.IsBounded A) :
    ∃ N : ℕ, ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Z : Ω → Measure (Space d)),
      (∀ᵐ z ∂P, ∃ S : Set (Space d), Z z = Measure.count.restrict S ∧
        ∀ x y, x ∈ S → y ∈ S → x ≠ y → 1 < dist x y) →
      (∫⁻ z, Z z A ∂P) ≤ N := by
  obtain ⟨N,hN⟩ := packing_bound hA
  refine ⟨N,?_⟩
  intro Ω _ P _ Z hZ
  have h : (fun z => Z z A) ≤ᵐ[P] (fun _ => (N:ℝ≥0∞)) := by
    filter_upwards [hZ] with z hz
    obtain ⟨S,he,hs⟩ := hz
    rw [he]
    exact hN S hs
  exact (lintegral_mono_ae h).trans (by simp)

#print axioms output_measurable
#print axioms countable_measure_atoms
#print axioms output_concentrated
#print axioms output_counting
#print axioms separated_half_ball
#print axioms packing_bound
#print axioms output_packing
#print axioms packing_mean_bound
end Paper3.PoissonMarked
end
