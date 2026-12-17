import Pilot.Paper3Full.Construction
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-! Jointly measurable integration against random locally finite measures.
The measurable representative is obtained without a uniform deterministic
bound on the number of particles in a bounded window. -/
open MeasureTheory Set ProbabilityTheory Paper3.PoissonMarked
open scoped ENNReal Classical
noncomputable section
namespace Paper2.PairProcess
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
variable {Z Y : Ω → Measure (Space d)}

theorem measurable_version (hz : Measurable Z) {f : Ω → Space d → ℝ≥0∞}
    (hf : Measurable (Function.uncurry f)) :
    ∃ g : Ω → ℝ≥0∞, Measurable g ∧ ∀ a, IsLocallyFiniteMeasure (Z a) →
      g a = ∫⁻ x, f a x ∂Z a := by
  let B (n : ℕ) := Metric.ball (0 : Space d) (n:ℝ)
  have hm (n : ℕ) : MeasurableSet (B n) := Metric.isOpen_ball.measurableSet
  have hd : Directed (· ⊆ ·) B := Monotone.directed_le (f:=B)
    (fun _ _ h => Metric.ball_subset_ball (Nat.cast_le.mpr h))
  let K (n k : ℕ) : Kernel Ω (Space d) :=
    ⟨fun a => if Z a (B n) ≤ k then (Z a).restrict (B n) else 0,by
      refine Measurable.ite (measurableSet_le ((Measure.measurable_coe (hm n)).comp hz)
        measurable_const) ?_ measurable_const
      refine Measure.measurable_of_measurable_coe _ (fun s hs => ?_)
      simp_rw [Measure.restrict_apply hs]
      exact (Measure.measurable_coe (hs.inter (hm n))).comp hz⟩
  have hK (n k : ℕ) : IsFiniteKernel (K n k) := by
    refine ⟨k,ENNReal.natCast_lt_top k,fun a => ?_⟩
    change (if Z a (B n) ≤ k then (Z a).restrict (B n) else (0 : Measure (Space d))) univ ≤ k
    split_ifs with h
    · simpa using h
    · simp
  refine ⟨fun a => ⨆ n : ℕ, ⨆ k : ℕ, ∫⁻ x, f a x ∂K n k a,?_,?_⟩
  · exact Measurable.iSup fun n => Measurable.iSup fun k =>
      hf.lintegral_kernel_prod_right (κ:=K n k)
  intro a ha
  have he := setLIntegral_iUnion_of_directed (μ:=Z a) (f a) hd
  rw [show (⋃ n, B n) = univ from Metric.iUnion_ball_nat _,Measure.restrict_univ] at he
  rw [he]
  apply iSup_congr
  intro n
  apply le_antisymm
  · apply iSup_le
    intro k
    change (∫⁻ x, f a x ∂(if Z a (B n) ≤ k then (Z a).restrict (B n) else 0)) ≤ _
    split_ifs <;> simp
  · obtain ⟨k,hk⟩ := ENNReal.exists_nat_gt (show Z a (B n) < ∞ from measure_ball_lt_top).ne
    refine le_iSup_of_le k ?_
    change _ ≤ ∫⁻ x, f a x ∂(if Z a (B n) ≤ k then (Z a).restrict (B n) else 0)
    rw [if_pos hk.le]

theorem cross_measurable {P : Measure Ω} (hz : Measurable Z) (hy : Measurable Y)
    (hl : ∀ᵐ a ∂P, IsLocallyFiniteMeasure (Z a)) (hr : ∀ᵐ a ∂P, IsLocallyFiniteMeasure (Y a))
    {w : Space d → Space d → ℝ≥0∞} (hw : Measurable (Function.uncurry w)) :
    AEMeasurable (fun a => ∫⁻ x, ∫⁻ y, w x y ∂Y a ∂Z a) P := by
  obtain ⟨g,hg,eg⟩ := measurable_version (hy.comp (measurable_fst (β:=Space d)))
    (f:=fun t y => w t.2 y) (hw.comp (measurable_fst.snd.prodMk measurable_snd))
  obtain ⟨G,hG,eG⟩ := measurable_version hz (f:=fun a x => g (a,x)) hg
  refine ⟨G,hG,?_⟩
  filter_upwards [hl,hr] with a ha hb
  rw [eG a ha]
  exact lintegral_congr fun x => (eg (a,x) hb).symm

#print axioms measurable_version
#print axioms cross_measurable
end Paper2.PairProcess
end
