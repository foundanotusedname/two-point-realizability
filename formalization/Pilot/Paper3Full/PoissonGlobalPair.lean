import Pilot.Paper3Full.PoissonGlobal
import Pilot.Paper3Full.PoissonPartition

/-! The two insertions run over the full table. On the second visit the first
point has already been deleted. The two windows are allowed to coincide. -/
open MeasureTheory Paper3.PoissonSample Paper3.PoissonInsertion
open scoped ENNReal NNReal
noncomputable section
namespace Paper3.PoissonSweep
variable {E W : Type} [MeasurableSpace E] [Nonempty E] [MeasurableSpace W]

theorem sweep_with_parameter {F : W → E → Table E → ℝ≥0∞}
    (hf : Measurable (fun p : W × E × Table E => F p.1 p.2.1 p.2.2)) :
    Measurable (fun p : W × Table E => sweep (F p.1) p.2) := by
  unfold sweep
  apply Measurable.ennreal_tsum
  intro i
  have hm : Measurable (fun p : (W × Table E) × Batch E => visit (F p.1.1) i p.1.2 p.2) := by
    apply product_batch
    intro n
    cases n with
    | zero => exact measurable_const
    | succ n =>
      change Measurable (fun p : (W × Table E) × (Fin (n+1) → E) =>
        ∑ j, F p.1.1 (p.2 j) (Function.update p.1.2 i (⟨n,rest j p.2⟩ : Batch E)))
      apply Finset.measurable_sum
      intro j _
      have hr : Measurable (rest (E:=E) j) :=
        measurable_pi_lambda _ (fun k => measurable_pi_apply (j.succAbove k))
      have ht : Measurable (fun p : (W × Table E) × (Fin (n+1) → E) =>
          Function.update p.1.2 i (⟨n,rest j p.2⟩ : Batch E)) :=
        (change_meas i).comp ((measurable_snd.comp measurable_fst).prodMk
          ((include_meas n).comp (hr.comp measurable_snd)))
      exact hf.comp ((measurable_fst.comp measurable_fst).prodMk
        (((measurable_pi_apply j).comp measurable_snd).prodMk ht))
  exact hm.comp (measurable_id.prodMk ((measurable_pi_apply i).comp measurable_snd))

variable (μ : ℕ → Measure E) [∀ i, IsProbabilityMeasure (μ i)] (r : ℕ → ℝ≥0)

theorem mecke_two {ν : Measure E} (he : ν = Measure.sum (fun i => (r i : ℝ≥0∞) • μ i))
    {F : E → E → Table E → ℝ≥0∞}
    (hf : Measurable (fun p : E × E × Table E => F p.1 p.2.1 p.2.2)) :
    (∫⁻ ω, sweep (fun a => sweep (F a)) ω ∂joint μ r) =
      ∫⁻ a, ∫⁻ b, ∫⁻ ω, F a b ω ∂joint μ r ∂ν ∂ν := by
  refine (mecke μ r he (F:=fun a => sweep (F a)) (sweep_with_parameter hf)).trans ?_
  apply lintegral_congr
  intro a
  have ht : Measurable (fun p : E × Table E => (a,p)) := measurable_const.prodMk measurable_id
  exact mecke μ r he (F:=F a) (hf.comp ht)

abbrev processLaw (ν : Measure E) [SigmaFinite ν] :=
  joint (Paper3.PoissonPartition.law ν) (Paper3.PoissonPartition.rate ν)

theorem insertion (ν : Measure E) [SigmaFinite ν] {F : E → Table E → ℝ≥0∞}
    (hf : Measurable (Function.uncurry F)) :
    (∫⁻ ω, sweep F ω ∂processLaw ν) = ∫⁻ a, ∫⁻ ω, F a ω ∂processLaw ν ∂ν :=
  mecke (PoissonPartition.law ν) (PoissonPartition.rate ν) (PoissonPartition.sum_law ν) (F:=F) hf

theorem insertion_two (ν : Measure E) [SigmaFinite ν] {F : E → E → Table E → ℝ≥0∞}
    (hf : Measurable (fun p : E × E × Table E => F p.1 p.2.1 p.2.2)) :
    (∫⁻ ω, sweep (fun a => sweep (F a)) ω ∂processLaw ν) =
      ∫⁻ a, ∫⁻ b, ∫⁻ ω, F a b ω ∂processLaw ν ∂ν ∂ν :=
  mecke_two (PoissonPartition.law ν) (PoissonPartition.rate ν) (PoissonPartition.sum_law ν) (F:=F) hf

theorem first_moment (ν : Measure E) [SigmaFinite ν] {f : E → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ ω, sweep (fun a _ => f a) ω ∂processLaw ν) = ∫⁻ a, f a ∂ν := by
  refine (insertion ν (F:=fun a _ => f a) (hf.comp measurable_fst)).trans ?_
  simp

theorem second_moment (ν : Measure E) [SigmaFinite ν] {f : E → E → ℝ≥0∞}
    (hf : Measurable (Function.uncurry f)) :
    (∫⁻ ω, sweep (fun a => sweep (fun b _ => f a b)) ω ∂processLaw ν) =
      ∫⁻ a, ∫⁻ b, f a b ∂ν ∂ν := by
  have hh : Measurable (fun p : E × E × Table E => f p.1 p.2.1) :=
    hf.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  refine (insertion_two ν (F:=fun a b _ => f a b) hh).trans ?_
  simp

theorem finite_mass_ae (ν : Measure E) [SigmaFinite ν] {A : Set E} (ha : MeasurableSet A)
    (hfin : ν A < ∞) : ∀ᵐ ω ∂processLaw ν,
    sweep (fun a _ => A.indicator (fun _ => (1:ℝ≥0∞)) a) ω < ∞ := by
  have hm : Measurable (A.indicator (fun _ => (1:ℝ≥0∞))) := measurable_const.indicator ha
  apply ae_lt_top (sweep_meas (F:=fun a _ => A.indicator (fun _ => (1:ℝ≥0∞)) a)
    (hm.comp measurable_fst))
  rw [first_moment ν hm,lintegral_indicator ha,setLIntegral_one]
  exact hfin.ne

#print axioms first_moment
#print axioms second_moment
#print axioms finite_mass_ae
#print axioms sweep_with_parameter
#print axioms mecke_two
#print axioms insertion
#print axioms insertion_two
end Paper3.PoissonSweep
end
