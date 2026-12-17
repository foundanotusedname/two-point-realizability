import Pilot.Paper3Full.PoissonGlobalPair

/-! The random counting measure associated to a countable table of points.
A single full-probability event gives local finiteness on all bounded sets. -/
open MeasureTheory Paper3.PoissonSample Paper3.PoissonSpatial Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Paper3.PoissonSweep
variable {E : Type} [MeasurableSpace E]

def atoms (z : Batch E) : Measure E :=
  Measure.sum (fun j : Fin z.1 => Measure.dirac (z.2 j))

def counting (ω : Table E) : Measure E := Measure.sum (fun i => atoms (ω i))

omit [MeasurableSpace E] in
theorem visit_const (f : E → ℝ≥0∞) (i : ℕ) (ω : Table E) (z : Batch E) :
    visit (fun a _ => f a) i ω z = ∑ j : Fin z.1, f (z.2 j) := by
  rcases z with ⟨n,x⟩
  cases n with
  | zero => simp [visit,removeOne]
  | succ n => rfl

theorem counting_apply (ω : Table E) {A : Set E} (hA : MeasurableSet A) :
    counting ω A = sweep (fun a _ => A.indicator (fun _ => (1:ℝ≥0∞)) a) ω := by
  rw [counting,Measure.sum_apply _ hA]
  unfold sweep
  apply tsum_congr
  intro i
  rw [visit_const,atoms,Measure.sum_apply _ hA,tsum_fintype]
  exact Finset.sum_congr rfl fun j _ => Measure.dirac_apply' _ hA

theorem counting_integral (ω : Table E) {f : E → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂counting ω) = sweep (fun x _ => f x) ω := by
  rw [counting,lintegral_sum_measure]
  unfold sweep
  apply tsum_congr
  intro i
  rw [visit_const,atoms,lintegral_sum_measure,tsum_fintype]
  exact Finset.sum_congr rfl fun j _ => lintegral_dirac' _ hf

variable [Nonempty E]
theorem measurable_count {A : Set E} (hA : MeasurableSet A) :
    Measurable (fun ω : Table E => counting ω A) := by
  simp_rw [counting_apply _ hA]
  exact sweep_meas (F:=fun a _ => A.indicator (fun _ => (1:ℝ≥0∞)) a)
    ((measurable_const.indicator hA).comp measurable_fst)

theorem mean_count (ν : Measure E) [SigmaFinite ν] {A : Set E} (hA : MeasurableSet A) :
    (∫⁻ ω, counting ω A ∂processLaw ν) = ν A := by
  simp_rw [counting_apply _ hA]
  have hm : Measurable (A.indicator (fun _ => (1:ℝ≥0∞))) := measurable_const.indicator hA
  rw [first_moment ν hm,lintegral_indicator hA,setLIntegral_one]

theorem mean_integral (ν : Measure E) [SigmaFinite ν] {f : E → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ ω, ∫⁻ x, f x ∂counting ω ∂processLaw ν) = ∫⁻ x, f x ∂ν := by
  simp_rw [counting_integral _ hf]
  exact first_moment ν hf

variable [MetricSpace E] [BorelSpace E] [ProperSpace E]

theorem bounded_counts (ν : Measure E) [SigmaFinite ν] [IsLocallyFiniteMeasure ν] (o : E) :
    ∀ᵐ ω ∂processLaw ν, ∀ A : Set E, Bornology.IsBounded A → counting ω A < ∞ := by
  have hall : ∀ᵐ ω ∂processLaw ν, ∀ n : ℕ, counting ω (Metric.closedBall o n) < ∞ := by
    apply ae_all_iff.mpr
    intro n
    simp_rw [counting_apply _ Metric.isClosed_closedBall.measurableSet]
    exact finite_mass_ae ν Metric.isClosed_closedBall.measurableSet
      (isCompact_closedBall o (n:ℝ)).measure_lt_top
  filter_upwards [hall] with ω hω A hA
  obtain ⟨r,hr⟩ := (Metric.isBounded_iff_subset_closedBall o).mp hA
  obtain ⟨n,hn⟩ := exists_nat_ge r
  exact (measure_mono (hr.trans (Metric.closedBall_subset_closedBall hn))).trans_lt (hω n)

theorem locally_finite (ν : Measure E) [SigmaFinite ν] [IsLocallyFiniteMeasure ν] (o : E) :
    ∀ᵐ ω ∂processLaw ν, IsLocallyFiniteMeasure (counting ω) := by
  filter_upwards [bounded_counts ν o] with ω hω
  exact ⟨fun x => ⟨Metric.ball x 1,Metric.ball_mem_nhds _ zero_lt_one,
    hω _ (Metric.isBounded_ball)⟩⟩

#print axioms visit_const
#print axioms counting_apply
#print axioms counting_integral
#print axioms measurable_count
#print axioms mean_count
#print axioms mean_integral
#print axioms bounded_counts
#print axioms locally_finite
end Paper3.PoissonSweep
end
