import Mathlib

/-! Decompose a sigma-finite intensity into disjoint finite windows.
A null window has rate zero and can use a fixed probability law. -/
open MeasureTheory Set
open MeasureTheory.Measure
open scoped ENNReal NNReal
noncomputable section
namespace Paper3.PoissonPartition
variable {E : Type*} [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν]

def window (k : ℕ) := disjointed (spanningSets ν) k

theorem window_measurable (k : ℕ) : MeasurableSet (window ν k) :=
  MeasurableSet.disjointed (measurableSet_spanningSets ν) k

theorem window_disjoint : Pairwise (fun i j => Disjoint (window ν i) (window ν j)) :=
  disjoint_disjointed _

theorem window_cover : (⋃ k, window ν k) = univ := by
  unfold window
  rw [iUnion_disjointed,iUnion_spanningSets]

theorem window_finite (k : ℕ) : ν (window ν k) < ∞ :=
  (measure_mono (disjointed_subset (spanningSets ν) k)).trans_lt (measure_spanningSets_lt_top ν k)

def rate (k : ℕ) : ℝ≥0 := (ν (window ν k)).toNNReal

theorem rate_eq (k : ℕ) : (rate ν k : ℝ≥0∞) = ν (window ν k) :=
  ENNReal.coe_toNNReal (window_finite ν k).ne

variable [Nonempty E]

def law (k : ℕ) : Measure E :=
  if ν (window ν k) = 0 then Measure.dirac (Classical.arbitrary E)
  else (ν (window ν k))⁻¹ • ν.restrict (window ν k)

instance law_probability (k : ℕ) : IsProbabilityMeasure (law ν k) := by
  constructor
  unfold law
  split
  · exact measure_univ
  · next h =>
      rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ,
        ENNReal.inv_mul_cancel h (window_finite ν k).ne]

theorem rate_law (k : ℕ) : (rate ν k : ℝ≥0∞) • law ν k = ν.restrict (window ν k) := by
  rw [rate_eq,law]
  split
  · next h => rw [h,zero_smul,Measure.restrict_eq_zero.mpr h]
  · next h => rw [smul_smul,ENNReal.mul_inv_cancel h (window_finite ν k).ne,one_smul]

theorem sum_law : ν = Measure.sum (fun k => (rate ν k : ℝ≥0∞) • law ν k) := by
  simp_rw [rate_law]
  exact (sum_restrict_disjointed_spanningSets ν ν).symm

theorem decompose : ∃ (μ : ℕ → Measure E) (r : ℕ → ℝ≥0),
    (∀ i, IsProbabilityMeasure (μ i)) ∧ ν = Measure.sum (fun k => (r k : ℝ≥0∞) • μ k) :=
  ⟨law ν,rate ν,law_probability ν,sum_law ν⟩

omit [SigmaFinite ν] [Nonempty E] in
theorem lintegral_decomposition {μ : ℕ → Measure E} {r : ℕ → ℝ≥0}
    (he : ν = Measure.sum (fun k => (r k : ℝ≥0∞) • μ k)) (f : E → ℝ≥0∞) :
    (∫⁻ x, f x ∂ν) = ∑' k, (r k : ℝ≥0∞) * ∫⁻ x, f x ∂μ k := by
  rw [he,lintegral_sum_measure]
  simp only [lintegral_smul_measure,smul_eq_mul]

theorem lintegral_law (f : E → ℝ≥0∞) :
    (∫⁻ x, f x ∂ν) = ∑' k, (rate ν k : ℝ≥0∞) * ∫⁻ x, f x ∂law ν k :=
  lintegral_decomposition ν (sum_law ν) f

abbrev SpaceTime (d : ℕ) := EuclideanSpace ℝ (Fin d) × ℝ

def intensity (d : ℕ) : Measure (SpaceTime d) :=
  (volume : Measure (EuclideanSpace ℝ (Fin d))).prod (volume.restrict (Ici (0:ℝ)))

instance intensity_sigmaFinite (d : ℕ) : SigmaFinite (intensity d) := by
  unfold intensity
  infer_instance

theorem spaceTime_decompose (d : ℕ) :
    ∃ (μ : ℕ → Measure (SpaceTime d)) (r : ℕ → ℝ≥0), (∀ i, IsProbabilityMeasure (μ i)) ∧
      intensity d = Measure.sum (fun k => (r k : ℝ≥0∞) • μ k) := decompose (intensity d)

theorem intensity_positive (d : ℕ) :
    0 < intensity d (univ ×ˢ Ioc (0:ℝ) 1) := by
  have hs : Ioc (0:ℝ) 1 ⊆ Ici (0:ℝ) := fun _ h => h.1.le
  rw [intensity,Measure.prod_prod,Measure.restrict_apply measurableSet_Ioc,
    inter_eq_self_of_subset_left hs,Real.volume_Ioc,sub_zero,ENNReal.ofReal_one,mul_one]
  exact isOpen_univ.measure_pos volume Set.univ_nonempty

#print axioms window
#print axioms window_measurable
#print axioms window_disjoint
#print axioms window_cover
#print axioms window_finite
#print axioms rate
#print axioms rate_eq
#print axioms law
#print axioms law_probability
#print axioms rate_law
#print axioms sum_law
#print axioms decompose
#print axioms lintegral_decomposition
#print axioms lintegral_law
#print axioms SpaceTime
#print axioms intensity
#print axioms intensity_sigmaFinite
#print axioms spaceTime_decompose
#print axioms intensity_positive
end Paper3.PoissonPartition
end
