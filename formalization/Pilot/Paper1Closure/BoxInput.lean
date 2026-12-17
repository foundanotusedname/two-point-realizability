import Pilot.Paper1Closure.BinaryBox

/-! Finite weights of the restriction of the infinite binary process to a box. -/
open MeasureTheory Finset Paper1.Boxes Paper1Full.Resampling
noncomputable section
namespace Paper1.Closure
variable {d n : ℕ} {φ : ℝ} {C : Grid d → ℝ} {μ : Measure (Field d)}

def sample (n : ℕ) (ω : Field d) : Finset (Site d n) :=
  univ.filter fun i => ω (embed i) = true

theorem sample_occ (ω : Field d) (i : Site d n) : occ i (sample n ω) = readAt (embed i) ω := by
  simp [sample,occ,readAt]

theorem sample_meas (X : Finset (Site d n)) : MeasurableSet {ω : Field d | sample n ω = X} := by
  have he : {ω : Field d | sample n ω = X} =
      ⋂ i : Site d n, {ω : Field d | ω (embed i) = decide (i ∈ X)} := by
    ext ω
    simp only [Set.mem_setOf_eq,Set.mem_iInter]
    constructor
    · rintro rfl i
      simp [sample]
    · intro hh
      ext i
      simp [sample,hh i]
  rw [he]
  refine MeasurableSet.iInter fun i => ?_
  have h : Measurable (fun ω : Field d => ω (embed i)) := measurable_pi_apply _
  exact h (measurableSet_singleton (decide (i ∈ X)))

def cylinder (X : Finset (Site d n)) (ω : Field d) : ℝ := if sample n ω = X then 1 else 0

def sampleLaw (μ : Measure (Field d)) (n : ℕ) (X : Finset (Site d n)) : ℝ :=
  ∫ ω, cylinder X ω ∂μ

theorem sample_probability (n : ℕ) (X : Finset (Site d n)) :
    0 ≤ sampleLaw μ n X := by
  apply integral_nonneg
  intro ω
  unfold cylinder
  split <;> norm_num

theorem sample_expected [IsProbabilityMeasure μ] (f : Finset (Site d n) → ℝ) :
    avg (sampleLaw μ n) f = ∫ ω, f (sample n ω) ∂μ := by
  have hi (X : Finset (Site d n)) : Integrable (cylinder X) μ := by
    have hi : Integrable (fun _ : Field d => (1:ℝ)) μ := integrable_const _
    have hfun : cylinder X = Set.indicator {ω : Field d | sample n ω = X} (fun _ => (1:ℝ)) := by
      funext ω
      by_cases h : sample n ω = X <;> simp [cylinder, Set.indicator, h]
    rw [hfun]
    exact hi.indicator (sample_meas X)
  have he (ω : Field d) : f (sample n ω) = ∑ X, cylinder X ω * f X := by
    simp [cylinder,ite_mul]
  rw [show (fun ω => f (sample n ω)) = (fun ω => ∑ X, cylinder X ω * f X) from funext he]
  rw [integral_finset_sum _ (fun X _ => (hi X).mul_const (f X))]
  exact sum_congr rfl fun X _ => (integral_mul_const (f X) (cylinder X)).symm

theorem sample_mass [IsProbabilityMeasure μ] (n : ℕ) : avg (sampleLaw μ n) (fun _ => 1) = 1 := by
  rw [sample_expected]
  simp

theorem sample_marginal (hμ : BinaryLaw φ C μ) (i : Site d n) :
    avg (sampleLaw μ n) (occ i) = φ := by
  letI := hμ.1
  rw [sample_expected]
  simp_rw [sample_occ]
  exact hμ.2.2.1 _

theorem sample_cov (hμ : BinaryLaw φ C μ) (x y : Site d n) :
    avg (sampleLaw μ n) (fun X => (occ x X - φ) * (occ y X - φ)) = C (diff x y) := by
  letI := hμ.1
  rw [sample_expected]
  simp_rw [sample_occ]
  exact second_deviation hμ (embed x) (embed y)

theorem sample_count (φ : ℝ) (n : ℕ) (ω : Field d) :
    ((sample n ω).card:ℝ) - (n:ℝ)^d * φ = fluctuation φ n ω := by
  have he (X : Finset (Site d n)) : (∑ j, occ j X) = (X.card:ℝ) := by
    have hf : univ.filter (fun j => j ∈ X) = X := by ext; simp
    simp [occ,← sum_filter,hf]
  rw [← he,fluctuation]
  simp only [sample_occ,deviation,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
  simp [Site,Fintype.card_fun]

theorem sample_fluctuation (hμ : BinaryLaw φ C μ) (hc : Summable C) (hz : (∑' h, C h) = 0)
    (hn : 0 < n) :
    avg (sampleLaw μ n) (fun X => ((X.card:ℝ) - (n:ℝ)^d * φ)^2) ≤ (n:ℝ)^d * boundaryLoss C n := by
  letI := hμ.1
  rw [sample_expected]
  simp_rw [sample_count]
  rw [mul_comm]
  exact (div_le_iff₀ (by positivity : 0 < (n:ℝ)^d)).mp (fluctuation_bound hμ hc hz hn).2

#print axioms sample
#print axioms sample_occ
#print axioms sample_meas
#print axioms cylinder
#print axioms sampleLaw
#print axioms sample_probability
#print axioms sample_expected
#print axioms sample_mass
#print axioms sample_marginal
#print axioms sample_cov
#print axioms sample_count
#print axioms sample_fluctuation
end Paper1.Closure
end
