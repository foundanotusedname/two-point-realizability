import Pilot.Paper1Closure.BinaryLimit
import Pilot.Paper1Closure.WindowPairs

/-! Box fluctuations of a stationary binary law, with every cross term
computed from its actual two point integral. -/
open MeasureTheory Finset Paper1.Boxes Paper1Full.Resampling
noncomputable section
namespace Paper1.Closure
variable {d n : ℕ} {φ : ℝ} {C : Grid d → ℝ} {μ : Measure (Field d)}

def embed (i : Site d n) : Grid d := fun j => (i j : ℤ)

def deviation (φ : ℝ) (i : Grid d) (ω : Field d) : ℝ := readAt i ω - φ

def fluctuation (φ : ℝ) (n : ℕ) (ω : Field d) : ℝ := ∑ i : Site d n, deviation φ (embed i) ω

theorem deviation_cont (φ : ℝ) (i : Grid d) : Continuous (deviation φ i) :=
  (read_continuous i).sub continuous_const

theorem second_deviation (hμ : BinaryLaw φ C μ) (i j : Grid d) :
    (∫ ω, deviation φ i ω * deviation φ j ω ∂μ) = C (j-i) := by
  letI := hμ.1
  have hi (x : Grid d) : Integrable (readAt x) μ :=
    (read_continuous x).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hp : Integrable (fun ω => readAt i ω * readAt j ω) μ :=
    ((read_continuous i).mul (read_continuous j)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he (ω : Field d) : deviation φ i ω * deviation φ j ω =
      readAt i ω * readAt j ω - φ * (readAt i ω + readAt j ω) + φ^2 := by unfold deviation; ring
  simp_rw [he]
  have ha : Integrable (fun ω => φ * (readAt i ω + readAt j ω)) μ :=
    ((hi i).add (hi j)).const_mul φ
  have hb : Integrable (fun ω => readAt i ω * readAt j ω - φ * (readAt i ω + readAt j ω)) μ :=
    hp.sub ha
  rw [integral_add hb (integrable_const _),integral_sub hp ha,integral_const_mul,integral_add (hi i) (hi j),
    hμ.2.2.1 i,hμ.2.2.1 j,integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul,← hμ.2.2.2 i j]
  ring

theorem box_variance (hμ : BinaryLaw φ C μ) (hn : 0 < n) :
    (∫ ω, (fluctuation φ n ω)^2 ∂μ) = (n:ℝ)^d * ∑' h, window n h * C h := by
  letI := hμ.1
  let f := fun (i j : Site d n) (ω : Field d) => deviation φ (embed i) ω * deviation φ (embed j) ω
  have hi (i j : Site d n) : Integrable (f i j) μ :=
    ((deviation_cont φ (embed i)).mul (deviation_cont φ (embed j))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hh (ω : Field d) : (fluctuation φ n ω)^2 = ∑ i, ∑ j, f i j ω := by
    unfold fluctuation
    rw [sq,sum_mul]
    exact sum_congr rfl fun _ _ => mul_sum _ _ _
  simp_rw [hh]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hi i j)),
    ← box_pair_sum hn]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum _ (fun j _ => hi i j)]
  exact sum_congr rfl fun j _ => second_deviation hμ (embed i) (embed j)

theorem fluctuation_bound (hμ : BinaryLaw φ C μ) (hc : Summable C) (hz : (∑' h, C h) = 0)
    (hn : 0 < n) : 0 ≤ (∫ ω, (fluctuation φ n ω)^2 ∂μ) / (n:ℝ)^d ∧
      (∫ ω, (fluctuation φ n ω)^2 ∂μ) / (n:ℝ)^d ≤ boundaryLoss C n := by
  refine ⟨div_nonneg (integral_nonneg fun _ => sq_nonneg _) (by positivity),?_⟩
  rw [box_variance hμ hn,mul_div_cancel_left₀ _ (by positivity)]
  exact (le_abs_self _).trans (residual_mass hc hz n)

#print axioms embed
#print axioms deviation
#print axioms fluctuation
#print axioms deviation_cont
#print axioms second_deviation
#print axioms box_variance
#print axioms fluctuation_bound
end Paper1.Closure
end
