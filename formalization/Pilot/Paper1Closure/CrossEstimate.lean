import Pilot.Paper1Closure.BinaryBox

/-! A uniform quadratic-form bound for signed box sums. It applies in
particular to the signs of the cross terms in the correction matrix. -/
open Paper1.Boxes Paper1Full.Resampling Finset MeasureTheory
noncomputable section
namespace Paper1.Closure
variable {d n : ℕ} {C : Grid d → ℝ} {φ : ℝ} {μ : Measure (Field d)}

theorem row_injection (x : Site d n) : Function.Injective (diff x) := by
  intro y z h
  funext i
  apply Fin.ext
  have he := congrFun h i
  unfold diff at he
  omega

theorem row_bound (hc : Summable C) (x : Site d n) :
    (∑ y : Site d n, |C (diff x y)|) ≤ ∑' z, |C z| := by
  have he : (∑ y : Site d n, |C (diff x y)|) =
      ∑ z ∈ univ.image (diff x), |C z| := (sum_image (f:=fun z => |C z|) (row_injection x).injOn).symm
  rw [he]
  exact hc.abs.sum_le_tsum _ (fun _ _ => abs_nonneg _)

theorem signed_quadratic (hc : Summable C) (u : Site d n → ℝ) (hu : ∀ i, |u i| ≤ 1) :
    (∑ x, ∑ y, u x * u y * C (diff x y)) ≤ (n:ℝ)^d * ∑' z, |C z| := by
  calc
    _ ≤ ∑ _x : Site d n, ∑' z, |C z| := by
      apply sum_le_sum
      intro x _
      apply le_trans _ (row_bound hc x)
      apply sum_le_sum
      intro y _
      apply le_trans (le_abs_self _)
      rw [abs_mul,abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _)
        ((mul_le_mul (hu x) (hu y) (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
    _ = _ := by simp [Site,Fintype.card_fun,nsmul_eq_mul]

def signedSum (φ : ℝ) (u : Site d n → ℝ) (ω : Field d) :=
  ∑ i, u i * deviation φ (embed i) ω

theorem signed_variance (hμ : BinaryLaw φ C μ) (hc : Summable C)
    (u : Site d n → ℝ) (hu : ∀ i, |u i| ≤ 1) :
    (∫ ω, (signedSum φ u ω)^2 ∂μ) ≤ (n:ℝ)^d * ∑' z, |C z| := by
  letI := hμ.1
  let f := fun (i j : Site d n) (ω : Field d) =>
    (u i * u j) * (deviation φ (embed i) ω * deviation φ (embed j) ω)
  have hi (i j : Site d n) : Integrable (f i j) μ :=
    (((deviation_cont φ (embed i)).mul (deviation_cont φ (embed j))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).const_mul _
  have he (ω : Field d) : (signedSum φ u ω)^2 = ∑ i, ∑ j, f i j ω := by
    unfold signedSum
    rw [sq,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _
  simp_rw [he]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hi i j))]
  apply le_trans _ (signed_quadratic hc u hu)
  apply le_of_eq
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum _ (fun j _ => hi i j)]
  refine sum_congr rfl fun j _ => ?_
  unfold f
  rw [integral_const_mul,second_deviation hμ]
  rfl

#print axioms row_injection
#print axioms row_bound
#print axioms signed_quadratic
#print axioms signedSum
#print axioms signed_variance
end Paper1.Closure
end
