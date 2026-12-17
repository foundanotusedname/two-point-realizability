import Pilot.Paper1Closure.BinaryBox

/-! Paper 1, number rigidity. Exact variance of a finitely supported test,
with no assumption on how the stationary binary law was constructed. -/
open MeasureTheory Finset Paper1Full.Resampling
open scoped Classical
noncomputable section
namespace Paper1.Closure.Rigidity
variable {d : ℕ} {C a : Grid d → ℝ} {S H T : Finset (Grid d)}
variable {φ : ℝ} {μ : Measure (Field d)}

def test (φ : ℝ) (S : Finset (Grid d)) (a : Grid d → ℝ) (ω : Field d) :=
  ∑ x ∈ S, a x * deviation φ x ω

theorem test_cont (φ : ℝ) (S : Finset (Grid d)) (a : Grid d → ℝ) :
    Continuous (test φ S a) :=
  continuous_finset_sum S fun x _ => continuous_const.mul (deviation_cont φ x)

theorem test_variance (hμ : BinaryLaw φ C μ) (S : Finset (Grid d)) (a : Grid d → ℝ) :
    (∫ ω, (test φ S a ω)^2 ∂μ) = ∑ x ∈ S, ∑ y ∈ S, (a x * a y) * C (y-x) := by
  letI := hμ.1
  let g := fun (x y : Grid d) (ω : Field d) => (a x * a y) * (deviation φ x ω * deviation φ y ω)
  have hi (x y : Grid d) : Integrable (g x y) μ :=
    (((deviation_cont φ x).mul (deviation_cont φ y)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).const_mul _
  have he (ω : Field d) : (test φ S a ω)^2 = ∑ x ∈ S, ∑ y ∈ S, g x y ω := by
    unfold test
    rw [sq,sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    unfold g
    ring
  simp_rw [he]
  rw [integral_finset_sum _ (fun x _ => integrable_finset_sum _ (fun y _ => hi x y))]
  refine sum_congr rfl fun x _ => ?_
  rw [integral_finset_sum _ (fun y _ => hi x y)]
  refine sum_congr rfl fun y _ => ?_
  unfold g
  rw [integral_const_mul,second_deviation hμ]

theorem offset_test (ha : ∀ x, x ∉ S → a x = 0) (hc : ∀ h, h ∉ H → C h = 0) (x : Grid d) :
    (∑ y ∈ S, (a x * a y) * C (y-x)) = ∑ h ∈ H, C h * (a x * a (x+h)) := by
  let g (y : Grid d) := (a x * a y) * C (y-x)
  calc
    _ = ∑' y, g y := (tsum_eq_sum (s:=S) (f:=g) (fun y hy => by simp [g,ha y hy])).symm
    _ = ∑' h, g (x+h) := ((Equiv.addLeft x).tsum_eq g).symm
    _ = ∑' h, C h * (a x * a (x+h)) := by
      refine tsum_congr fun h => ?_
      unfold g
      rw [add_sub_cancel_left,mul_comm]
    _ = _ := tsum_eq_sum (s:=H) fun h hh => by rw [hc h hh,zero_mul]

theorem shifted_sq (ha : ∀ x, x ∉ T → a x = 0) {h : Grid d}
    (hb : ∀ x, x ∉ T → a (x+h) = 0) :
    (∑ x ∈ T, (a (x+h) - a x)^2) = 2 * (∑ x ∈ T, a x ^ 2) - 2 * (∑ x ∈ T, a x * a (x+h)) := by
  have he : (∑ x ∈ T, a (x+h)^2) = ∑ x ∈ T, a x^2 := by
    calc
      _ = ∑' x, a (x+h)^2 := (tsum_eq_sum (s:=T) (fun x hx => by simp [hb x hx])).symm
      _ = ∑' x, a x^2 := (Equiv.addRight h).tsum_eq (fun x => a x ^ 2)
      _ = _ := tsum_eq_sum (s:=T) fun x hx => by simp [ha x hx]
  calc
    _ = ∑ x ∈ T, (a (x+h)^2 + a x^2 - 2*(a x * a (x+h))) :=
      sum_congr rfl fun x _ => by ring
    _ = _ := by rw [sum_sub_distrib,sum_add_distrib,he,← mul_sum];ring

theorem energy_variance (hμ : BinaryLaw φ C μ) (ha : ∀ x, x ∉ T → a x = 0)
    (hb : ∀ h ∈ H, ∀ x, x ∉ T → a (x+h) = 0) (hc : ∀ h, h ∉ H → C h = 0)
    (hz : (∑' h, C h) = 0) :
    (∫ ω, (test φ T a ω)^2 ∂μ) =
      (1/2:ℝ) * ∑ h ∈ H, -C h * ∑ x ∈ T, (a (x+h) - a x)^2 := by
  have hz' : (∑ h ∈ H, C h) = 0 := (tsum_eq_sum hc).symm.trans hz
  rw [test_variance hμ]
  simp_rw [offset_test ha hc]
  rw [sum_comm]
  let R := ∑ x ∈ T, a x ^ 2
  calc
    _ = (∑ h ∈ H, ∑ x ∈ T, C h * (a x * a (x+h))) - (∑ h ∈ H, C h) * R := by
      rw [hz',zero_mul,sub_zero]
    _ = _ := by
      rw [sum_mul,← sum_sub_distrib,mul_sum]
      refine sum_congr rfl fun h hh => ?_
      rw [← mul_sum,shifted_sq ha (hb h hh)]
      unfold R
      ring

#print axioms test
#print axioms test_cont
#print axioms test_variance
#print axioms offset_test
#print axioms shifted_sq
#print axioms energy_variance
end Paper1.Closure.Rigidity
end
