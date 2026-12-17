import Pilot.Paper1Tail.QuartetIntensity

/-! Uniform positive margin in dimensions three and higher. -/
open Paper1Full.Resampling
noncomputable section
namespace Paper1Tail.QuartetMesh
variable {d : ℕ} {A L : ℝ}

theorem margin (hd : 3 ≤ d) :
    4 * (0.0041 / (1.99:ℝ)^3)^d ≤ (2/3) * (0.00099:ℝ)^d := by
  have he : (0.0041 / (1.99:ℝ)^3)^d ≤ (0.54 * 0.00099:ℝ)^d :=
    pow_le_pow_left₀ (by positivity) (by norm_num) _
  rw [mul_pow] at he
  have hh : (0.54:ℝ)^d ≤ 0.54^3 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hd
  refine (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem cancel_scale {r : ℝ} (hr : 0 < r) (c b A : ℝ) (hb : 0 < b) (d : ℕ) :
    (c*r)^d * (A / ((b*r)^3)^d) = (c/b^3)^d * (A/(r^2)^d) := by
  rw [mul_pow,mul_pow b,mul_pow,div_pow]
  field_simp
  ring

def outgoing (A L : ℝ) (e z : Grid d) := ∑' y, weight A L e z y

def demand (A L : ℝ) (e z : Grid d) := 2 * ((∑' h, weight A L e h z) + (∑' h, weight A L e h (z-e)))

theorem surplus (hd : 3 ≤ d) (hA : 0 ≤ A) {e z : Grid d} (ha : ‖e‖ ≤ 1)
    (hl : 200000 ≤ L) (hr : L ≤ ‖z‖) :
    (0.00099:ℝ)^d / 3 * (A/(‖z‖^2)^d) ≤ outgoing A L e z - demand A L e z := by
  have hh := hl.trans hr
  have hz : 0 < ‖z‖ := by linarith
  have ho := outgoing_lower (h:=z) hA ha hl hr
  have h1 := incoming_upper (e:=e) (y:=z) hA L ha hh rfl
  have h2 := incoming_upper (e:=e) (y:=z-e) hA L (show ‖-e‖ ≤ 1 by rwa [norm_neg]) hh (by abel)
  have he := cancel_scale hz 0.00099 1 A (by norm_num) d
  simp only [one_pow,one_mul,div_one] at he
  rw [he] at ho
  rw [cancel_scale hz 0.0041 1.99 A (by norm_num)] at h1 h2
  have hc := mul_le_mul_of_nonneg_right (margin hd) (by positivity : 0 ≤ A/(‖z‖^2)^d)
  unfold outgoing demand
  linarith

#print axioms margin
#print axioms cancel_scale
#print axioms surplus
end Paper1Tail.QuartetMesh
end
