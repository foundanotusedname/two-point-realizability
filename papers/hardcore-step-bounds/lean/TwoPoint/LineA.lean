import TwoPoint.BandA

/-! Density arithmetic for width 1/3.  delta = d / t, p = (t-d)/(6t).
The cyclic finite-window correction is 21630 p^2 summed over all origins. -/
namespace TP.LineA
open BandA
variable {μ : Law Obs} {d t : Int}
set_option maxHeartbeats 1500000

def poly (d t : Int) := 73150*(d*d) + 14020*(t*d) - 50*(t*t)
def test (n d t : Int) := n*poly d t + 21630*((t-d)*(t-d))

theorem algebra (d t : Int) :
    10*(6*(t*(t-d))) - 110*((t-d)*(t-d)) +
    385*(36*(t*d)) + 2035*(36*(d*d)) = poly d t := by
  simp only [poly,Int.sub_mul,Int.mul_sub,Int.mul_assoc,Int.mul_comm d t]
  omega

theorem obstruction (hm : FiniteLaw μ) (hp : 0 < mass μ)
    (h : balance μ) (hi : invariant μ) (ht : 0 < t)
    (ha : 36*(t*t)*massAt μ = mass μ*(6*(t*(t-d))))
    (hb : ∀ k, 1 ≤ k → k ≤ 10 → 36*(t*t)*B μ k =
       oddMass k (mass μ*((t-d)*(t-d))))
    (hq : ∀ k, 1 ≤ k → k ≤ 10 → 36*(t*t)*Q μ k =
       factor k (mass μ*(36*(t*d))) (mass μ*(36*(d*d)))) :
    0 ≤ poly d t := by
  have u := scaled hm h hi (Int.mul_pos (by decide : (0:Int)<36) (Int.mul_pos ht ht)) ha hb hq
  have e : 0 ≤ mass μ * poly d t := by
    rw [← algebra, Int.mul_add, Int.mul_add, Int.mul_sub,
      Int.mul_left_comm (mass μ) 10, Int.mul_left_comm (mass μ) 110,
      Int.mul_left_comm (mass μ) 385, Int.mul_left_comm (mass μ) 2035]
    exact u
  apply Int.le_of_mul_le_mul_left _ hp
  rwa [Int.mul_zero]

theorem rational_gap (ht : 0 < t) (hd : 0 ≤ d) (h : 0 ≤ poly d t) :
    35023336*t < 10000000000*d := by
  by_cases u : 35023336*t < 10000000000*d
  · exact u
  have a := Int.mul_le_mul_of_nonneg_left (show 10000000000*d ≤ 35023336*t by omega)
    (Int.le_of_lt ht)
  have b := Int.mul_le_mul_of_nonneg_left (show 10000000000*d ≤ 35023336*t by omega) hd
  rw [Int.mul_left_comm t,Int.mul_left_comm t 35023336] at a
  rw [Int.mul_left_comm d,Int.mul_left_comm d 35023336,Int.mul_comm d t] at b
  have c := Int.mul_pos ht ht
  unfold poly at h
  omega

theorem finite_gap (ht : 0 < t) (hd : 0 ≤ d) (h : 0 ≤ test 8192 d t) :
    330*t < 100000*d := by
  by_cases u : 330*t < 100000*d
  · exact u
  have a := Int.mul_le_mul_of_nonneg_left (show 100000*d ≤ 330*t by omega)
    (Int.le_of_lt ht)
  have b := Int.mul_le_mul_of_nonneg_left (show 100000*d ≤ 330*t by omega) hd
  rw [Int.mul_left_comm t,Int.mul_left_comm t 330] at a
  rw [Int.mul_left_comm d,Int.mul_left_comm d 330,Int.mul_comm d t] at b
  have c := Int.mul_pos ht ht
  simp only [test,poly,Int.sub_mul,Int.mul_sub,Int.mul_comm d t] at h
  omega

theorem seam :
    2*(5020 + 2*4840 : Int) + 3*4620 = 2*21630 := by decide

theorem exact_deficit : test 512 0 1 = -3970 := by decide

theorem terminal :
    ¬ ∃ ν : Law Obs, FiniteLaw ν ∧ 0 < mass ν ∧ balance ν ∧ invariant ν ∧
      36*massAt ν = mass ν*6 ∧
      (∀ k, 1 ≤ k → k ≤ 10 → 36*B ν k = oddMass k (mass ν)) ∧
      (∀ k, 1 ≤ k → k ≤ 10 → 36*Q ν k = 0) := by
  rintro ⟨ν,hm,hp,h,hi,ha,hb,hq⟩
  have u := obstruction (d:=0) (t:=1) hm hp h hi (by decide) ha
    (by intro k hk hK; simpa using hb k hk hK)
    (by intro k hk hK; simpa [factor] using hq k hk hK)
  exact (by decide : ¬(0 ≤ poly 0 1)) u

end TP.LineA
