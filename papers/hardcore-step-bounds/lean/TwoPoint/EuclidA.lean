import TwoPoint.Law

/-! Integer, common-denominator verification of the mass iteration, the
intersection correction, and exact algebra of the retention probabilities. -/
namespace TP.EuclidA

variable {K V D M A B X Y P Q I : Int}

/-- V = core mass, B = mass ceiling, M/D bounds E min,
I is the lower bound for the integral of the convolution inside the core.
Masses are integer grid units. -/
def Budget (B V M D I : Int) :=
  D*B*V + M*(B*B-I) ≤ D*B*B

theorem preserve (hb : 0 < B) (hd : 0 < D) (hm : 0 ≤ M)
    (hx : 0 ≤ X) (h : X ≤ B) (hi : I ≤ A)
    (upd : D*B*(Y-V) ≤ M*(X*X-A))
    (cert : Budget B V M D I) : Y ≤ B := by
  have hh := Int.mul_le_mul_of_nonneg_left h hx
  have hk := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hb)
  have he := Int.mul_le_mul_of_nonneg_left (show X*X-A ≤ B*B-I by omega) hm
  unfold Budget at cert
  rw [Int.mul_sub] at upd
  apply Int.le_of_mul_le_mul_left _ (Int.mul_pos hd hb)
  omega

theorem iterate (hb : 0 < B) (hd : 0 < D) (hm : 0 ≤ M)
    (cert : Budget B V M D I) (x a : Nat → Int)
    (h₀ : x 0 ≤ B) (hp : ∀ i, 0 ≤ x i) (hi : ∀ i, I ≤ a i)
    (upd : ∀ i, D*B*(x (i+1)-V) ≤ M*(x i*x i-a i)) :
    ∀ n, x n ≤ B := by
  intro n
  induction n with
  | zero => exact h₀
  | succ i ih => exact preserve hb hd hm (hp i) ih (hi i) (upd i) cert

/-- The one-step excess over the linear approximation is bounded by
the quadratic term. F = P/Q, z = X/B, m = M/D. -/
theorem reciprocal (hq : 0 < Q) (hb : 0 < B) (hd : 0 < D) (hm : 0 ≤ M)
    (hx : 0 ≤ X) (he : Q*(M*X) ≤ P*(D*B+M*X)) :
    Q*((D*B)*(M*X) - (M*X)*(M*X)) ≤ P*((D*B)*(D*B)) := by
  let r := D*B
  let s := M*X
  have hr : 0 < r := Int.mul_pos hd hb
  have hs : 0 ≤ s := Int.mul_nonneg hm hx
  have h : Q*s ≤ P*(r+s) := he
  have k := Int.mul_le_mul_of_nonneg_right h (Int.mul_nonneg (Int.le_of_lt hr) (Int.le_of_lt hr))
  have u := Int.mul_nonneg (Int.le_of_lt hq) (Int.mul_nonneg hs (Int.mul_nonneg hs hs))
  change Q*(r*s-s*s) ≤ P*(r*r)
  apply Int.le_of_mul_le_mul_left _ (show 0 < r+s by omega)
  clear he
  ipoly

/-- If a joint density is J/E before direct blocking, then the
prescribed direct deletion rate (J-E)/J recovers exactly E/E. -/
theorem compensate {J E : Int} (_hj : 0 < J) (he : 0 < E) (hu : E ≤ J) :
    0 ≤ J-E ∧ J-E < J ∧ (J-(J-E))*J = J*E := by
  refine ⟨by omega,by omega,?_⟩
  rw [show J-(J-E)=E by omega,Int.mul_comm]

/-- Finite sums and the exponential generating function comparison.
If c_(j+1) ≤ m c_j then the first n+1 terms satisfy the same upper
bound by the geometric series, in numerator units. -/
def part (c : Nat → Int) : Nat → Int
  | 0 => c 0
  | n+1 => part c n + c (n+1)

theorem mgf_majorant (c : Nat → Int) (h : ∀ j, D * c (j+1) ≤ M * c j)
    (n : Nat) : D*(part c (n+1) - c 0) ≤ M * part c n := by
  induction n with
  | zero =>
    have e := h 0
    simp only [part,Int.mul_sub,Int.mul_add]
    omega
  | succ i ih =>
    have e := h (i+1)
    rw [part,part]
    rw [part] at ih
    simp only [Int.mul_sub,Int.mul_add] at ih ⊢
    omega

theorem integrated_upper (hcore : A ≤ I + K)
    (hh : M*(B*B-A) - K ≤ D*B*(B-V)) (hm : 0 ≤ M) :
    D*B*V + M*(B*B-I) ≤ D*B*B + (M+1)*K := by
  have w := Int.mul_le_mul_of_nonneg_left hcore hm
  simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.one_mul] at w hh ⊢
  omega

/-- k gives the cutoff T = log k. L/E is an upper bound for T.
r = V/B = k*w / ((k-1)*100000). A/F is a lower bound on the
normalized triangle integral. We scale unit masses by F. -/
def Certificate (k w L E A F : Int) : Prop :=
  let b := (k-1)*100000
  let v := k*w
  let m := (k*k-4*k+3)*E+2*L
  let d := 2*(k-1)*(k-1)*E
  1 < k ∧ 0 < E ∧ 0 < F ∧ 0 < v ∧ v < b ∧ 0 ≤ m ∧ 2*m < d ∧
    Budget (b*F) (v*F) m d (A*F*v*v) ∧
    100000*(k-1)*(v*F) = w*k*(b*F)

instance (k w L E A F : Int) : Decidable (Certificate k w L E A F) := by
  unfold Certificate Budget
  infer_instance

theorem any_dimension : Certificate 8 52536 2079441542 1000000000 0 1 := by decide
theorem plane : Certificate 10 63358 2302585094 1000000000 58650 100000 := by decide
theorem space : Certificate 9 60371 2197224578 1000000000 15 32 := by decide

end TP.EuclidA
