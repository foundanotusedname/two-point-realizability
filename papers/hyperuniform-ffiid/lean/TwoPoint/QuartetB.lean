import TwoPoint.CriticalB

/-! Cleared-denominator checks of the signed cluster construction.
Test weights are arbitrary integers, with no restrictions on the number
of disjoint clusters or on the observation window. -/
namespace TP.QuartetB
open Block CriticalB

def D (a b : Int) := (a-b)*(a-b)
def charge (a b c d : Int) := a+b-c-d

theorem quartet (a b c d : Int) :
    charge a b c d * charge a b c d =
      D a c + D a d + D b c + D b d - D a b - D c d := by
  unfold charge D
  ipoly

theorem raw_pair (a b : Int) :
    D a b = charge a 0 b 0 * charge a 0 b 0 := by
  simp [D,charge]

theorem balanced (a : Int) : charge a a a a = 0 := by unfold charge; omega

def spin (b : Bool) := 2 * bit b - 1
def stat (a b c d : Int) (x : Bool → Bool) :=
  a * spin (x true) + b * spin (x true) + c * spin (x false) + d * spin (x false)

theorem zero_mean (a b c d : Int) : coin (stat a b c d) = 0 := by
  simp only [coin,stat,spin,bit,if_true,Bool.false_eq_true,if_false,
    Bool.not_true,Bool.not_false]
  omega

theorem moment (a b c d : Int) :
    coin (fun x => stat a b c d x * stat a b c d x) =
      mass coin * (D a c + D a d + D b c + D b d - D a b - D c d) := by
  rw [← quartet,coin_mass]
  have p : stat a b c d (fun x => x) = charge a b c d := by
    simp [stat,charge,spin,bit]; omega
  have q : stat a b c d (fun x => !x) = -charge a b c d := by
    simp [stat,charge,spin,bit]; omega
  simp only [coin,p,q,Int.neg_mul_neg]
  omega

/-- Polarization also tests off-diagonal covariance at arbitrary sites. -/
theorem polar (a b c d i j k l : Int) :
    charge (a+i) (b+j) (c+k) (d+l) * charge (a+i) (b+j) (c+k) (d+l) -
    charge a b c d * charge a b c d - charge i j k l * charge i j k l =
    2 * (charge a b c d * charge i j k l) := by
  rw [twice]
  unfold charge
  ipoly

variable {W P : Type} {n : Nat} {μ : Law P}

def kernel (μ : Law P) (b : P → W → Fin n) (s : P → W → Bool) : Kernel W :=
  fun i j => (μ (fun t => oriented b s t i j),4*mass μ)

/-- Arbitrary cluster labels b and arbitrary signs s, including same-sign
distinct sites in a quartet. No constraint that endpoints be observed. -/
theorem finite_output (hf : FiniteLaw μ) (hp : 0 < mass μ)
    (b : P → W → Fin n) (s : P → W → Bool) :
    RealizableOn W (kernel μ b s) := by
  have hc : 0 < mass coin := by decide
  refine ⟨_, mixture_finite coin_law hf b s,
    mixture_positive coin_law hf hc hp b s,?_⟩
  intro i j
  refine ⟨Int.mul_pos (by decide) hp,?_⟩
  have e : 4*mixture coin μ b s (event i j) =
      mass (prodLaw coin n) * μ (fun t => oriented b s t i j) := by
    unfold mixture
    rw [← hf.mul]
    simp only [endpoints,hf.mul]
  unfold kernel
  dsimp only
  rw [Int.mul_comm 4,Int.mul_assoc,e,mixture_mass hf]
  ac_rfl

theorem marginal (hf : FiniteLaw μ) (b : P → W → Fin n) (s : P → W → Bool) (i : W) :
    2 * mixture coin μ b s (fun x => bit (x i)) = mass (mixture coin μ b s) := by
  simpa only [coin_mass,Int.mul_one] using mixture_mean coin_law hf coin_mean b s i

theorem cross (b : P → W → Fin n) (s : P → W → Bool) (t : P) (i j : W) :
    oriented b s t i j = 1 +
      (if b t i = b t j then spin (s t i) * spin (s t j) else 0) := by
  unfold oriented
  by_cases h : b t i = b t j
  · rw [if_pos h,if_pos h]
    cases s t i <;> cases s t j <;> decide
  · simp [h]

theorem exact_binary (hf : FiniteLaw μ) (hp : 0 < mass μ)
    (b : P → W → Fin n) (s : P → W → Bool)
    (K : W → W → Int)
    (h : ∀ i j, μ (fun t => if b t i = b t j then spin (s t i)*spin (s t j) else 0) =
      K i j) :
    RealizableOn W (fun i j => (mass μ + K i j,4*mass μ)) := by
  have e : kernel μ b s = (fun i j => (mass μ + K i j,4*mass μ)) := by
    funext i j
    simp only [kernel,cross,hf.plus,hf.const,Int.one_mul,h]
  rw [← e]
  exact finite_output hf hp b s

/-- Integer masses after scaling. Two independent copies per accepted
supplementary request, versus one copy per successful old edge. -/
theorem cancel (old incoming target used : Int)
    (h : old + incoming ≤ target) (k : used ≤ target) :
    let pairs := target - incoming - old
    let extras := target - used
    0 ≤ pairs ∧ 0 ≤ extras ∧
    2*old + 2*incoming + 2*pairs - (2*used + 2*extras) = 0 := by
  dsimp only
  omega

/-- An exact identity for the two signed displacements per ordered
long side. The input m is the table of quartet weights for this side. -/
theorem incoming (m : Int → Int) (v e z : Int)
    (sym : ∀ u, m (v-e-u) = m u) :
    m z + m (z-e) + m (v-z) + m (v-e-z) = 2*(m z + m (z-e)) := by
  have h := sym (z-e)
  rw [show v-e-(z-e)=v-z by omega] at h
  rw [h,sym z]
  omega

/-- Exact count of the spectral mass left over at unit wave normalization. -/
theorem weight (pairs groups : Int) :
    2*(pairs+4*groups-groups-groups) = 2*pairs+4*groups := by omega

end TP.QuartetB
