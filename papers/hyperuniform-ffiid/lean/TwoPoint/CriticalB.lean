import TwoPoint.Block

/-! Oriented matchings, integer torus totals, rectangular differences.
The random matching is allowed to have edges leaving the observation window. -/
namespace TP.CriticalB
open Block

def coin : Law (Bool → Bool) :=
  fun g => g (fun a => a) + g (fun a => !a)

theorem coin_law : FiniteLaw coin := .add (.atom _) (.atom _)
theorem coin_mass : mass coin = 2 := by decide
theorem coin_mean : Marginals coin 1 := by
  intro a
  cases a <;> decide

variable {n : Nat} {W P : Type} {μ : Law P}
def oriented (b : P → W → Fin n) (s : P → W → Bool) (t : P) (i j : W) : Int :=
  if b t i = b t j then (if s t i = s t j then 2 else 0) else 1

theorem endpoints (b : P → W → Fin n) (s : P → W → Bool) (t : P) (i j : W) :
    4 * sample coin (b t) (s t) (event i j) =
      mass (prodLaw coin n) * oriented b s t i j := by
  have h := conditioned coin_law coin_mean (b t) (s t) i j
    (coin (event (s t i) (s t j))) (fun _ => rfl)
  rw [coin_mass, show (2:Int)*2 = 4 by decide] at h
  rw [h]
  unfold oriented
  by_cases e : b t i = b t j
  · rw [if_pos e, if_pos e]
    cases s t i <;> cases s t j <;> rfl
  · rw [if_neg e,if_neg e,Int.mul_zero,Int.add_zero,Int.one_mul]

def edgeMass (μ : Law P) (b : P → W → Fin n) (i j : W) :=
  common μ b i j

/-- i and j may denote repeated observations of the same vertex.
If i and j are different vertices and share a coin then their signs differ. -/
theorem oriented_window (hf : FiniteLaw μ) (hp : 0 < mass μ)
    (b : P → W → Fin n) (s : P → W → Bool)
    (same : W → W → Bool)
    (hs : ∀ i j t, same i j = true → b t i = b t j ∧ s t i = s t j)
    (ho : ∀ i j t, same i j = false → b t i = b t j → s t i ≠ s t j) :
    RealizableOn W (fun i j =>
      (if same i j then 2*mass μ else mass μ - edgeMass μ b i j, 4*mass μ)) := by
  have hc : 0 < mass coin := by decide
  refine ⟨_, mixture_finite coin_law hf b s,mixture_positive coin_law hf hc hp b s,?_⟩
  intro i j
  refine ⟨Int.mul_pos (by decide) hp,?_⟩
  have e : 4*mixture coin μ b s (event i j) =
      mass (prodLaw coin n) * μ (fun t => oriented b s t i j) := by
    unfold mixture
    rw [← hf.mul]
    simp only [endpoints,hf.mul]
  change (4*mass μ) * mixture coin μ b s (event i j) = mass (mixture coin μ b s) *
    (if same i j then 2*mass μ else mass μ - edgeMass μ b i j)
  rw [Int.mul_comm 4, Int.mul_assoc, e,mixture_mass hf]
  have k : μ (fun t => oriented b s t i j) =
      (if same i j then 2*mass μ else mass μ - edgeMass μ b i j) := by
    cases g : same i j with
    | true =>
      have h (t : P) : oriented b s t i j = 2 := by
        simp only [oriented,(hs i j t g).1,(hs i j t g).2, if_true]
      simp only [h,hf.const,if_true]
    | false =>
      have h (t : P) : oriented b s t i j =
          1 + (-1)*(if b t i = b t j then 1 else 0) := by
        by_cases r : b t i = b t j
        · simp [oriented,r,ho i j t g r]
        · simp [oriented,r]
      simp only [h,hf.plus,hf.mul,hf.const,edgeMass,common,Bool.false_eq_true,if_false]
      simp only [Int.one_mul,Int.neg_mul,Int.sub_eq_add_neg]
  rw [k]
  ac_rfl

def mag (z : Int) := if z < 0 then -z else z
theorem bracket (z : Int) : -mag z ≤ z ∧ z ≤ mag z := by
  unfold mag
  split <;> omega

variable {T : P → Int} {q a : Int}

theorem fixed_center (hf : FiniteLaw μ) (T : P → Int) (q a z : Int) (hq : 0 < q) :
    mass μ * mag (q*z-a) ≤ q * μ (fun x => mag (T x-z)) +
      mag (q * μ T - a * mass μ) := by
  have top := hf.mono T (fun x => z + mag (T x-z)) (fun x => by
    dsimp only
    have u := bracket (T x-z)
    omega)
  have bot := hf.mono (fun x => z + (-1)*mag (T x-z)) T (fun x => by
    dsimp only
    have u := bracket (T x-z)
    omega)
  rw [hf.plus,hf.const] at top
  rw [hf.plus,hf.const,hf.mul] at bot
  have hi := Int.mul_le_mul_of_nonneg_left top (Int.le_of_lt hq)
  have lo := Int.mul_le_mul_of_nonneg_left bot (Int.le_of_lt hq)
  rw [Int.mul_add,← Int.mul_assoc q z] at hi
  rw [Int.mul_add,← Int.mul_assoc q z,Int.neg_mul,Int.one_mul,Int.mul_neg] at lo
  have v := bracket (q * μ T - a * mass μ)
  unfold mag at *
  rw [Int.mul_comm (mass μ)]
  split <;> simp only [Int.neg_mul,Int.sub_mul] <;> omega

def twins (μ : Law P) (T : P → Int) :=
  μ (fun y => μ (fun x => mag (T x-T y)))

/-- An integer-valued total on a finite probability space. If its
target a/q stays at distance ≥ k/q from every integer, the bias and
two-copy fluctuation cannot simultaneously be small. -/
theorem quantization (hf : FiniteLaw μ) (T : P → Int) (hq : 0 < q) (k : Int)
    (gap : ∀ z : Int, k ≤ mag (q*z-a)) :
    mass μ * mass μ * k ≤ q * twins μ T + mag (q * μ T - a * mass μ) * mass μ := by
  have hn : 0 ≤ mass μ := by
    have h := hf.mono (fun _ => 0) (fun _ => 1) (fun _ => by show (0:Int) ≤ 1; decide)
    rw [hf.const,Int.zero_mul] at h
    exact h
  have h := hf.mono (fun _ => mass μ * k)
    (fun y => q * μ (fun x => mag (T x-T y)) + mag (q * μ T - a * mass μ))
    (fun y => Int.le_trans (Int.mul_le_mul_of_nonneg_left (gap (T y)) hn)
      (fixed_center hf T q a (T y) hq))
  rw [hf.const,hf.plus,hf.mul,hf.const] at h
  unfold twins
  rw [Int.mul_right_comm]
  exact h

theorem odd_box (hf : FiniteLaw μ) (T : P → Int) (v : Int) (hv : v % 2 = 1) :
    mass μ * mass μ ≤ 2 * twins μ T + mag (2 * μ T - v * mass μ) * mass μ := by
  have h := quantization (a:=v) (q:=2) hf T (by decide) 1 (fun z => by
    unfold mag
    split <;> omega)
  simpa only [Int.mul_one] using h

/-- The mixed difference of the volume of the 2^d neighbouring tori is 1.
The recursive formulation also tracks finite, dimension-dependent error. -/
def Near (q a e : Int) := ∃ z : Int, -e ≤ q*z-a ∧ q*z-a ≤ e

theorem diff {b e : Int} (h : Near q a e) (k : Near q b e) : Near q (b-a) (2*e) := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,hy⟩ := k
  refine ⟨y-x,?_⟩
  rw [Int.mul_sub]
  omega

def sizes : List Int → Int → Int → Int → Prop
  | [], q, a, e => Near q a e
  | r::rs, q, a, e => sizes rs q (a*r) e ∧ sizes rs q (a*(r+1)) e

theorem rectangle (s : List Int) (q a e : Int) (h : sizes s q a e) :
    Near q a (2^s.length * e) := by
  induction s generalizing a with
  | nil => simpa [sizes] using h
  | cons r rs ih =>
    rw [sizes] at h
    have v := diff (ih _ h.1) (ih _ h.2)
    rw [Int.mul_add,Int.mul_one,show a*r+a-a*r = a by omega] at v
    rw [List.length_cons,Int.pow_succ,Int.mul_comm _ 2,Int.mul_assoc]
    exact v

theorem incompatible (s : List Int) (q a e : Int)
    (lo : 2^s.length * e < a) (hi : 2^s.length * e < q-a)
    (_ha : 0 < a) (_hb : a < q) : ¬ sizes s q a e := by
  intro h
  obtain ⟨z,hz⟩ := rectangle _ _ _ _ h
  by_cases k : z ≤ 0
  · have v := Int.mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ q by omega) k
    omega
  · have v := Int.mul_le_mul_of_nonneg_left (show 1 ≤ z by omega) (show 0 ≤ q by omega)
    omega

/- One dependent rounding step. Input fractions x/D,y/D lie
strictly inside (0,1); only the touched pair can lose covariance. -/
def A (D x y : Int) := min (D-x) y
def B (D x y : Int) := min x (D-y)

def pairLaw (x y a b : Int) : Law (Int × Int) :=
  fun f => b*f (x+a,y-a) + a*f (x-b,y+b)

theorem viable {D x y : Int} (hx : 0 < x) (hx' : x < D)
    (hy : 0 < y) (hy' : y < D) :
    let a := A D x y
    let b := B D x y
    0 < a ∧ 0 < b ∧
    (0 ≤ x+a ∧ x+a ≤ D ∧ 0 ≤ y-a ∧ y-a ≤ D ∧ (x+a = D ∨ y-a = 0)) ∧
    (0 ≤ x-b ∧ x-b ≤ D ∧ 0 ≤ y+b ∧ y+b ≤ D ∧ (x-b = 0 ∨ y+b = D)) := by
  unfold A B
  dsimp only
  omega

theorem rounding (x y a b : Int) (ha : 0 < a) (hb : 0 < b) :
    let ν := pairLaw x y a b
    FiniteLaw ν ∧ 0 < mass ν ∧ mass ν = a+b ∧
    ν Prod.fst = mass ν*x ∧ ν Prod.snd = mass ν*y ∧
    ν (fun z => z.1*z.2) = mass ν*(x*y-a*b) ∧
    ν (fun z => z.1*z.1) = mass ν*(x*x+a*b) ∧
    ν (fun z => z.2*z.2) = mass ν*(y*y+a*b) ∧
    x+a+(y-a) = x+y ∧ x-b+(y+b) = x+y := by
  dsimp only
  refine ⟨.add (.scale b (by omega) (.atom (x+a,y-a)))
    (.scale a (by omega) (.atom (x-b,y+b))),?_⟩
  simp only [mass,pairLaw,Int.mul_one]
  ipoly

theorem increment (x y a b u v : Int) :
    pairLaw x y a b (fun z => (u*z.1+v*z.2)*(u*z.1+v*z.2)) =
      (a+b)*((u*x+v*y)*(u*x+v*y)+a*b*((u-v)*(u-v))) := by
  simp only [pairLaw]
  ipoly

theorem two_point_loss (x y a b : Int) (ha : 0 < a) (hb : 0 < b) :
    pairLaw x y a b (fun z => z.1*z.2) < mass (pairLaw x y a b)*(x*y) := by
  obtain ⟨_,h,_,_,_,eq,_⟩ := rounding x y a b ha hb
  rw [eq]
  exact Int.mul_lt_mul_of_pos_left (by have := Int.mul_pos ha hb; omega) h

end TP.CriticalB
