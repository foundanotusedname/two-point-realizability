import TwoPoint.Law

/-!
Independent copies of a finite law on binary patterns.  A sample index can
refer to any site of any of the copies.  No geometry or cardinality of the
sample type is used.  Integer moments are unnormalised throughout.
-/
namespace TP.Block

variable {A W P D : Type} {m : Law (A → Bool)} {n : Nat}
abbrev Copies (A : Type) := Nat → A → Bool

def put (x : Copies A) (i : Nat) (y : A → Bool) : Copies A :=
  fun j => if j = i then y else x j

/-- The first n coordinates of a product of identical block laws. -/
def prodLaw (m : Law (A → Bool)) : Nat → Law (Copies A)
  | 0 => fun f => f (fun _ _ => false)
  | k+1 => fun f => prodLaw m k (fun x => m (fun y => f (put x k y)))

theorem finite (hm : FiniteLaw m) (n : Nat) : FiniteLaw (prodLaw m n) := by
  induction n with
  | zero => exact .atom _
  | succ n ih =>
    exact ih.bind (fun x f => m (fun y => f (put x n y))) (fun x => hm.map (put x n))

theorem mass_step (hm : FiniteLaw m) (k : Nat) :
    mass (prodLaw m (k+1)) = mass m * mass (prodLaw m k) :=
  (finite hm k).const (mass m)

theorem prod_mass (hm : FiniteLaw m) (n : Nat) : mass (prodLaw m n) = (mass m)^n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [mass_step hm, ih, Int.pow_succ, Int.mul_comm]

theorem positive (hm : FiniteLaw m) (hp : 0 < mass m) (n : Nat) :
    0 < mass (prodLaw m n) := by
  induction n with
  | zero => exact (show (0 : Int) < 1 by decide)
  | succ n ih => rw [mass_step hm]; exact Int.mul_pos hp ih

theorem right_mul {f : Law A} (hf : FiniteLaw f) (g : A → Int) (a : Int) :
    f (fun x => g x * a) = f g * a := by
  simp only [Int.mul_comm _ a, hf.mul]

/-- Every block has exactly the original law, tested against any statistic. -/
theorem marginal (hm : FiniteLaw m) {i : Nat} (hi : i < n) (f : (A → Bool) → Int) :
    mass m * prodLaw m n (fun x => f (x i)) = mass (prodLaw m n) * m f := by
  induction n with
  | zero => omega
  | succ k ih =>
    rw [mass_step hm]
    change mass m * prodLaw m k (fun x => m (fun y => f (put x k y i))) = _
    by_cases e : i = k
    · simp only [put, if_pos e, (finite hm k).const, Int.mul_comm, Int.mul_assoc, Int.mul_left_comm]
    · simp only [put, if_neg e, hm.const, right_mul (finite hm k)]
      rw [← Int.mul_assoc, ih (by omega)]
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

/-- Arbitrary functions on two different blocks have factorised moments. -/
theorem independent (hm : FiniteLaw m) {i j : Nat} (hi : i < n) (hj : j < n)
    (hne : i ≠ j) (f g : (A → Bool) → Int) :
    (mass m * mass m) * prodLaw m n (fun x => f (x i) * g (x j)) =
      mass (prodLaw m n) * (m f * m g) := by
  induction n with
  | zero => omega
  | succ k ih =>
    rw [mass_step hm]
    change (mass m * mass m) * prodLaw m k
      (fun x => m (fun y => f (put x k y i) * g (put x k y j))) = _
    by_cases e : i = k
    · have q : j < k := by omega
      have d : j ≠ k := by omega
      simp only [put, if_pos e, if_neg d, right_mul hm, (finite hm k).mul]
      rw [Int.mul_assoc, Int.mul_left_comm (mass m) (m f), marginal hm q g]
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    · by_cases d : j = k
      · have q : i < k := by omega
        simp only [put, if_neg e, if_pos d, hm.mul, right_mul (finite hm k)]
        rw [Int.mul_assoc, ← Int.mul_assoc (mass m) _ (m g), marginal hm q f]
        simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      · simp only [put, if_neg e, if_neg d, hm.const, right_mul (finite hm k)]
        rw [← Int.mul_assoc, ih (by omega) (by omega)]
        simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

def read (block : W → Fin n) (pos : W → A) (x : Copies A) : W → Bool :=
  fun i => x (block i).val (pos i)

def sample (m : Law (A → Bool)) (block : W → Fin n) (pos : W → A) : Law (W → Bool) :=
  fun f => prodLaw m n (fun x => f (read block pos x))

theorem sample_finite (hm : FiniteLaw m) (block : W → Fin n) (pos : W → A) :
    FiniteLaw (sample m block pos) := (finite hm n).map (read block pos)

theorem sample_mass (hm : FiniteLaw m) (block : W → Fin n) (pos : W → A) :
    mass (sample m block pos) = (mass m)^n := prod_mass hm n

theorem same_block (hm : FiniteLaw m) (block : W → Fin n) (pos : W → A)
    {i j : W} (h : block i = block j) :
    mass m * sample m block pos (event i j) =
      mass (prodLaw m n) * m (event (pos i) (pos j)) := by
  simp only [sample, event, read, h]
  exact marginal hm (block j).isLt (event (pos i) (pos j))

theorem diff_block (hm : FiniteLaw m) (block : W → Fin n) (pos : W → A)
    {i j : W} (h : block i ≠ block j) :
    (mass m * mass m) * sample m block pos (event i j) =
      mass (prodLaw m n) * (m (fun x => bit (x (pos i))) * m (fun x => bit (x (pos j)))) :=
  independent hm (block i).isLt (block j).isLt (fun e => h (Fin.ext e))
    (fun x => bit (x (pos i))) (fun x => bit (x (pos j)))


/-- Finite mixture over placements of the blocks. -/
def mixture (m : Law (A → Bool)) (μ : Law P) (block : P → W → Fin n)
    (pos : P → W → A) : Law (W → Bool) :=
  fun f => μ (fun t => sample m (block t) (pos t) f)

variable {μ : Law P} {p : Int}

theorem mixture_finite (hm : FiniteLaw m) (hμ : FiniteLaw μ)
    (block : P → W → Fin n) (pos : P → W → A) :
    FiniteLaw (mixture m μ block pos) :=
  hμ.bind _ (fun t => sample_finite hm (block t) (pos t))

theorem mixture_mass (hμ : FiniteLaw μ) (m : Law (A → Bool))
    (block : P → W → Fin n) (pos : P → W → A) :
    mass (mixture m μ block pos) = mass (prodLaw m n) * mass μ :=
  hμ.const (mass (prodLaw m n))

theorem mixture_positive (hm : FiniteLaw m) (hμ : FiniteLaw μ)
    (hm' : 0 < mass m) (hμ' : 0 < mass μ)
    (block : P → W → Fin n) (pos : P → W → A) :
    0 < mass (mixture m μ block pos) := by
  rw [mixture_mass hμ]
  exact Int.mul_pos (positive hm hm' _) hμ'

def Marginals (m : Law (A → Bool)) (p : Int) :=
  ∀ a : A, m (fun x => bit (x a)) = p

theorem mixture_mean (hm : FiniteLaw m) (hμ : FiniteLaw μ)
    (hp : Marginals m p) (block : P → W → Fin n) (pos : P → W → A) (i : W) :
    mass m * mixture m μ block pos (fun x => bit (x i)) = mass (mixture m μ block pos) * p := by
  have ht (t : P) :
      mass m * sample m (block t) (pos t) (fun x => bit (x i)) = mass (prodLaw m n) * p := by
    rw [← hp (pos t i)]
    exact marginal hm (block t i).isLt (fun x => bit (x (pos t i)))
  rw [mixture_mass hμ, mixture, ← hμ.mul]
  simp only [ht, hμ.const, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]

/-- Unnormalised probability that the two sample sites fall in one block. -/
def common (μ : Law P) (block : P → W → Fin n) (i j : W) : Int :=
  μ (fun t => if block t i = block t j then 1 else 0)

def covNum (M p u : Int) := M * u - p * p

theorem conditioned (hm : FiniteLaw m) (hp : Marginals m p)
    (block : W → Fin n) (pos : W → A) (i j : W) (u : Int)
    (hu : block i = block j → m (event (pos i) (pos j)) = u) :
    (mass m * mass m) * sample m block pos (event i j) =
      mass (prodLaw m n) * (p*p + covNum (mass m) p u *
        (if block i = block j then 1 else 0)) := by
  by_cases e : block i = block j
  · rw [Int.mul_assoc, same_block hm block pos e, hu e, if_pos e, Int.mul_one,
        Int.mul_left_comm (mass m) (mass (prodLaw m n))]
    have r : p*p + covNum (mass m) p u = mass m * u := by unfold covNum; omega
    rw [r]
  · rw [diff_block hm block pos e, hp, hp, if_neg e, Int.mul_zero, Int.add_zero]

/-- With M = mass m, F = mass μ, the normalised result is
    p²/M² + (common/F) (u/M - p²/M²). -/
theorem mixture_pair (hm : FiniteLaw m) (hμ : FiniteLaw μ) (hp : Marginals m p)
    (block : P → W → Fin n) (pos : P → W → A) (i j : W) (u : Int)
    (hu : ∀ t, block t i = block t j → m (event (pos t i) (pos t j)) = u) :
    (mass m * mass m) * mixture m μ block pos (event i j) =
      mass (prodLaw m n) * (p*p*mass μ + covNum (mass m) p u * common μ block i j) := by
  rw [mixture, ← hμ.mul]
  have ht (t : P) := conditioned hm hp (block t) (pos t) i j u (hu t)
  simp only [ht, hμ.mul, hμ.plus, hμ.const, common, Int.mul_assoc]

def mixedKernel (M p : Int) (μ : Law P) (block : P → W → Fin n)
    (u : W → W → Int) : Kernel W := fun i j =>
  (p*p*mass μ + covNum M p (u i j) * common μ block i j, mass μ * (M*M))

theorem construct (hm : FiniteLaw m) (hμ : FiniteLaw μ)
    (hm' : 0 < mass m) (hμ' : 0 < mass μ) (hp : Marginals m p)
    (block : P → W → Fin n) (pos : P → W → A) (u : W → W → Int)
    (hu : ∀ i j t, block t i = block t j → m (event (pos t i) (pos t j)) = u i j) :
    RealizableOn W (mixedKernel (mass m) p μ block u) := by
  refine ⟨_, mixture_finite hm hμ block pos, mixture_positive hm hμ hm' hμ' block pos, ?_⟩
  intro i j
  refine ⟨Int.mul_pos hμ' (Int.mul_pos hm' hm'), ?_⟩
  simp only [mixedKernel, Int.mul_assoc (mass μ) (mass m * mass m),
    mixture_pair hm hμ hp block pos i j (u i j) (hu i j), mixture_mass hμ]
  simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]

/-- Displacements can be elements of any type D. Only pairs appearing in
one block have to preserve displacement. -/
theorem by_displacement (hm : FiniteLaw m) (hμ : FiniteLaw μ)
    (hm' : 0 < mass m) (hμ' : 0 < mass μ) (hp : Marginals m p)
    (block : P → W → Fin n) (pos : P → W → A) (delta : W → W → D)
    (within : A → A → D) (u : D → Int)
    (hu : ∀ a b, m (event a b) = u (within a b))
    (hd : ∀ i j t, block t i = block t j → within (pos t i) (pos t j) = delta i j) :
    RealizableOn W (mixedKernel (mass m) p μ block (fun i j => u (delta i j))) := by
  apply construct hm hμ hm' hμ' hp block pos
  intro i j t eq
  rw [hu, hd i j t eq]


/-- List enumeration of phase choices. Repetitions carry their multiplicity. -/
def uniform : List P → Law P
  | [] => fun _ => 0
  | t::ts => fun f => f t + uniform ts f

theorem uniform_finite (t : P) (ts : List P) : FiniteLaw (uniform (t::ts)) := by
  induction ts generalizing t with
  | nil =>
    have e : uniform [t] = fun f => f t := by funext f; simp [uniform]
    rw [e]
    exact .atom _
  | cons s ss ih => exact .add (.atom t) (ih s)

theorem uniform_mass (ts : List P) : mass (uniform ts) = ts.length := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change 1 + mass (uniform ts) = _
    rw [ih, List.length_cons]
    omega

theorem uniform_count (ts : List P) (block : P → W → Fin n) (i j : W) :
    common (uniform ts) block i j =
      ((ts.filter (fun t => block t i == block t j)).length : Int) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change (if block t i = block t j then 1 else 0) + common (uniform ts) block i j = _
    rw [ih, List.filter_cons]
    by_cases h : block t i = block t j
    · simp [h, Int.add_comm]
    · simp [h]

theorem uniform_construct (hm : FiniteLaw m) (hm' : 0 < mass m)
    (hp : Marginals m p) (t : P) (ts : List P)
    (block : P → W → Fin n) (pos : P → W → A) (u : W → W → Int)
    (hu : ∀ i j s, block s i = block s j → m (event (pos s i) (pos s j)) = u i j) :
    RealizableOn W (fun i j =>
      (p*p*((t::ts).length : Int) + covNum (mass m) p (u i j) *
        (((t::ts).filter (fun s => block s i == block s j)).length : Int),
       ((t::ts).length : Int) * (mass m * mass m))) := by
  have ht : 0 < mass (uniform (t::ts)) := by rw [uniform_mass, List.length_cons]; omega
  have r := construct hm (uniform_finite t ts) hm' ht hp block pos u hu
  unfold mixedKernel at r
  simp only [uniform_mass, uniform_count] at r
  exact r

end TP.Block
