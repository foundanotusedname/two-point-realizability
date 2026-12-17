import TwoPoint.Block

namespace TP.ResidueB1
open Block
variable {q p m D : Int}

-- numerator of t(1-t) on denominator D^2
def cost (D t : Int) := t*(D-t)

theorem merge (D x y : Int) :
    cost D x + cost D y - cost D (x+y) = 2*x*y := by
  unfold cost
  try rw [twice]
  ipoly

theorem wrap (D x y : Int) :
    cost D x + cost D y - cost D (x+y-D) = 2*(D-x)*(D-y) := by
  unfold cost
  try rw [twice]
  ipoly

def addMod (D x y : Int) := if x+y < D then x+y else x+y-D

theorem strict_merge {x y : Int} (hx : 0 ≤ x) (hX : x < D)
    (hy : 0 ≤ y) (hY : y < D) :
    0 ≤ addMod D x y ∧ addMod D x y < D ∧
    cost D (addMod D x y) ≤ cost D x + cost D y ∧
    (cost D (addMod D x y) = cost D x + cost D y ↔ x = 0 ∨ y = 0) := by
  unfold addMod
  split
  · have e := merge D x y
    by_cases h : x = 0 ∨ y = 0
    · rcases h with h|h <;> simp [h,cost] <;> omega
    · have := Int.mul_pos (show 0 < x by omega) (show 0 < y by omega)
      rw [Int.mul_assoc] at e
      omega
  · have e := wrap D x y
    have := Int.mul_pos (show 0 < D-x by omega) (show 0 < D-y by omega)
    rw [Int.mul_assoc] at e
    omega

def residue (D : Int) : List Int → Int
  | [] => 0
  | x::xs => addMod D x (residue D xs)

def energy (D : Int) : List Int → Int
  | [] => 0
  | x::xs => cost D x + energy D xs

def active : List Int → Nat
  | [] => 0
  | x::xs => (if x=0 then 0 else 1) + active xs

theorem phases (hd : 0 < D) (l : List Int) (h : ∀ x ∈ l, 0 ≤ x ∧ x < D) :
    0 ≤ residue D l ∧ residue D l < D ∧
    cost D (residue D l) ≤ energy D l ∧
    (cost D (residue D l) = energy D l → active l ≤ 1 ∧
      (residue D l = 0 ↔ active l = 0)) := by
  induction l with
  | nil => simp [residue,energy,active,cost,hd]
  | cons x xs ih =>
    obtain ⟨hx,hX⟩ := h x (by simp)
    obtain ⟨hy,hY,he,hact⟩ := ih (fun z hz => h z (by simp [hz]))
    obtain ⟨a,b,c,k⟩ := strict_merge hx hX hy hY
    rw [residue,energy,active]
    refine ⟨a,b,by omega,?_⟩
    intro eq
    have u := hact (by omega)
    rcases k.mp (by omega) with v|v
    · simp only [v,if_true,addMod,Int.zero_add,if_pos hY]
      omega
    · rw [v,addMod,Int.add_zero,if_pos hX]
      split <;> omega

theorem minimal_phase (hd : 0 < D) (l : List Int) (h : ∀ x ∈ l, 0 ≤ x ∧ x < D)
    (hne : residue D l ≠ 0) (he : energy D l = cost D (residue D l)) : active l = 1 := by
  have v := (phases hd l h).2.2.2 he.symm
  omega

-- Centered lattice variable y=r+D*k.
theorem lattice (D r k : Int) :
    (D*k+r)*(D*k+r) - (2*r-D)*(D*k+r) - cost D r =
      D*D*(k*(k+1)) := by
  unfold cost
  try rw [twice]
  ipoly

theorem lattice_lower (D r k : Int) :
    cost D r + (2*r-D)*(D*k+r) ≤ (D*k+r)*(D*k+r) := by
  have v : 0 ≤ k*(k+1) := by
    by_cases h : 0 ≤ k
    · exact Int.mul_nonneg h (by omega)
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have e := lattice D r k
  have t : 0 ≤ D*D := by
    by_cases h : 0 ≤ D
    · exact Int.mul_nonneg h h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have := Int.mul_nonneg t v
  omega

theorem centered_bound {Ω : Type} {μ : Law Ω} (hf : FiniteLaw μ)
    (Y : Ω → Int) (r D : Int) (hy : μ Y = 0)
    (hz : ∀ x, ∃ k : Int, Y x = D*k+r) :
    cost D r * mass μ ≤ μ (fun x => Y x*Y x) := by
  have v := hf.mono (fun x => cost D r + (2*r-D)*Y x) (fun x => Y x*Y x)
    (fun x => by
      obtain ⟨k,hk⟩ := hz x
      dsimp only
      rw [hk]
      exact lattice_lower _ _ _)
  simpa only [hf.plus,hf.const,hf.mul,hy,Int.mul_zero,Int.add_zero] using v

theorem gap_identity (m q p : Int) :
    cost (m*q) p - m * cost q p = (m-1)*(p*p) := by
  unfold cost
  try rw [twice]
  ipoly

theorem gap (hm : 1 < m) (hp : 0 < p) (q : Int) :
    m*cost q p < cost (m*q) p := by
  have := Int.mul_pos (show 0 < m-1 by omega) (Int.mul_pos hp hp)
  have e := gap_identity m q p
  omega

theorem no_constant_phase {Ω : Type} {μ : Law Ω} (hf : FiniteLaw μ)
    (hmass : 0 < mass μ) (Y : Ω → Int) (hm : 1 < m) (hp : 0 < p)
    (hy : μ Y = 0) (hz : ∀ x, ∃ k : Int, Y x = (m*q)*k+p)
    (he : μ (fun x => Y x*Y x) = m*cost q p*mass μ) : False := by
  have a := centered_bound hf Y p (m*q) hy hz
  have b := Int.mul_lt_mul_of_pos_right (gap hm hp q) hmass
  omega

theorem balance (size out incoming q k : Int)
    (h : out - incoming = size + q*k) : size - out + incoming = q*(-k) := by
  rw [Int.mul_neg]
  omega

theorem shell_step (size r q k : Int) (hs : q ≤ size) (_hq : 0 < q)
    (_hr : 0 < r) (hR : r < q) (e : size = q*k+r) :
    0 ≤ size-r ∧ size-r = q*k ∧ 0 < q-r ∧ r+(q-r) = q := by omega

theorem correct (t b c u s : Int) (h : c*u = s*t - (s-c)*b) :
    c*u + (s-c)*b = s*t := by omega

-- The two signs of a four-site move preserve the mass and all marginals.
def edge (x y : Int) := x*y

theorem swap (a b c d u v : Int) :
    edge (u+a+c) (v+b+d) + edge u v -
      edge (u+a) (v+b) - edge (u+c) (v+d) = a*d+c*b := by
  unfold edge
  ipoly

variable {A P W : Type} {n : Nat} {μ : Law P} {ν : Law (A → Bool)}

def localNumerator (ν : Law (A → Bool)) (p : Int)
    (b : P → W → Fin n) (a : P → W → A) (i j : W) (s : P) :=
  if b s i = b s j then mass ν * ν (event (a s i) (a s j)) else p*p

theorem local_formula (hv : FiniteLaw ν) (hp : Marginals ν p)
    (b : P → W → Fin n) (a : P → W → A) (i j : W) (s : P) :
    (mass ν*mass ν) * sample ν (b s) (a s) (event i j) =
      mass (prodLaw ν n) * localNumerator ν p b a i j s := by
  unfold localNumerator
  by_cases h : b s i = b s j
  · rw [if_pos h,Int.mul_assoc, same_block hv (b s) (a s) h]
    ac_rfl
  · rw [if_neg h,diff_block hv (b s) (a s) h,hp,hp]

theorem averaged (hv : FiniteLaw ν) (hp : Marginals ν p) (hf : FiniteLaw μ)
    (hpos : 0 < mass ν) (hμ : 0 < mass μ)
    (b : P → W → Fin n) (a : P → W → A) :
    RealizableOn W (fun i j => (μ (localNumerator ν p b a i j),
      mass μ * (mass ν*mass ν))) := by
  refine ⟨_,mixture_finite hv hf b a,mixture_positive hv hf hpos hμ b a,?_⟩
  intro i j
  refine ⟨Int.mul_pos hμ (Int.mul_pos hpos hpos),?_⟩
  change mass μ * (mass ν * mass ν) * mixture ν μ b a (event i j) =
    mass (mixture ν μ b a) * μ (localNumerator ν p b a i j)
  rw [mixture_mass hf, Int.mul_assoc,mixture,← hf.mul]
  simp only [local_formula hv hp,hf.mul]
  ac_rfl

theorem convex {u v : Law (W → Bool)} (hu : FiniteLaw u) (hv : FiniteLaw v)
    (hu' : 0 < mass u) (hv' : 0 < mass v) (t s : Int) (ht : 0 ≤ t) (hs : t < s) :
    RealizableOn W (fun i j =>
      ((s-t)*mass v*u (event i j) + t*mass u*v (event i j),s*mass u*mass v)) := by
  let z : Law (W → Bool) := fun f => (s-t)*mass v*u f + t*mass u*v f
  have fz : FiniteLaw z := .add (.scale _ (Int.mul_nonneg (by omega) (by omega)) hu)
    (.scale _ (Int.mul_nonneg ht (by omega)) hv)
  have hm : mass z = s*mass u*mass v := by
    change (s-t)*mass v*mass u+t*mass u*mass v = _
    ipoly
  have h : 0 < s * mass u * mass v :=
    Int.mul_pos (Int.mul_pos (by omega) hu') hv'
  refine ⟨z,fz,by rw [hm]; exact h,fun i j => ⟨h,?_⟩⟩
  rw [hm]

end TP.ResidueB1
