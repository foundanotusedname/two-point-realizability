import Std

/-! Exact finite identities for the weighted selection rule and the port in P4.
    A list can have duplicate entries. An intersection table is measured in
    units of half a unit square; this accommodates an odd parent area. -/
namespace B2Weights
set_option maxHeartbeats 900000

def total {ι : Type} (w : ι → Int) : List ι → Int
  | [] => 0
  | i::t => w i + total w t

theorem scale {ι : Type} (w : ι → Int) (c : Int) (t : List ι) :
    total (fun i => c*w i) t = c*total w t := by
  induction t with
  | nil => simp [total]
  | cons i t ih => rw [total,ih,total,Int.mul_add]

theorem flip {ι κ : Type} (u : ι → κ → Int) (p : List ι) (q : List κ) :
    total (fun i => total (u i) q) p = total (fun j => total (fun i => u i j) p) q := by
  have add (f g : κ → Int) : total (fun j => f j + g j) q = total f q + total g q := by
    induction q with
    | nil => simp [total]
    | cons j q ih => simp only [total,ih]; omega
  induction p with
  | nil =>
    simp only [total]
    clear add
    induction q with
    | nil => rfl
    | cons j q ih => simp only [total]; omega
  | cons i p ih =>
    simp only [total,ih]
    exact (add (u i) (fun j => total (fun k => u k j) p)).symm

/-- The auxiliary raw weight numerator is N * overlap(w,i) and its denominator
    is the size of child w. The two marginals are not interchangeable. -/
theorem parent_conservation {ι : Type} (idx : List ι) (c : ι → Int)
    (overlap : ι → ι → Int) (N : Int)
    (row : ∀ w, total (overlap w) idx = c w) (w : ι) :
    total (fun i => N*overlap w i) idx = N*c w := by
  rw [scale,row]

theorem child_recovery {ι : Type} (idx : List ι) (c : ι → Int)
    (overlap : ι → ι → Int) (N : Int)
    (col : ∀ i, total (fun w => overlap w i) idx = c i) (i : ι) :
    total (fun w => N*overlap w i) idx = N*c i := by
  rw [scale,col]

theorem expected_quadrature {ι : Type} (idx : List ι) (c f : ι → Int)
    (overlap : ι → ι → Int)
    (col : ∀ i, total (fun w => overlap w i) idx = c i) :
    total (fun w => total (fun i => f i*overlap w i) idx) idx =
      total (fun i => f i*c i) idx := by
  rw [flip (fun w i => f i * overlap w i)]
  have eq : (fun j => total (fun i => f j * overlap i j) idx) = (fun j => f j*c j) := by
    funext j
    rw [scale, col]
  rw [eq]

theorem half_turn (l n x y : Int) (a : l ≤ x ∧ x < l+n)
    (b : l ≤ y ∧ y < l+n) (N : Int) (h : 2*n ≤ N) :
    2*(x-y) ≠ N ∧ 2*(y-x) ≠ N := by omega

-- Normalizing the whole tuple and compensating by its own conditional variance.
theorem calibrated (A B Z t c : Int) (h : A=B*Z) : A*(t*c) = Z*(B*t*c) := by
  rw [h]; ac_rfl

-- Each entry of the cyclic word occurs at the queried site exactly once.
def rot : List Int → List Int
  | [] => []
  | x::xs => xs ++ [x]

theorem total_append (s t : List Int) : total id (s++t) = total id s + total id t := by
  induction s with
  | nil => simp [total]
  | cons a s ih => simp only [List.cons_append,total,ih]; omega

theorem rotate_once (s : List Int) : total id (rot s) = total id s := by
  cases s with
  | nil => rfl
  | cons i t => rw [rot,total_append]; simp only [total]; omega

def shift : Nat → List Int → List Int
  | 0,r => r
  | j+1,r => rot (shift j r)

theorem rotate (s : List Int) (j : Nat) : total id (shift j s) = total id s := by
  induction j with
  | zero => rfl
  | succ i ih => rw [shift,rotate_once,ih]

theorem constant_word (a : Int) (n : Nat) :
    total id (List.replicate n a) = n*a := by
  induction n with
  | zero => simp [total]
  | succ i ih => rw [List.replicate_succ,total,ih]; simp [Int.add_mul]; omega

def word (ones zeros : Nat) : List Int :=
  List.replicate ones 1 ++ List.replicate zeros (-1)

theorem site_sum (n z j : Nat) : total id (shift j (word n z)) = (n:Int)-z := by
  rw [rotate,word,total_append,constant_word,constant_word]; omega

theorem site_binary (n z j : Nat) (a : Int) (h : a ∈ shift j (word n z)) :
    a=1 ∨ a= -1 := by
  have inv (x : List Int) (g : a ∈ rot x) : a ∈ x := by
    cases x with
    | nil => exact g
    | cons y t => simp [rot] at g; simp only [List.mem_cons]; exact g.symm
  have back (j : Nat) (h : a ∈ shift j (word n z)) : a ∈ word n z := by
    induction j with
    | zero => exact h
    | succ i ih => exact ih (inv _ h)
  have test := back j h
  simp [word,List.mem_replicate] at test
  exact test.imp And.right And.right

theorem core_response (n z n' z' j : Nat) (o u : Int)
    (k : n+z=n'+z') (a : (n:Int) - z = u+o) (b : (n':Int) - z' = u-o) :
    (shift j (word n z)).length = (shift j (word n' z')).length ∧
    total id (shift j (word n z)) + total id (shift j (word n' z')) = 2*u := by
  have len (j : Nat) (r : List Int) : (shift j r).length=r.length := by
    have rotlen (f : List Int) : (rot f).length=f.length := by cases f <;> simp [rot]
    induction j with
    | zero => rfl
    | succ i ih => rw [shift,rotlen,ih]
  rw [len,len,site_sum,site_sum]
  simp only [word,List.length_append,List.length_replicate]
  omega

end B2Weights
#print axioms B2Weights.scale
#print axioms B2Weights.flip
#print axioms B2Weights.parent_conservation
#print axioms B2Weights.child_recovery
#print axioms B2Weights.expected_quadrature
#print axioms B2Weights.half_turn
#print axioms B2Weights.calibrated
#print axioms B2Weights.total_append
#print axioms B2Weights.rotate_once
#print axioms B2Weights.rotate
#print axioms B2Weights.constant_word
#print axioms B2Weights.site_sum
#print axioms B2Weights.site_binary
#print axioms B2Weights.core_response

