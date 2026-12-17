import Pilot.Paper2Full.WordLimit

/-! Paper 2, fixed-range lattice obstruction at s = 1.
The conditional moments below are computed on the tree of appended spins.
The root need only have positive mass, and transitions may vanish. -/
open Finset
noncomputable section
namespace Paper2.Lattice
variable {r : ℕ}

def pathAllowed (p : Word (r+1) → Bool → ℝ) : Word (r+1) → List Bool → Prop
  | _, [] => True
  | w, b :: l => 0 < p w b ∧ pathAllowed p (advance w b) l

def nextSum (p : Word (r+1) → Bool → ℝ) : ℕ → Word (r+1) → ℝ
  | 0 => 0
  | n+1 => step p (obs + nextSum p n)

def nextSquare (p : Word (r+1) → Bool → ℝ) : ℕ → Word (r+1) → ℝ
  | 0 => 0
  | n+1 => step p (fun w => 1 + 2 * obs w * nextSum p n w + nextSquare p n w)

def windowSquare (p : Word (r+1) → Bool → ℝ) (n : ℕ) (w : Word (r+1)) (z : ℤ) : ℝ :=
  (z:ℝ)^2 + 2*z*nextSum p n w + nextSquare p n w

variable {m : Word (r+1) → ℝ} {p : Word (r+1) → Bool → ℝ}

theorem nextSum_increment (p : Word (r+1) → Bool → ℝ) (n : ℕ) :
    nextSum p (n+1) = nextSum p n + (step p)^[n+1] obs := by
  induction n with
  | zero => simp [nextSum]
  | succ n ih =>
    calc
      _ = step p (obs + nextSum p (n+1)) := by rw [nextSum]
      _ = step p (obs + nextSum p n) + step p ((step p)^[n+1] obs) := by
        rw [ih, ← add_assoc, map_add]
      _ = _ := by rw [nextSum, Function.iterate_succ_apply' (step p) (n+1)]

theorem nextSum_test (hlag : lag m p 1 = -1/2) (htail : ∀ k ≥ 2, lag m p k = 0)
    (n : ℕ) : spinTest m (nextSum p (n+1)) = -1/2 := by
  induction n with
  | zero =>
    rw [nextSum_increment, nextSum, zero_add]
    exact hlag
  | succ n ih =>
    rw [nextSum_increment, map_add, ih, show spinTest m ((step p)^[n+1+1] obs) = 0 from
      htail (n+1+1) (by omega), add_zero]

theorem stationary_step (hs : ∀ w, p w false + p w true = 1)
    (hb : matching Prod.fst arrive (edgeWeight m p)) (g : Word (r+1) → ℝ) :
    avg m (step p g) = avg m g := by
  unfold avg
  rw [← source_avg m hs g, hb, edge_avg]
  rfl

theorem nextSquare_rec (hm : ∑ w, m w = 1) (hs : ∀ w, p w false + p w true = 1)
    (hb : matching Prod.fst arrive (edgeWeight m p)) (n : ℕ) :
    avg m (nextSquare p (n+1)) = 1 + 2 * spinTest m (nextSum p n) + avg m (nextSquare p n) := by
  rw [nextSquare, stationary_step hs hb]
  change _ = 1 + 2 * (∑ w, m w * obs w * nextSum p n w) + _
  unfold avg
  conv_rhs => lhs; lhs; rw [← hm]
  rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun w _ => by ring

theorem odd_target_second (hm : ∑ w, m w = 1) (hs : ∀ w, p w false + p w true = 1)
    (hb : matching Prod.fst arrive (edgeWeight m p)) (hlag : lag m p 1 = -1/2)
    (htail : ∀ k ≥ 2, lag m p k = 0) (n : ℕ) : avg m (nextSquare p (n+1)) = 1 := by
  induction n with
  | zero => rw [nextSquare_rec hm hs hb]; simp [nextSum,nextSquare,avg]
  | succ n ih =>
    rw [nextSquare_rec hm hs hb, nextSum_test hlag htail, ih]
    norm_num

theorem window_step (hs : ∀ w, p w false + p w true = 1)
    (n : ℕ) (w : Word (r+1)) (z : ℤ) :
    windowSquare p (n+1) w z =
      p w false * windowSquare p n (advance w false) (z-1) +
      p w true * windowSquare p n (advance w true) (z+1) := by
  unfold windowSquare
  rw [nextSum, nextSquare]
  simp only [step, binaryTransfer, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, last_advance,
    spin, Bool.false_eq_true, if_false, if_true, Int.cast_sub, Int.cast_add, Int.cast_one]
  rw [show p w true = 1 - p w false by linarith [hs w]]
  ring

theorem window_min (hp : ∀ w b, 0 ≤ p w b) (hs : ∀ w, p w false + p w true = 1)
    (n : ℕ) (w : Word (r+1)) (z : ℤ) (ho : (z+(n:ℤ)) % 2 = 1) :
    1 ≤ windowSquare p n w z := by
  induction n generalizing w z with
  | zero =>
    simp only [windowSquare,nextSum,nextSquare,Pi.zero_apply,mul_zero,add_zero]
    rcases (show z ≤ -1 ∨ 1 ≤ z by omega) with hz|hz
    · have ht : (z:ℝ) ≤ -1 := by exact_mod_cast hz
      nlinarith
    · have ht : (1:ℝ) ≤ z := by exact_mod_cast hz
      nlinarith
  | succ n ih =>
    rw [window_step hs]
    have hf := mul_le_mul_of_nonneg_left (ih (advance w false) (z-1) (by omega)) (hp w false)
    have ht := mul_le_mul_of_nonneg_left (ih (advance w true) (z+1) (by omega)) (hp w true)
    linarith only [hf,ht,hs w]

theorem window_at_min (hp : ∀ w b, 0 ≤ p w b) (hs : ∀ w, p w false + p w true = 1)
    {l : List Bool} {w : Word (r+1)} (ha : pathAllowed p w l) (z : ℤ)
    (ho : (z+(l.length:ℤ)) % 2 = 1) (he : windowSquare p l.length w z = 1) :
    (z:ℝ) + (l.map spin).sum = 1 ∨ (z:ℝ) + (l.map spin).sum = -1 := by
  induction l generalizing w z with
  | nil =>
    simp only [List.length_nil,windowSquare,nextSum,nextSquare,Pi.zero_apply,mul_zero,add_zero] at he
    simp only [List.map_nil,List.sum_nil,add_zero]
    exact sq_eq_one_iff.mp he
  | cons b l ih =>
    rw [pathAllowed] at ha
    rw [List.length_cons,window_step hs] at he
    rw [List.length_cons] at ho
    have hf := window_min hp hs l.length (advance w false) (z-1) (by omega)
    have ht := window_min hp hs l.length (advance w true) (z+1) (by omega)
    cases b
    · have ef : windowSquare p l.length (advance w false) (z-1) = 1 := by
        apply le_antisymm _ hf
        apply le_of_mul_le_mul_left _ ha.1
        linarith only [he, hs w, mul_le_mul_of_nonneg_left ht (hp w true)]
      have hi := ih ha.2 (z-1) (by omega) ef
      rw [Int.cast_sub,Int.cast_one] at hi
      rw [List.map_cons,List.sum_cons,← add_assoc,show spin false = -1 by rfl,← sub_eq_add_neg]
      exact hi
    · have et : windowSquare p l.length (advance w true) (z+1) = 1 := by
        apply le_antisymm _ ht
        apply le_of_mul_le_mul_left _ ha.1
        linarith only [he, hs w, mul_le_mul_of_nonneg_left hf (hp w false)]
      have hi := ih ha.2 (z+1) (by omega) et
      rw [Int.cast_add,Int.cast_one] at hi
      rw [List.map_cons,List.sum_cons,← add_assoc,show spin true = 1 by rfl]
      exact hi

/-- Every positive-mass path of odd length emits spins summing to ±1.
The claim applies to limits with vanishing transition probabilities. -/
theorem odd_window (hm0 : ∀ w, 0 ≤ m w) (hm : ∑ w, m w = 1)
    (hp : ∀ w b, 0 ≤ p w b) (hs : ∀ w, p w false + p w true = 1)
    (hb : matching Prod.fst arrive (edgeWeight m p)) (hlag : lag m p 1 = -1/2)
    (htail : ∀ k ≥ 2, lag m p k = 0) {w : Word (r+1)} (hw : 0 < m w)
    {l : List Bool} (ha : pathAllowed p w l) (ho : Odd l.length) :
    (l.map spin).sum = 1 ∨ (l.map spin).sum = -1 := by
  obtain ⟨n,hn⟩ := ho
  have hodd : ((0:ℤ)+(l.length:ℤ)) % 2 = 1 := by omega
  have hmin (v : Word (r+1)) : 1 ≤ nextSquare p l.length v := by
    simpa [windowSquare] using window_min hp hs l.length v 0 hodd
  have havg : avg m (nextSquare p l.length) = 1 := by
    rw [hn]
    exact odd_target_second hm hs hb hlag htail _
  have hzero : ∑ v, m v * (nextSquare p l.length v - 1) = 0 := by
    simp only [mul_sub,mul_one,sum_sub_distrib,hm]
    exact sub_eq_zero.mpr havg
  have he0 := (sum_eq_zero_iff_of_nonneg (fun v _ => mul_nonneg (hm0 v)
    (sub_nonneg.mpr (hmin v)))).mp hzero w (mem_univ _)
  have he : nextSquare p l.length w = 1 := sub_eq_zero.mp ((mul_eq_zero.mp he0).resolve_left hw.ne')
  simpa using window_at_min hp hs ha 0 hodd (by simp [windowSquare,he])

#print axioms nextSum_increment
#print axioms nextSum_test
#print axioms stationary_step
#print axioms nextSquare_rec
#print axioms odd_target_second
#print axioms window_step
#print axioms window_min
#print axioms window_at_min
#print axioms odd_window
end Paper2.Lattice
end
