import Pilot.Paper1Boxes.CoreLabels

/-! The two possible predecessors of x are x-u and x-v. We count ancestral
paths recursively. Extinction at any finite level certifies the exact total.
Only bits of strictly earlier diagonals affect this test. -/
open Finset Paper1Full.Resampling
open scoped Classical
noncomputable section
namespace Paper1.Boxes.Arrow
set_option maxHeartbeats 1200000
variable {d : ℕ} {u v x : Grid d} {w : Grid d → Bool}

def level (u v : Grid d) (w : Grid d → Bool) : ℕ → Grid d → ℕ
  | 0, _ => 1
  | n+1, x => (if w (x-u) = true then level u v w n (x-u) else 0) +
    (if w (x-v) = false then level u v w n (x-v) else 0)

def alive (u v : Grid d) (w : Grid d → Bool) (x : Grid d) :=
  ∀ n, level u v w n x ≠ 0

theorem dead_step {n : ℕ} (h : level u v w n x = 0) : level u v w (n+1) x = 0 := by
  induction n generalizing x with
  | zero => simp [level] at h
  | succ n ih =>
    rw [level] at h ⊢
    split_ifs at h ⊢ <;> simp_all [Nat.add_eq_zero_iff]

theorem dead_later {n m : ℕ} (h : level u v w n x = 0) (hm : n ≤ m) : level u v w m x = 0 := by
  induction hm with
  | refl => exact h
  | step _ ih => exact dead_step ih

theorem alive_iff (u v : Grid d) (w : Grid d → Bool) (x : Grid d) : alive u v w x ↔
    (alive u v w (x-u) ∧ w (x-u) = true) ∨ (alive u v w (x-v) ∧ w (x-v) = false) := by
  constructor
  · intro ha
    by_contra h
    obtain ⟨hu,hv⟩ := not_or.mp h
    have aux (y : Grid d) (b : Bool) (hh : ¬ (alive u v w y ∧ w y = b)) :
        ∃ n, ∀ m ≥ n, (if w y = b then level u v w m y else 0) = 0 := by
      by_cases he : w y = b
      · have hn : ¬ alive u v w y := fun ht => hh ⟨ht,he⟩
        unfold alive at hn
        push_neg at hn
        obtain ⟨n,hn⟩ := hn
        exact ⟨n,fun m hm => by rw [if_pos he,dead_later hn hm]⟩
      · exact ⟨0,fun _ _ => if_neg he⟩
    obtain ⟨a,ha'⟩ := aux _ _ hu
    obtain ⟨b,hb'⟩ := aux _ _ hv
    apply ha (max a b + 1)
    rw [level,ha' _ (le_max_left a b),hb' _ (le_max_right a b),add_zero]
  · intro h n
    cases n with
    | zero => simp [level]
    | succ n =>
      rw [level]
      rcases h with ⟨ht,he⟩|⟨ht,he⟩
      · rw [if_pos he]
        exact fun hn => ht n (Nat.add_eq_zero_iff.mp hn).1
      · rw [if_pos he]
        exact fun hn => ht n (Nat.add_eq_zero_iff.mp hn).2

theorem forward_u (h : alive u v w x) (he : w x = true) : alive u v w (x+u) := by
  apply (alive_iff ..).mpr
  exact Or.inl (by simpa using And.intro h he)

theorem forward_v (h : alive u v w x) (he : w x = false) : alive u v w (x+v) := by
  apply (alive_iff ..).mpr
  exact Or.inr (by simpa using And.intro h he)

def translate (z : Grid d) (w : Grid d → Bool) := fun y => w (z+y)

theorem level_shift (u v z : Grid d) (w : Grid d → Bool) (n : ℕ) (x : Grid d) :
    level u v (translate z w) n x = level u v w n (z+x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [level,translate,ih,add_sub_assoc]

theorem alive_shift (u v z : Grid d) (w : Grid d → Bool) (x : Grid d) :
    alive u v (translate z w) x ↔ alive u v w (z+x) := by
  simp only [alive,level_shift]

theorem past (L : Grid d →+ ℤ) (hu : L u = 1) (hv : L v = 1)
    (n : ℕ) (x : Grid d) {w' : Grid d → Bool} (hw : ∀ y, L y < L x → w y = w' y) :
    level u v w n x = level u v w' n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have hlu : L (x-u) < L x := by rw [map_sub,hu]; omega
    have hlv : L (x-v) < L x := by rw [map_sub,hv]; omega
    rw [level,level,hw _ hlu,hw _ hlv,ih (x-u) (fun y hy => hw y (hy.trans hlu)),
      ih (x-v) (fun y hy => hw y (hy.trans hlv))]

theorem alive_past (L : Grid d →+ ℤ) (hu : L u = 1) (hv : L v = 1)
    (x : Grid d) {w' : Grid d → Bool} (hw : ∀ y, L y < L x → w y = w' y) :
    alive u v w x ↔ alive u v w' x := by
  unfold alive
  exact forall_congr' fun n => by rw [past L hu hv n x hw]

def partialCount (u v : Grid d) (w : Grid d → Bool) (n : ℕ) (x : Grid d) :=
  ∑ j ∈ range n, level u v w j x

def ancestors (u v : Grid d) (w : Grid d → Bool) (x : Grid d) :=
  if h : ∃ n, level u v w n x = 0 then partialCount u v w (Nat.find h) x else 0

theorem stable {n : ℕ} (h : level u v w n x = 0) : ancestors u v w x = partialCount u v w n x := by
  have he : ∃ m, level u v w m x = 0 := ⟨n,h⟩
  rw [ancestors,dif_pos he]
  apply sum_subset (range_mono (Nat.find_min' he h))
  intro m _ hm
  exact dead_later (Nat.find_spec he) (le_of_not_gt (fun hlt => hm (mem_range.mpr hlt)))

theorem ancestors_shift (u v z : Grid d) (w : Grid d → Bool) (x : Grid d) :
    ancestors u v (translate z w) x = ancestors u v w (z+x) := by
  by_cases h : ∃ n, level u v w n (z+x) = 0
  · obtain ⟨n,hn⟩ := h
    rw [stable (show level u v (translate z w) n x = 0 by rw [level_shift,hn]),stable hn]
    simp only [partialCount,level_shift]
  · have hh : ¬ ∃ n, level u v (translate z w) n x = 0 := by simpa only [level_shift] using h
    rw [ancestors,dif_neg hh,ancestors,dif_neg h]

theorem recursion (hd : ∀ y, ¬ alive u v w y) (x : Grid d) : ancestors u v w x = 1 +
    ((if w (x-u) = true then ancestors u v w (x-u) else 0) +
      (if w (x-v) = false then ancestors u v w (x-v) else 0)) := by
  unfold alive at hd
  push_neg at hd
  obtain ⟨a,ha⟩ := hd (x-u)
  obtain ⟨b,hb⟩ := hd (x-v)
  let n := max a b
  have hu : level u v w n (x-u) = 0 := dead_later ha (le_max_left _ _)
  have hv : level u v w n (x-v) = 0 := dead_later hb (le_max_right _ _)
  have hx : level u v w (n+1) x = 0 := by rw [level,hu,hv]; simp
  rw [stable hx,stable hu,stable hv]
  unfold partialCount
  rw [sum_range_succ']
  simp only [level,sum_add_distrib]
  cases hu' : w (x-u) <;> cases hv' : w (x-v) <;> simp [hu',hv',add_comm]

#print axioms level
#print axioms alive
#print axioms dead_step
#print axioms dead_later
#print axioms alive_iff
#print axioms forward_u
#print axioms forward_v
#print axioms translate
#print axioms level_shift
#print axioms alive_shift
#print axioms past
#print axioms alive_past
#print axioms partialCount
#print axioms ancestors
#print axioms stable
#print axioms ancestors_shift
#print axioms recursion
end Paper1.Boxes.Arrow
end
