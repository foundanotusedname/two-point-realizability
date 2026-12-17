import Pilot.Paper2Full.FiniteGNZ

/-! The actual local number of points, counted with multiplicity. Restricting
an ordered selection to a set gives the falling factorial of this count. -/
open Set MeasureTheory Paper2.FiniteGNZ
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Selection
variable {E : Type} {n : ℕ}
set_option maxHeartbeats 1350000

def localN (s : Set E) (x : Fin n → E) : ℕ := ∑ i, if x i ∈ s then 1 else 0

def localTest (s : Set E) (q : ℕ) : (Fin q → E) → ℝ≥0∞ :=
  (Set.univ.pi (fun _ => s)).indicator 1

theorem localTest_meas [MeasurableSpace E] {s : Set E} (hs : MeasurableSet s) (q : ℕ) :
    Measurable (localTest s q) :=
  (show Measurable (1 : (Fin q → E) → ℝ≥0∞) from measurable_const).indicator (MeasurableSet.univ_pi (fun _ => hs))

theorem localN_rest (s : Set E) (x : Fin (n+1) → E) (i : Fin (n+1)) (hi : x i ∈ s) :
    localN s x = localN s (rest i x) + 1 := by
  unfold localN rest
  rw [Fin.sum_univ_succAbove (fun j => if x j ∈ s then (1:ℕ) else 0) i,if_pos hi,add_comm]

theorem localTest_cons (s : Set E) (q : ℕ) (x : E) (y : Fin q → E) :
    localTest s (q+1) (Fin.cons x y) = if x ∈ s then localTest s q y else 0 := by
  have he : (Fin.cons x y : Fin (q+1) → E) ∈ Set.univ.pi (fun _ => s) ↔
      x ∈ s ∧ y ∈ Set.univ.pi (fun _ => s) := by
    simp [Set.mem_pi,Fin.forall_fin_succ]
  unfold localTest
  by_cases hx : x ∈ s <;> simp [Set.indicator,he,hx]

theorem local_ordered (s : Set E) (q n : ℕ) (x : Fin n → E) :
    ordered q n (localTest s q) x = ((localN s x).descFactorial q : ℝ≥0∞) := by
  induction q generalizing n with
  | zero => simp [ordered,localTest,Set.mem_pi]
  | succ q ih =>
    cases n with
    | zero => simp [ordered,localN,Nat.zero_descFactorial_succ]
    | succ n =>
      have hz (r k : ℕ) (y : Fin k → E) : ordered r k (fun _ => 0) y = 0 := by
        induction r generalizing k with
        | zero => rfl
        | succ r hr => cases k <;> simp [ordered,hr]
      rw [ordered]
      have hh (i : Fin (n+1)) : ordered q n (fun y => localTest s (q+1) (Fin.cons (x i) y)) (rest i x) =
          (if x i ∈ s then (1:ℝ≥0∞) else 0) * (((localN s x - 1).descFactorial q):ℝ≥0∞) := by
        by_cases hi : x i ∈ s
        · simp only [localTest_cons,if_pos hi,one_mul,ih,localN_rest s x i hi,Nat.add_sub_cancel]
        · simp only [localTest_cons,if_neg hi,zero_mul,hz]
      simp_rw [hh]
      rw [← Finset.sum_mul]
      have hcast : (∑ i, if x i ∈ s then (1:ℝ≥0∞) else 0) = (localN s x : ℝ≥0∞) := by
        simp [localN,apply_ite (Nat.cast : ℕ → ℝ≥0∞)]
      rw [hcast]
      cases h : localN s x with
      | zero => simp [Nat.zero_descFactorial_succ]
      | succ k =>
        rw [Nat.succ_sub_one, Nat.succ_descFactorial_succ, Nat.cast_mul]

#print axioms localTest_meas
#print axioms localN_rest
#print axioms localTest_cons
#print axioms local_ordered
end Paper2.Selection
end
