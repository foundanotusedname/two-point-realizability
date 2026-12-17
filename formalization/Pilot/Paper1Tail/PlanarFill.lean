import Pilot.Paper1Closure.WholeShift
import Pilot.Paper1Closure.UniformMixture

/-! The last sampling step for the planar construction. After geometry
and counts have been fixed, the independent site mark at each center
supplies one uniformly chosen subset of ranks. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1.Boxes Paper1.Closure
open Paper1.Closure.JoinedInput (rank rank_injective rank_shift draw_eq)
open Paper1.Closure.Tiling (tr mem_tr card_tr)
open Paper1Full.Conservation (shift)
noncomputable section
namespace Paper1Tail.PlanarFill
set_option maxHeartbeats 1700000
local instance valueSpace (N : ℕ) : MeasurableSpace (Finset (Fin N)) := AllMarks.valueSpace N
local instance valueSingle (N : ℕ) : MeasurableSingletonClass (Finset (Fin N)) := AllMarks.valueSingle N
abbrev Marks (d : ℕ) := Grid d → AllMarks.Label
abbrev law (d : ℕ) := iid AllMarks.source (Grid d)
variable {d : ℕ} {c c' x y : Grid d} {A B : Finset (Grid d)} {m t : ℝ}

def Feasible (n : ℕ) (m : ℝ) := ∃ k : ℕ, k ≤ n ∧ m = (k:ℝ)

theorem feasible_zero (n : ℕ) : Feasible n 0 := ⟨0,Nat.zero_le n,by simp⟩

theorem feasible_interior {n : ℕ} (h : ∃ k : ℕ, 0 < k ∧ k < n ∧ m = (k:ℝ)) : Feasible n m := by
  obtain ⟨k,_,hk,he⟩ := h
  exact ⟨k,hk.le,he⟩

def ticket (n : ℕ) (m : ℝ) : Fin (n+1) := ⟨min ⌊m⌋₊ n,Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem ticket_cast {n : ℕ} (h : Feasible n m) : ((ticket n m).val:ℝ) = m := by
  obtain ⟨k,hk,rfl⟩ := h
  simp [ticket,min_eq_left hk]

def bit (c : Grid d) (A : Finset (Grid d)) (m : ℝ) (x : Grid d) (w : Marks d) : Bool :=
  if h : x ∈ A then decide (rank c A x h ∈ w c ⟨A.card,ticket A.card m⟩) else false

def value (c : Grid d) (A : Finset (Grid d)) (m : ℝ) (x : Grid d) (w : Marks d) : ℝ :=
  if bit c A m x w then 1 else 0

theorem bit_shift (u c x : Grid d) (A : Finset (Grid d)) (m : ℝ) (w : Marks d) :
    bit (u+c) (tr u A) m (u+x) w = bit c A m x (shift u w) := by
  unfold bit
  by_cases hx : x ∈ A
  · rw [dif_pos ((mem_tr u x A).mpr hx),dif_pos hx]
    apply draw_eq (card_tr u A) _ _ _ _ (rank_shift u c x A hx)
    simp only [ticket,card_tr]
  · rw [dif_neg (mt (mem_tr u x A).mp hx),dif_neg hx]

theorem bit_read (x : Grid d) {w w' : Marks d} (h : w c = w' c) :
    bit c A m x w = bit c A m x w' := by simp only [bit,h]

theorem bit_meas (c : Grid d) (A : Finset (Grid d)) (m : ℝ) (x : Grid d) : Measurable (bit c A m x) := by
  by_cases hx : x ∈ A
  · let f := fun X : Finset (Fin A.card) => decide (rank c A x hx ∈ X)
    have he : bit c A m x = fun w => f (w c ⟨A.card,ticket A.card m⟩) := by
      funext w
      rw [bit,dif_pos hx]
    rw [he]
    exact (measurable_of_finite f).comp ((measurable_pi_apply _).comp (measurable_pi_apply c))
  · unfold bit
    simp only [dif_neg hx]
    exact measurable_const

theorem value_eq (c : Grid d) (hx : x ∈ A) (m : ℝ) (w : Marks d) :
    value c A m x w = occ (rank c A x hx) (w c ⟨A.card,ticket A.card m⟩) := by
  simp [value,bit,hx,occ]

theorem mean (c : Grid d) (hx : x ∈ A) (h : Feasible A.card m) :
    (∫ w, value c A m x w ∂law d) = m / A.card := by
  simp_rw [value_eq c hx]
  exact (AllMarks.mean c ⟨A.card,ticket A.card m⟩ (rank c A x hx)).trans
    (congrArg (fun r => r / (A.card:ℝ)) (ticket_cast h))

theorem diagonal (c : Grid d) (hx : x ∈ A) (h : Feasible A.card m) :
    (∫ w, value c A m x w * value c A m x w ∂law d) = m / A.card := by
  rw [← mean c hx h]
  apply integral_congr_ae
  filter_upwards with w
  unfold value
  split <;> norm_num

theorem same (c : Grid d) (hx : x ∈ A) (hy : y ∈ A) (hne : x ≠ y)
    (h : Feasible A.card m) :
    (∫ w, value c A m x w * value c A m y w ∂law d) = m * (m-1) / (A.card * ((A.card:ℝ)-1)) := by
  have hN : 2 ≤ A.card := Finset.one_lt_card.mpr ⟨x,hx,y,hy,hne⟩
  have h1 : (1:ℝ) < A.card := by exact_mod_cast (show 1 < A.card from hN)
  have hij : rank c A x hx ≠ rank c A y hy := by
    intro he
    have hh : (⟨x,hx⟩ : A) = ⟨y,hy⟩ := rank_injective c A he
    exact hne (congrArg Subtype.val hh)
  simp_rw [value_eq c hx,value_eq c hy]
  rw [AllMarks.same c ⟨A.card,ticket A.card m⟩ (rank c A x hx) (rank c A y hy)]
  have hf := Flow.factorial_pair hN (ticket A.card m) hij
  rw [ticket_cast h] at hf
  rw [eq_div_iff (mul_pos (zero_lt_one.trans h1) (sub_pos.mpr h1)).ne',mul_comm]
  exact hf

theorem distinct (hne : c ≠ c') (hx : x ∈ A) (hy : y ∈ B)
    (ha : Feasible A.card m) (hb : Feasible B.card t) :
    (∫ w, value c A m x w * value c' B t y w ∂law d) = (m / A.card) * (t / B.card) := by
  simp_rw [value_eq c hx,value_eq c' hy]
  have hf := AllMarks.distinct hne ⟨A.card,ticket A.card m⟩ ⟨B.card,ticket B.card t⟩
    (rank c A x hx) (rank c' B y hy)
  simpa only [ticket_cast ha,ticket_cast hb] using hf

#print axioms feasible_zero
#print axioms feasible_interior
#print axioms ticket_cast
#print axioms bit_shift
#print axioms bit_read
#print axioms bit_meas
#print axioms value_eq
#print axioms mean
#print axioms diagonal
#print axioms same
#print axioms distinct
end Paper1Tail.PlanarFill
end
