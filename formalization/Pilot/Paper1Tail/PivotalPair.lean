import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-! Pairwise pivotal rounding, for arbitrary real fractional loads. -/
noncomputable section
namespace Paper1Tail.Pivotal

def up (x y : ℝ) := min (1-x) y
def down (x y : ℝ) := min x (1-y)
def weight (x y : ℝ) := down x y / (up x y + down x y)

def delta (x y : ℝ) (u : Bool) := if u then up x y else -down x y

def binary (x : ℝ) := x = 0 ∨ x = 1

theorem branches {x y : ℝ} (hx : 0 < x) (hx' : x < 1) (hy : 0 < y) (hy' : y < 1) :
    0 < up x y ∧ 0 < down x y ∧ 0 < weight x y ∧ weight x y < 1 := by
  have ha : 0 < up x y := lt_min (by linarith) hy
  have hb : 0 < down x y := lt_min hx (by linarith)
  exact ⟨ha,hb,div_pos hb (add_pos ha hb), (div_lt_one (add_pos ha hb)).mpr (by linarith)⟩

theorem range_freeze {x y : ℝ} (hx : 0 < x) (hx' : x < 1) (hy : 0 < y) (hy' : y < 1)
    (u : Bool) : let t := delta x y u
    (0 ≤ x+t ∧ x+t ≤ 1) ∧ (0 ≤ y-t ∧ y-t ≤ 1) ∧
      (binary (x+t) ∨ binary (y-t)) ∧ x+t+(y-t) = x+y := by
  have h := branches hx hx' hy hy'
  have ha := h.1
  have hb := h.2.1
  cases u
  · simp only [delta,Bool.false_eq_true,if_false]
    have h1 : down x y ≤ x := min_le_left _ _
    have h2 : down x y ≤ 1-y := min_le_right _ _
    refine ⟨⟨by linarith, by linarith⟩,⟨by linarith, by linarith⟩,?_,by ring⟩
    rcases le_total x (1-y) with hl | hl
    · exact Or.inl (Or.inl (by rw [down,min_eq_left hl]; ring))
    · exact Or.inr (Or.inr (by rw [down,min_eq_right hl]; ring))
  · simp only [delta,if_true]
    have h1 : up x y ≤ 1-x := min_le_left _ _
    have h2 : up x y ≤ y := min_le_right _ _
    refine ⟨⟨by linarith, by linarith⟩,⟨by linarith, by linarith⟩,?_,by ring⟩
    rcases le_total (1-x) y with hl | hl
    · exact Or.inl (Or.inr (by rw [up,min_eq_left hl]; ring))
    · exact Or.inr (Or.inl (by rw [up,min_eq_right hl]; ring))

def average (x y : ℝ) (f : Bool → ℝ) := weight x y * f true + (1-weight x y) * f false

theorem increment_moments {x y : ℝ} (hx : 0 < x) (hx' : x < 1) (hy : 0 < y) (hy' : y < 1) :
    average x y (delta x y) = 0 ∧
    average x y (fun u => delta x y u ^ 2) = up x y * down x y := by
  obtain ⟨ha,hb,_⟩ := branches hx hx' hy hy'
  have hn := (add_pos ha hb).ne'
  simp only [average,weight,delta,if_true,Bool.false_eq_true,if_false]
  constructor <;> field_simp <;> ring

theorem pair_moments {x y : ℝ} (hx : 0 < x) (hx' : x < 1) (hy : 0 < y) (hy' : y < 1)
    (r s c d : ℝ) :
    average x y (fun u => r + c * delta x y u) = r ∧
    average x y (fun u => (r + c * delta x y u)*(s + d * delta x y u)) =
      r*s + c*d*(up x y * down x y) := by
  obtain ⟨h1,h2⟩ := increment_moments hx hx' hy hy'
  unfold average at *
  constructor
  · linear_combination c * h1
  · linear_combination (r*d+c*s) * h1 + c*d * h2

#print axioms branches
#print axioms range_freeze
#print axioms increment_moments
#print axioms pair_moments
end Paper1Tail.Pivotal
end
