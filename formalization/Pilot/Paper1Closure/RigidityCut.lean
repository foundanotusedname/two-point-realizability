import Pilot.Paper1Closure.BinaryBox
import Pilot.Paper1Full.RiskSummability

/-! Discrete logarithmic cutoff by separated square annuli. Finite displacements
bounded by b have disjoint gradients across these annuli. -/
open Finset Paper1Full.Resampling
noncomputable section
namespace Paper1.Closure.Rigidity
variable {b i j r : ℕ} {x h : Grid 2}

def height (x : Grid 2) := max (x 0).natAbs (x 1).natAbs

theorem height_box (x : Grid 2) (r : ℕ) : x ∈ box 2 r ↔ height x ≤ r := by
  rw [box_mem,height]
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    omega
  · intro h i
    fin_cases i <;> simp <;> omega

theorem height_shift (x h : Grid 2) :
    height (x+h) ≤ height x + height h ∧ height x ≤ height (x+h) + height h := by
  simp only [height,Pi.add_apply]
  omega

def scale (b i : ℕ) : ℕ := (b+1)*4^i

theorem scale_large (b i : ℕ) : b < scale b i := by
  have h : 1 ≤ (4:ℕ)^i := Nat.succ_le_of_lt (by positivity : 0 < (4:ℕ)^i)
  unfold scale
  nlinarith

theorem scale_growth (b : ℕ) (hij : i < j) : 4*scale b i ≤ scale b j := by
  have hh : (4:ℕ)^(i+1) ≤ 4^j := pow_le_pow_right₀ (by decide) hij
  unfold scale
  rw [pow_succ] at hh
  nlinarith [Nat.mul_le_mul_left (b+1) hh]

def ramp (r : ℕ) (x : Grid 2) : ℕ := min r (2*r - height x)

def cutoff (r : ℕ) (x : Grid 2) : ℝ := (ramp r x:ℝ) / r

theorem cutoff_plateau (hr : 0 < r) (hx : height x ≤ r) : cutoff r x = 1 := by
  have he : ramp r x = r := by unfold ramp; omega
  rw [cutoff,he,div_self (by positivity)]

theorem cutoff_vanish (hx : 2*r ≤ height x) : cutoff r x = 0 := by
  have he : ramp r x = 0 := by unfold ramp; omega
  simp [cutoff,he]

theorem cutoff_lipschitz (x : Grid 2) (hh : height h ≤ b) (hr : 0 < r) :
    |cutoff r (x+h) - cutoff r x| ≤ (b:ℝ) / r := by
  have hx := height_shift x h
  have h1 : (ramp r (x+h):ℝ) ≤ (ramp r x:ℝ) + b := by
    exact_mod_cast (show ramp r (x+h) ≤ ramp r x + b by unfold ramp; omega)
  have h2 : (ramp r x:ℝ) ≤ (ramp r (x+h):ℝ) + b := by
    exact_mod_cast (show ramp r x ≤ ramp r (x+h) + b by unfold ramp; omega)
  rw [cutoff,cutoff,← sub_div,abs_div,abs_of_pos (show 0 < (r:ℝ) by positivity)]
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith,by linarith⟩) (by positivity)

theorem cutoff_far (hh : height h ≤ b) (hb : b ≤ r) (hx : 3*r < height x) :
    cutoff r (x+h) = 0 ∧ cutoff r x = 0 := by
  have he := height_shift x h
  exact ⟨cutoff_vanish (by omega),cutoff_vanish (by omega)⟩

theorem gradient_separate (hh : height h ≤ b) (hij : i < j)
    (hi : cutoff (scale b i) (x+h) - cutoff (scale b i) x ≠ 0) :
    cutoff (scale b j) (x+h) - cutoff (scale b j) x = 0 := by
  have hb := scale_large b i
  have he := height_shift x h
  have hg := scale_growth b hij
  have hl : height x ≤ 3*scale b i := by
    by_contra! hf
    obtain ⟨h1,h2⟩ := cutoff_far hh hb.le hf
    exact hi (by rw [h1,h2,sub_zero])
  have hj : 0 < scale b j := by omega
  rw [cutoff_plateau hj (by omega : height (x+h) ≤ scale b j),cutoff_plateau hj (by omega : height x ≤ scale b j),sub_self]

theorem gradient_sum_sq (hh : height h ≤ b) (x : Grid 2) (n : ℕ) :
    (∑ i ∈ range n, (cutoff (scale b i) (x+h) - cutoff (scale b i) x))^2 =
      ∑ i ∈ range n, (cutoff (scale b i) (x+h) - cutoff (scale b i) x)^2 := by
  let g := fun i => cutoff (scale b i) (x+h) - cutoff (scale b i) x
  change (∑ i ∈ range n, g i)^2 = ∑ i ∈ range n, (g i)^2
  rw [sq,sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [mul_sum,sum_eq_single_of_mem i hi]
  · exact (sq _).symm
  · intro j _ hji
    by_cases h0 : g i = 0
    · rw [h0,zero_mul]
    have h1 : g j = 0 := by
      rcases lt_or_gt_of_ne hji with hj | hj
      · by_contra hn
        exact h0 (gradient_separate hh hj hn)
      · exact gradient_separate hh hj h0
    exact mul_eq_zero.mpr (Or.inr h1)

#print axioms height
#print axioms height_box
#print axioms height_shift
#print axioms scale
#print axioms scale_large
#print axioms scale_growth
#print axioms ramp
#print axioms cutoff
#print axioms cutoff_plateau
#print axioms cutoff_vanish
#print axioms cutoff_lipschitz
#print axioms cutoff_far
#print axioms gradient_separate
#print axioms gradient_sum_sq
end Paper1.Closure.Rigidity
end
