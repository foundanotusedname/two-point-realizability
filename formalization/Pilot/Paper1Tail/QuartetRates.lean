import Pilot.Paper1Tail.QuartetSeparation

/-! Splitting requests into finitely many colours permits isolation at
uniform cost, even for arbitrarily large prescribed amplitudes. -/
open Finset Paper1Full.Resampling Paper1Tail.QuartetMesh
noncomputable section
namespace Paper1Tail.Request
variable {K d : ℕ} {s L A : ℝ}

def width (d : ℕ) (s : ℝ) := 1 / (10*(13*s)^d)
def gain (d : ℕ) := (1/(7:ℝ)^d)/(10*13^d)

theorem width_pos (d : ℕ) (hs : 0 < s) : 0 < width d s := by unfold width; positivity

theorem width_budget (hd : 0 < d) (hs : 1 ≤ s) (hk : 2*(K:ℝ) ≤ s) :
    10*K*width d s ≤ 1/2 := by
  have hp : 0 < s := by linarith
  rw [width,← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith [le_self_pow₀ (show 1 ≤ 13*s by linarith) hd.ne']

theorem width_drop (hd : 0 < d) (hs : 0 < s) {u : ℝ} (hu : 2*s ≤ u) :
    2 * width d u ≤ width d s := by
  have hp : 0 < u := by linarith
  have h : 2*(13*s)^d ≤ (13*u)^d := by
    refine (mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num : (1:ℝ) ≤ 2) hd.ne')
      (by positivity : 0 ≤ (13*s)^d)).trans ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) d
  rw [width,width,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem window_cost (hs : 1 ≤ s) (x : Grid d) (S : Finset (Grid d)) :
    (((mesh x (6*s) \ S).card):ℝ) * (5 * width d s) ≤ 1/2 := by
  have hp : 0 < s := by linarith
  have hw := width_pos d hp
  refine (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card sdiff_subset)).trans
    (exclusion_card hs x)) (by positivity : 0 ≤ 5 * width d s)).trans ?_
  unfold width
  apply le_of_eq
  field_simp
  ring

theorem choose_colours (d : ℕ) (A : ℝ) :
    ∃ K : ℕ, 0 < K ∧ A ≤ K * (gain d)^3 ∧ 5^d*A ≤ K * (gain d)^2 := by
  have hg : 0 < gain d := by unfold gain; positivity
  obtain ⟨K,hk⟩ := exists_nat_gt (max 0 (max (A / (gain d)^3) (5^d*A / (gain d)^2)))
  rw [max_lt_iff,max_lt_iff] at hk
  exact ⟨K,by exact_mod_cast hk.1,(div_le_iff₀ (by positivity)).mp hk.2.1.le,
    (div_le_iff₀ (by positivity)).mp hk.2.2.le⟩

theorem capacity {r B : ℝ} {n : ℕ} (hs : 0 < s) (hr : s ≤ r)
    (hb : B ≤ K * (gain d)^n) :
    B / (r^n)^d / 2 ≤ K * ((1/(7:ℝ)^d)^n * (width d s)^n / 2) := by
  have hrp : 0 < r := hs.trans_le hr
  have h1 := pow_le_pow_left₀ (pow_nonneg hs.le n) (pow_le_pow_left₀ hs.le hr n) d
  have h2 : 0 ≤ (K:ℝ)*gain d^n := by unfold gain; positivity
  refine (div_le_div_of_nonneg_right ((div_le_div_of_nonneg_right hb (by positivity)).trans
    (div_le_div_of_nonneg_left h2 (by positivity) h1)) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  have he : gain d / s^d = (1/(7:ℝ)^d) * width d s := by
    unfold gain width
    simp only [mul_pow,div_eq_mul_inv,mul_inv_rev]
    ring
  rw [← pow_mul,mul_comm n d,pow_mul, mul_div_assoc, ← div_pow,he,mul_pow]
  ring

#print axioms width_pos
#print axioms width_budget
#print axioms width_drop
#print axioms window_cost
#print axioms choose_colours
#print axioms capacity
end Paper1Tail.Request
end
