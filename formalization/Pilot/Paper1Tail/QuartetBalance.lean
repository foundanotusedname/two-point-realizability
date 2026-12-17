import Pilot.Paper1Tail.QuartetSurplus

/-! Fix the amplitude before increasing the cutoff. The same amplitude
works for every base intensity with the given decay envelope. -/
open Finset Paper1Full.Resampling
noncomputable section
namespace Paper1Tail.QuartetMesh
variable {d : ℕ} {A L : ℝ}

theorem demand_nonneg (hA : 0 ≤ A) (L : ℝ) (e z : Grid d) : 0 ≤ demand A L e z := by
  unfold demand
  exact mul_nonneg (by norm_num) (add_nonneg (tsum_nonneg fun h => weight_nonneg hA L e h _)
    (tsum_nonneg fun h => weight_nonneg hA L e h _))

theorem outgoing_upper (hA : 0 ≤ A) {e z : Grid d} (ha : ‖e‖ ≤ 1) (hr : 1 ≤ ‖z‖) :
    outgoing A L e z ≤ (5:ℝ)^d * (A/(‖z‖^2)^d) := by
  let S := mesh (0 : Grid d) (‖z‖+1)
  have ho (y : Grid d) (hy : y ∉ S) : weight A L e z y = 0 :=
    Classical.byContradiction fun ht => hy (support_mesh ha ht)
  have hc : (S.card:ℝ) ≤ (5*‖z‖)^d := by
    unfold S
    rw [mesh_card]
    apply pow_le_pow_left₀ (by positivity)
    linarith [Nat.floor_le (show 0 ≤ ‖z‖+1 by positivity)]
  have he := cancel_scale (by linarith : 0 < ‖z‖) 5 1 A (by norm_num) d
  simp only [one_pow,one_mul,div_one] at he
  unfold outgoing
  rw [tsum_eq_sum ho,← he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ A/(‖z‖^3)^d))
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun y _ => ?_
  unfold weight
  split
  · exact le_rfl
  · positivity

def correction (a : Grid d → ℝ) (A L : ℝ) (e z : Grid d) : ℝ :=
  if L ≤ ‖z‖ then outgoing A L e z - demand A L e z - a z else 0

theorem balance (hd : 3 ≤ d) {B : ℝ} (hb : 0 ≤ B) :
    ∃ A : ℝ, 0 < A ∧ ∀ L : ℝ, 200000 ≤ L → ∀ e : Grid d, ‖e‖ ≤ 1 →
    ∀ a : Grid d → ℝ, (∀ z, 0 ≤ a z) → (∀ z, L ≤ ‖z‖ → a z ≤ B / (‖z‖^2)^d) →
    ∀ z, 0 ≤ correction a A L e z ∧ correction a A L e z ≤ (5:ℝ)^d * (A/(‖z‖^2)^d) ∧
      a z + correction a A L e z + demand A L e z - outgoing A L e z =
        if L ≤ ‖z‖ then 0 else a z + demand A L e z := by
  let A := (B+1)/((0.00099:ℝ)^d/3)
  have hp : 0 < A := by unfold A; positivity
  refine ⟨A,hp,?_⟩
  intro L hl e ha a hn ht z
  have hi := demand_nonneg hp.le L e z
  by_cases hz : L ≤ ‖z‖
  · have h1 := surplus hd hp.le ha hl hz
    rw [← mul_div_assoc,show (0.00099:ℝ)^d/3*A = B+1 by unfold A;field_simp;ring] at h1
    have h2 := (ht z hz).trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))
    have h3 := outgoing_upper (L:=L) hp.le ha (show 1 ≤ ‖z‖ by linarith)
    rw [correction,if_pos hz,if_pos hz]
    exact ⟨by linarith,by linarith [hn z],by ring⟩
  · have ho : outgoing A L e z = 0 := by simp [outgoing,weight,hz]
    simp only [correction,if_neg hz,ho,add_zero,sub_zero]
    exact ⟨le_rfl,by positivity,True.intro⟩

#print axioms demand_nonneg
#print axioms outgoing_upper
#print axioms balance
end Paper1Tail.QuartetMesh
end
