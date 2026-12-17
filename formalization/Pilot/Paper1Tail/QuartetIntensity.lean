import Pilot.Paper1Tail.QuartetMesh

/-! The lower and upper counting estimates give a positive surplus without
passing to a continuum approximation. All sums are over the integer lattice. -/
open Finset Paper1Full.Resampling
open scoped Classical
noncomputable section
namespace Paper1Tail.QuartetMesh
variable {d : ℕ} {A L : ℝ}

def weight (A L : ℝ) (e h y : Grid d) : ℝ :=
  if L ≤ ‖h‖ ∧ near e h y then A / (‖h‖^3)^d else 0

theorem weight_nonneg (hA : 0 ≤ A) (L : ℝ) (e h y : Grid d) : 0 ≤ weight A L e h y := by
  unfold weight
  split <;> positivity

theorem weight_symm (A L : ℝ) (e h y : Grid d) : weight A L e h (h-e-y) = weight A L e h y := by
  have he : h-(h-e-y+(h-e-y)+e) = -(h-(y+y+e)) := by abel
  simp only [weight,near,he,norm_neg]

theorem support_mesh {e h y : Grid d} (ha : ‖e‖ ≤ 1) (hw : weight A L e h y ≠ 0) :
    y ∈ mesh 0 (‖h‖+1) := by
  have hh : near e h y := by
    by_contra hc
    simp [weight,hc] at hw
  rw [in_mesh _ _ (by positivity),sub_zero]
  have h1 := norm_sub_le (y+y+e) e
  rw [add_sub_cancel_right,twice] at h1
  have h2 := norm_sub_norm_le (y+y+e) h
  rw [norm_sub_rev] at h2
  unfold near at hh
  linarith [norm_nonneg h]

theorem outgoing_lower (hA : 0 ≤ A) {e h : Grid d} (ha : ‖e‖ ≤ 1) (hl : 200000 ≤ L)
    (hr : L ≤ ‖h‖) : (0.00099 * ‖h‖)^d * (A/(‖h‖^3)^d) ≤ ∑' y, weight A L e h y := by
  obtain ⟨S,hs,hc⟩ := lower_mesh e h (hl.trans hr)
  have hw : Summable (weight A L e h) := summable_of_ne_finset_zero (s:=mesh 0 (‖h‖+1))
    (fun y hy => Classical.byContradiction fun hn => hy (support_mesh ha hn))
  refine (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ A/(‖h‖^3)^d)).trans ?_
  have he : (∑ y ∈ S, weight A L e h y) = (S.card:ℝ) * (A/(‖h‖^3)^d) := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl fun y hy => if_pos ⟨hr,hs _ hy⟩
  rw [← he]
  exact hw.sum_le_tsum S (fun y _ => weight_nonneg hA L e h y)

theorem incoming_upper (hA : 0 ≤ A) (L : ℝ) {e z y a : Grid d} (ha : ‖a‖ ≤ 1)
    (hr : 200000 ≤ ‖z‖) (he : y+y+e = z+z+a) :
    (∑' h, weight A L e h y) ≤ (0.0041 * ‖z‖)^d * (A/((1.99*‖z‖)^3)^d) := by
  let S := mesh (z+z+a) (0.00201*‖z‖)
  have hh (h : Grid d) (hm : near e h y) : 1.99*‖z‖ ≤ ‖h‖ ∧ h ∈ S := by
    unfold near at hm
    rw [he] at hm
    exact incoming h z a hr ha hm
  have ho (h : Grid d) (hm : h ∉ S) : weight A L e h y = 0 := by
    have hn : ¬near e h y := fun ht => hm (hh h ht).2
    simp [weight,hn]
  rw [tsum_eq_sum ho]
  have hz : 0 < ‖z‖ := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (upper_mesh (z+z+a) z hr)
    (by positivity : 0 ≤ A/((1.99*‖z‖)^3)^d))
  change _ ≤ (S.card:ℝ) * _
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun h _ => ?_
  unfold weight
  split
  · rename_i hq
    refine div_le_div_of_nonneg_left hA (pow_pos (pow_pos (mul_pos (by norm_num) hz) _) _) ?_
    exact (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) (hh h hq.2).1 _) _)
  · positivity

#print axioms weight_nonneg
#print axioms weight_symm
#print axioms support_mesh
#print axioms outgoing_lower
#print axioms incoming_upper
end Paper1Tail.QuartetMesh
end
