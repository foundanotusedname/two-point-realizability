import Pilot.Paper1Tail.QuartetBalance

/-! Explicit bound for each dyadic shell. The estimate uses only the
upper decay envelope and lattice point counting. -/
open Finset Paper1Full.Resampling
noncomputable section
namespace Paper1Tail.QuartetMesh
variable {d : ℕ} {A L : ℝ}

def shell (d : ℕ) (s : ℝ) := (mesh (0 : Grid d) (2*s)).filter (fun x => s ≤ ‖x‖ ∧ ‖x‖ < 2*s)

theorem shell_mem {s : ℝ} (hs : 1 ≤ s) (x : Grid d) :
    x ∈ shell d s ↔ s ≤ ‖x‖ ∧ ‖x‖ < 2*s := by
  rw [shell,mem_filter,in_mesh _ _ (by linarith),sub_zero]
  exact ⟨fun h => h.2,fun h => ⟨h.2.le,h⟩⟩

theorem shell_bound {s : ℝ} (hs : 1 ≤ s) (hA : 0 ≤ A) {e : Grid d} (ha : ‖e‖ ≤ 1) :
    (∑ x ∈ shell d s, outgoing A L e x) ≤ 25^d * A / s^d := by
  have hp : 0 < s := by linarith
  have hc : ((shell d s).card:ℝ) ≤ (5*s)^d := by
    refine (Nat.cast_le.mpr (card_filter_le _ _)).trans ?_
    rw [mesh_card]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Nat.floor_le (show 0 ≤ 2*s by positivity)]) d
  let u := (5:ℝ)^d * (A/(s^2)^d)
  have hu : 0 ≤ u := by unfold u; positivity
  calc
    _ ≤ ∑ _x ∈ shell d s, u := by
      refine sum_le_sum fun x hx => ?_
      have hr := ((shell_mem hs x).mp hx).1
      refine (outgoing_upper hA ha (hs.trans hr)).trans ?_
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hA (by positivity : 0 < (s^2)^d)
        (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ hp.le hr _) _)) (by positivity)
    _ = ((shell d s).card:ℝ) * u := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (5*s)^d * u := mul_le_mul_of_nonneg_right hc hu
    _ = _ := by
      unfold u
      rw [mul_pow,show (25:ℝ) = 5*5 by norm_num,mul_pow,← pow_mul, mul_comm 2 d, pow_mul]
      field_simp
      ring

def majorant (A L : ℝ) (e : Grid d) (j : ℕ) (x : Grid d) : ℝ :=
  if x ∈ shell d (L*2^j) then outgoing A L e x else 0

theorem outgoing_nonneg (hA : 0 ≤ A) (L : ℝ) (e x : Grid d) : 0 ≤ outgoing A L e x :=
  tsum_nonneg fun _ => weight_nonneg hA L e x _

theorem majorant_nonneg (hA : 0 ≤ A) (L : ℝ) (e : Grid d) (j : ℕ) (x : Grid d) :
    0 ≤ majorant A L e j x := by
  unfold majorant
  split
  · exact outgoing_nonneg hA L e x
  · exact le_rfl

theorem majorant_summable (A L : ℝ) (e : Grid d) (j : ℕ) : Summable (majorant A L e j) :=
  summable_of_ne_finset_zero (s:=shell d (L*2^j)) (fun _ h => if_neg h)

theorem majorant_bound (hl : 1 ≤ L) (hA : 0 ≤ A) {e : Grid d} (ha : ‖e‖ ≤ 1) (j : ℕ) :
    (∑' x, majorant A L e j x) ≤ (25^d * A / L^d) * ((1:ℝ)/2^d)^j := by
  have hs := shell_bound (L:=L) (one_le_mul_of_one_le_of_one_le hl
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=j))) hA ha
  rw [tsum_eq_sum (s:=shell d (L*2^j)) (fun _ h => show majorant A L e j _ = 0 from if_neg h)]
  refine (sum_congr rfl (fun x hx => show majorant A L e j x = outgoing A L e x from if_pos hx)).trans_le
    (hs.trans_eq ?_)
  rw [mul_pow,← pow_mul,mul_comm j d,pow_mul,div_pow,one_pow,← div_div,← mul_div_assoc,mul_one]

#print axioms shell_mem
#print axioms shell_bound
#print axioms outgoing_nonneg
#print axioms majorant_nonneg
#print axioms majorant_summable
#print axioms majorant_bound
end Paper1Tail.QuartetMesh
end
