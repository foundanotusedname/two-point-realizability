import Pilot.Paper1Tail.QuartetEdges
import Pilot.Paper1Tail.QuartetLocal

/-! A long base edge forces its endpoints to have survived independently at a
smaller dyadic scale. This gives the required inverse square volume bound. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1Full.Conservation
open Paper1Full.AnchorDensity Paper1Full.RiskSummability Paper1Tail.Reserve
open Paper1Tail.Pivotal (scale scale_pos)
noncomputable section
namespace Paper1Tail.Pairing
variable {d : ℕ} {D : Finset (Grid d)}

theorem box_length {n : ℕ} {x : Grid d} (hx : x ∈ box d n) : ‖x‖ ≤ (n : ℝ) := by
  rw [pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)]
  intro i
  rw [Int.norm_eq_abs,abs_le]
  exact_mod_cast (box_mem x).mp hx i

theorem survives_reads (hD : D ⊆ box d 1) (x : Grid d) (k : ℕ) :
    reads (window x (4*scale k)) (survives D (k+1) x) := by
  intro ω ω' he
  have hh := active_local hD ω ω' (k+1) x (fun u hu => he (x+u) (mem_image.mpr ⟨u,hu,rfl⟩))
  simp only [survives,Set.mem_setOf_eq,hh]

theorem long_survives {x y : Grid d} {k : ℕ} (h : (scale k:ℝ) < ‖y-x‖) :
    edge D x y ⊆ survives D (k+1) x := by
  intro ω he
  obtain ⟨hn,j,hj⟩ := he
  have ht : k < j := by
    by_contra! hle
    have hm : (scale j:ℝ) ≤ scale k := by
      exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.add_le_add_right hle 1))
    have hb : nextMate D ω j x - x ∈ box d (scale j) := mate_range _ _ _ _ _
    rw [hj] at hb
    exact (not_le_of_gt h) ((box_length hb).trans hm)
  exact active_before D ht (active_of_step D hn hj)

theorem dyadic_edge_bound (hD : D ⊆ box d 1) {x y : Grid d} {k : ℕ}
    (h : 8 * (scale k:ℝ) < ‖y-x‖) :
    (law d).real (edge D x y) ≤ ((4:ℝ)^d / (scale k:ℝ)^d)^2 := by
  have hs : (scale k:ℝ) < ‖y-x‖ := by linarith [Nat.cast_nonneg (α:=ℝ) (scale k)]
  have ht : (scale k:ℝ) < ‖x-y‖ := by rw [norm_sub_rev]; exact hs
  have hd : y-x ∉ box d (2*(4*scale k)) := by
    intro hm
    have hb := box_length hm
    push_cast at hb
    linarith
  have hi : edge D x y ⊆ survives D (k+1) x ∩ survives D (k+1) y :=
    fun _ hω => ⟨long_survives hs hω,long_survives ht (edge_symm D hω)⟩
  refine (measureReal_mono hi).trans ?_
  rw [independent (labelLaw d) (separated hd) (survives_meas _ _ _) (survives_meas _ _ _)
    (survives_reads hD x k) (survives_reads hD y k),sq]
  exact mul_le_mul (survival_bound D k x) (survival_bound D k y) measureReal_nonneg (by positivity)

theorem distant_scale {r : ℝ} (hr : 32 ≤ r) : ∃ k, 8 * (scale k:ℝ) < r ∧ r ≤ 32 * (scale k:ℝ) := by
  obtain ⟨k,ha,hb⟩ := exists_nat_pow_near (show 1 ≤ r / 32 by linarith) (by norm_num : (1:ℝ) < 2)
  refine ⟨k,?_⟩
  simp only [scale,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,pow_succ] at hb ⊢
  constructor <;> linarith

theorem edge_bound (hD : D ⊆ box d 1) {x y : Grid d} (hr : 32 ≤ ‖y-x‖) :
    (law d).real (edge D x y) ≤ (16384:ℝ)^d / (‖y-x‖^2)^d := by
  obtain ⟨k,ha,hb⟩ := distant_scale hr
  refine (dyadic_edge_bound hD ha).trans ?_
  have hp : 0 < (scale k:ℝ) := by exact_mod_cast scale_pos k
  have hn : 0 < ‖y-x‖ := by linarith
  rw [← div_pow,← div_pow,pow_right_comm]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  rw [div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_le_sq₀ hn.le (by positivity : 0 ≤ 32 * (scale k:ℝ)) |>.mpr hb]

#print axioms box_length
#print axioms survives_reads
#print axioms long_survives
#print axioms dyadic_edge_bound
#print axioms distant_scale
#print axioms edge_bound
end Paper1Tail.Pairing
end
