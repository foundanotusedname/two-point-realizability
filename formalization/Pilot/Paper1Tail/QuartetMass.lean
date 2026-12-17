import Pilot.Paper1Tail.QuartetShell

/-! Absolute convergence before cancellation, and the short-edge budget. -/
open Finset Paper1Full.Resampling
noncomputable section
namespace Paper1Tail.QuartetMesh
variable {d : ℕ} {A L : ℝ}

theorem shell_cover (hl : 1 ≤ L) {x : Grid d} (hx : L ≤ ‖x‖) :
    ∃ j : ℕ, x ∈ shell d (L*2^j) := by
  have hp : 0 < L := by linarith
  obtain ⟨j,h1,h2⟩ := exists_nat_pow_near ((one_le_div hp).mpr hx) (by norm_num : (1:ℝ) < 2)
  rw [le_div_iff₀ hp] at h1
  rw [div_lt_iff₀ hp,pow_succ] at h2
  refine ⟨j,(shell_mem (one_le_mul_of_one_le_of_one_le hl (one_le_pow₀ (by norm_num))) x).mpr ?_⟩
  constructor <;> linarith

theorem majorant_total (hd : 0 < d) (hl : 1 ≤ L) (hA : 0 ≤ A) {e : Grid d} (ha : ‖e‖ ≤ 1) :
    Summable (fun u : ℕ × Grid d => majorant A L e u.1 u.2) ∧
    (∑' j, ∑' x, majorant A L e j x) ≤ 2 * (25^d*A/L^d) := by
  let B := (25:ℝ)^d*A/L^d
  have hp : 0 < L := by linarith
  have hb : 0 ≤ B := by unfold B; positivity
  have h (j : ℕ) : (∑' x, majorant A L e j x) ≤ B * (1/2:ℝ)^j := by
    refine (majorant_bound hl hA ha j).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (by positivity) ?_ j) hb)
    exact one_div_le_one_div_of_le (by norm_num) (le_self_pow₀ (by norm_num) hd.ne')
  have hg := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left B
  have hs := Summable.of_nonneg_of_le (fun j => tsum_nonneg (majorant_nonneg hA L e j)) h hg.summable
  refine ⟨(summable_prod_of_nonneg (f:=fun u : ℕ × Grid d => majorant A L e u.1 u.2)
    (fun u => majorant_nonneg hA L e u.1 u.2)).mpr ⟨majorant_summable A L e,hs⟩,?_⟩
  refine (hs.tsum_le_tsum h hg.summable).trans (hg.tsum_eq.trans_le ?_)
  change B * (1-(1/2:ℝ))⁻¹ ≤ 2 * B
  norm_num
  exact le_of_eq (mul_comm _ _)

theorem compare_double_sum {X : Type} (f : ℕ → X → ℝ) (g : X → ℝ) {B : ℝ}
    (hn : ∀ j x, 0 ≤ f j x) (hg : ∀ x, 0 ≤ g x)
    (hp : Summable (fun u : ℕ × X => f u.1 u.2))
    (ht : (∑' j, ∑' x, f j x) ≤ B) (hh : ∀ x, g x = 0 ∨ ∃ j, g x = f j x) :
    Summable g ∧ (∑' x, g x) ≤ B := by
  have hq := (summable_prod_of_nonneg (f:=fun u : X × ℕ => f u.2 u.1)
    (fun u => hn u.2 u.1)).mp hp.prod_symm
  have he (x : X) : g x ≤ ∑' j, f j x := by
    rcases hh x with ho|⟨j,hj⟩
    · exact ho.trans_le (tsum_nonneg fun i => hn i x)
    · exact hj.trans_le ((hq.1 x).le_tsum j (fun i _ => hn i x))
  have hs := Summable.of_nonneg_of_le hg he hq.2
  refine ⟨hs,(hs.tsum_le_tsum he hq.2).trans ?_⟩
  exact (Summable.tsum_comm (f:=f) hp).trans_le ht

theorem total_mass (hd : 0 < d) (hl : 1 ≤ L) (hA : 0 ≤ A) {e : Grid d} (ha : ‖e‖ ≤ 1) :
    Summable (outgoing A L e) ∧ (∑' x, outgoing A L e x) ≤ 2 * (25^d*A/L^d) := by
  obtain ⟨hp,ht⟩ := majorant_total hd hl hA ha
  refine compare_double_sum (majorant A L e) (outgoing A L e) (majorant_nonneg hA L e)
    (outgoing_nonneg hA L e) hp ht ?_
  intro x
  by_cases hx : L ≤ ‖x‖
  · obtain ⟨j,hj⟩ := shell_cover hl hx
    exact Or.inr ⟨j,(if_pos hj).symm⟩
  · exact Or.inl (by simp [outgoing,weight,hx])

#print axioms compare_double_sum
#print axioms shell_cover
#print axioms majorant_total
#print axioms total_mass
end Paper1Tail.QuartetMesh
end
