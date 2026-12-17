import Pilot.Paper1Tail.PivotalTotal
import Pilot.Paper1Tail.PivotalLimit

/-! Finite-set comparison, with no summability assumption. Enlarging a
set containing zero can only decrease its covariance sum. At each fixed
stage the larger box has exact sum zero. -/
open MeasureTheory Finset Filter Paper1Full.Resampling
open scoped Topology
noncomputable section
namespace Paper1Tail.Pivotal
variable {d : ℕ} {φ : ℝ}

theorem sum_decreases {S T : Finset (Grid d)} (h : S ⊆ T) (hz : 0 ∈ S)
    {f : Grid d → ℝ} (hn : ∀ x, x ≠ 0 → f x ≤ 0) : ∑ x ∈ T, f x ≤ ∑ x ∈ S, f x := by
  rw [← sum_sdiff h]
  exact add_le_of_nonpos_left (sum_nonpos fun x hx => hn x (fun he => (mem_sdiff.mp hx).2 (he.symm ▸ hz)))

theorem moment_antitone (hφ : 0 ≤ φ ∧ φ ≤ 1) {x : Grid d} (hx : x ≠ 0) :
    Antitone (fun k => moment φ k x) := antitone_nat_of_succ_le (fun k => loads_product hφ k hx.symm)

theorem moment_le (hφ : 0 ≤ φ ∧ φ ≤ 1) {x : Grid d} (hx : x ≠ 0) (k : ℕ) :
    moment φ k x - φ^2 ≤ 0 := by
  apply sub_nonpos.mpr
  exact (moment_antitone hφ hx (Nat.zero_le k)).trans (by simp [moment,loads,pow_two])

theorem cov_le_moment (hd : 0 < d) (hφ : 0 ≤ φ ∧ φ ≤ 1) {x : Grid d} (hx : x ≠ 0) (k : ℕ) :
    cov φ x ≤ moment φ k x - φ^2 := by
  refine sub_le_sub ?_ le_rfl
  apply le_of_tendsto (product_limit hd hφ 0 x)
  exact (eventually_ge_atTop k).mono fun _ h => moment_antitone hφ hx h

theorem finite_sum_nonneg (hd : 0 < d) (hφ : 0 ≤ φ ∧ φ ≤ 1) (S : Finset (Grid d)) (hz : 0 ∈ S) :
    0 ≤ ∑ x ∈ S, cov φ x := by
  have hh : Tendsto (fun k => ∑ x ∈ S, (moment φ k x - φ^2)) atTop (𝓝 (∑ x ∈ S, cov φ x)) :=
    tendsto_finset_sum S (fun x _ => (product_limit hd hφ 0 x).sub_const _)
  apply ge_of_tendsto hh
  refine Eventually.of_forall fun k => ?_
  have h := moment_row hφ k (S ∪ box d (2^k)) subset_union_right
  exact h.symm.trans_le (sum_decreases subset_union_left hz (fun x hx => moment_le hφ hx k))

theorem finite_sum_upper (hd : 0 < d) (hφ : 0 ≤ φ ∧ φ ≤ 1) (S : Finset (Grid d)) (k : ℕ)
    (hs : box d (2^k) ⊆ S) : ∑ x ∈ S, cov φ x ≤ φ - moment φ k (0 : Grid d) := by
  have hz : (0 : Grid d) ∈ S := hs (by rw [box_mem];simp)
  have h := moment_row hφ k S hs
  rw [← sum_erase_add _ _ hz] at h ⊢
  rw [cov_zero hd hφ]
  have ht : ∑ x ∈ S.erase 0, cov φ x ≤ ∑ x ∈ S.erase 0, (moment φ k x - φ^2) :=
    sum_le_sum fun _ hx => cov_le_moment hd hφ (mem_erase.mp hx).1 k
  linarith

theorem cov_hasSum (hd : 0 < d) (hφ : 0 ≤ φ ∧ φ ≤ 1) : HasSum (cov (d:=d) φ) 0 := by
  have hm : Tendsto (fun k => φ - moment φ k (0 : Grid d)) atTop (𝓝 0) := by
    have he := product_limit hd hφ (0 : Grid d) 0
    have hz := cov_zero hd hφ
    unfold cov at hz
    have hi : (∫ ω, value φ (0 : Grid d) ω * value φ 0 ω ∂source d) = φ := by linarith
    rw [hi] at he
    simpa only [sub_self] using (tendsto_const_nhds (x:=φ)).sub he
  apply tendsto_order.mpr
  constructor
  · intro b hb
    filter_upwards [eventually_ge_atTop ({0} : Finset (Grid d))] with S hs
    exact hb.trans_le (finite_sum_nonneg hd hφ S (hs (mem_singleton_self _)))
  · intro b hb
    obtain ⟨k,hk⟩ := (hm.eventually (gt_mem_nhds hb)).exists
    filter_upwards [eventually_ge_atTop (box d (2^k))] with S hs
    exact (finite_sum_upper hd hφ S k hs).trans_lt hk

#print axioms sum_decreases
#print axioms moment_antitone
#print axioms moment_le
#print axioms cov_le_moment
#print axioms finite_sum_nonneg
#print axioms finite_sum_upper
#print axioms cov_hasSum
end Paper1Tail.Pivotal
end
