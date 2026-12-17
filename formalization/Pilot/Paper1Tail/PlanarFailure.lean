import Pilot.Paper1Tail.PlanarWindows
import Pilot.Paper1Tail.PlanarPriority
import Pilot.Paper1Tail.PlanarBudget

/-! The probability cost of inspecting all levels on the same sample.
Fresh priorities suffice even without conditioning on earlier success. -/
open MeasureTheory Set Paper1Tail.Kernel Paper1Phase.FluxReal Paper1Full.Resampling
noncomputable section
namespace Paper1Tail.Planar
attribute [local instance] Paper1Phase.FluxReal.uniform_prob
variable {I : Type} (q : I → Plane) {A B : ℝ}
    (hq : ∀ x y, x ≠ y → 1 ≤ dist (q x) (q y)) (hA : 1 ≤ A) (hB : 100 ≤ B)

def diskCost (A B : ℝ) := 16*((A+2)*B+1)^2

def geomCost (A B : ℝ) (p : ℕ) := diskCost A B * (4 * searchCost ⌈16*(B+1)^2⌉₊ (p+2))

theorem diskCost_nonneg : 0 ≤ diskCost A B := by unfold diskCost; positivity

theorem geomCost_nonneg (p : ℕ) : 0 ≤ geomCost A B p :=
  mul_nonneg diskCost_nonneg (mul_nonneg (by norm_num) (searchCost_nonneg _ _))

include hq hA hB

theorem mesh_candidates (r : ℕ → I → ℝ) (hr : ∀ i, Function.Injective (r i)) (k t i : ℕ)
    (hi : i ≤ k) : ∃ T : Finset I,
      (∀ x, mesh q B r i x → dist (q x) 0 ≤ workDisk A B k t (i+1) → x ∈ T) ∧
      (T.card : ℝ) ≤ diskCost A B * ((1+(t:ℝ))^2 * 10000^(k-i+1)) := by
  have ha : 0 < A := by linarith
  have hb : 0 < B := by linarith
  let L := (A+2*t)*B*100^(k-i)
  have hL : 0 ≤ L := by unfold L; positivity
  obtain ⟨T,hm,hc⟩ := separated_disk q (by positivity : 0 < (100:ℝ)^i) hL _
    (mesh_spaced q hq hB r hr i) 0
  refine ⟨T,fun x hx hd => (hm x).mpr ⟨hx,(hd.trans (workDisk_le A k t hb.le _)).trans_eq ?_⟩,
    hc.trans ?_⟩
  · unfold L readDisk
    rw [mul_assoc _ ((100:ℝ)^(k-i)),← pow_add,Nat.sub_add_cancel hi]
    ring
  · have he : L+1 ≤ ((A+2)*B+1)*(1+t)*100^(k-i+1) := by
      have h₁ : (A+2*t)*B+1 ≤ ((A+2)*B+1)*(1+t) := by
        linarith [show 0 ≤ A*B*t by positivity,show 0 ≤ (t:ℝ) by positivity,show 0 < B by positivity]
      have h₂ : 1 ≤ (100:ℝ)^(k-i) := one_le_pow₀ (by norm_num)
      refine le_trans (b:=((A+2*t)*B+1)*100^(k-i)) ?_ (mul_le_mul h₁
        (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)) (by positivity) (by positivity))
      unfold L
      linarith
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he 2)
      (by norm_num : (0:ℝ) ≤ 16)).trans_eq ?_
    rw [mul_pow,mul_pow,← pow_mul,mul_comm (k-i+1) 2,pow_mul]
    unfold diskCost
    norm_num
    ring

variable [Countable I]

theorem badRow_bound (k t i : ℕ) (hi : i ≤ k) :
    (rows I).real (badRow q A B k t i) ≤ diskCost A B * ((1+(t:ℝ))^2 * 10000^(k-i+1) *
      ((⌈16*(B+1)^2⌉₊:ℝ)^(depthAt k t i) / (depthAt k t i+1).factorial)) := by
  refine refresh_bound i _ (badRow_meas q A B k t i) ?_
  filter_upwards [rows_injective] with r hr
  obtain ⟨N,hn,hd⟩ := mesh_degree q hq hB r hr i
  obtain ⟨T,hm,hc⟩ := mesh_candidates q hq hA hB r hr k t i hi
  let U (x : I) := {u | descends (conflict q B i) (mesh q B r i) u (depthAt k t i) x}
  have he : {u | Function.update r i u ∈ badRow q A B k t i} ⊆ ⋃ x ∈ T, U x := by
    rintro u ⟨x,hx,h⟩
    rw [mesh_before q B r i i le_rfl,Function.update_self] at h
    have hv : mesh q B r i x := by
      cases hn' : depthAt k t i <;> rw [hn',descends] at h
      · exact h
      · exact h.1
    exact Set.mem_iUnion₂.mpr ⟨x,hm x hv hx,h⟩
  refine (measureReal_mono he).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum (s:=T) fun x _ => path_bound N _ _ hn hd (depthAt k t i) x).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc (diskCost A B)]
  exact mul_le_mul_of_nonneg_right hc (by positivity)

theorem budget_failure (p k t : ℕ) (ht : 1 ≤ t) :
    (rows I).real {r | ¬ passes q A B k t r} ≤ geomCost A B p / (t:ℝ)^p := by
  have he : {r | ¬ passes q A B k t r} ⊆ ⋃ i ∈ Finset.range (k+1), badRow q A B k t i := by
    intro r hr
    by_contra hn
    exact hr (fun i hi h => hn (Set.mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr (by omega),h⟩))
  refine (measureReal_mono he).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum (s:=Finset.range (k+1)) fun i hi =>
    badRow_bound q hq hA hB k t i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).trans ?_
  rw [← Finset.mul_sum,geomCost,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (budget_sum _ p t k ht) diskCost_nonneg

#print axioms diskCost_nonneg
#print axioms geomCost_nonneg
#print axioms mesh_candidates
#print axioms badRow_bound
#print axioms budget_failure
end Paper1Tail.Planar
end
