import Pilot.Paper1Tail.PlanarCertified
import Pilot.Paper1Tail.PlanarFailure

/-! Certified read disks are finite almost surely at every scale, and
have every prescribed integer power tail, with a constant uniform in k. -/
open MeasureTheory Set Filter Paper1Tail.Kernel Paper1Phase.FluxReal Paper1Full.Resampling
open scoped Topology
noncomputable section
namespace Paper1Tail.Planar
attribute [local instance] Paper1Phase.FluxReal.uniform_prob
variable {I : Type} [Countable I] (q : I → Plane) {A B : ℝ}
    (hq : ∀ x y, x ≠ y → 1 ≤ dist (q x) (q y)) (hA : 1 ≤ A) (hB : 100 ≤ B)

def radiusCost (A B : ℝ) (p : ℕ) := (1 + geomCost A B p) * (2*(A+2))^p

include hA in
theorem radiusCost_one (B : ℝ) (p : ℕ) : 1 ≤ radiusCost A B p :=
  one_le_mul_of_one_le_of_one_le (by linarith [geomCost_nonneg (A:=A) (B:=B) p])
    (one_le_pow₀ (by linarith))

include hq hA hB

theorem attempt_ae : ∀ᵐ r ∂rows I, ∀ k, ∃ t, succeeds q A B k r t := by
  refine ae_all_iff.mpr fun k => ?_
  rw [ae_iff,← measureReal_eq_zero_iff (measure_ne_top _ _)]
  have hl : Tendsto (fun t : ℕ => geomCost A B 1 / (t:ℝ)^1) atTop (𝓝 0) := by
    simp only [pow_one]
    exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds hl ?_) measureReal_nonneg
  filter_upwards [eventually_ge_atTop 1] with t ht
  refine (measureReal_mono ?_).trans (budget_failure q hq hA hB 1 k t ht)
  exact fun r hr hp => hr ⟨t,ht,hp⟩

theorem region_tail (p k : ℕ) {s : ℝ} (hs : 0 < s) : (rows I).real {r | s < region q A B k r} ≤
    radiusCost A B p * (B*100^k/s)^p := by
  have ha : 0 < A := by linarith
  have hb : 0 < B := by linarith
  have hc := geomCost_nonneg (A:=A) (B:=B) p
  rw [radiusCost,mul_assoc,← mul_pow]
  by_cases h : (A+2)*(B*100^k) ≤ s
  · let x := s/((A+2)*(B*100^k))
    let t := ⌊x⌋₊
    have hx : 1 ≤ x := (one_le_div (by positivity)).mpr h
    have ht : 1 ≤ t := Nat.le_floor (by simpa using hx)
    have ht' : 1 ≤ (t:ℝ) := by exact_mod_cast ht
    have htp : (0:ℝ) < t := by linarith
    have he : readDisk A B k t ≤ s := by
      have h₁ := (le_div_iff₀ (by positivity : 0 < (A+2)*(B*100^k))).mp (Nat.floor_le (by linarith : 0 ≤ x))
      have h₂ : A+2*(t:ℝ) ≤ t*(A+2) := by nlinarith
      exact (mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ B*100^k)).trans
        ((mul_assoc _ _ _).trans_le h₁)
    have hu : {r | s < region q A B k r} ⊆ {r | ¬passes q A B k t r} := by
      intro r hr hp
      exact not_le_of_gt (show s < region q A B k r from hr)
        ((readDisk_mono A B k hb.le (attempt_le q A B k (r:=r) (t:=t) ⟨ht,hp⟩)).trans he)
    refine ((measureReal_mono hu).trans (budget_failure q hq hA hB p k t ht)).trans ?_
    have hx' : x < (t:ℝ)+1 := Nat.lt_floor_add_one x
    unfold x at hx'
    have h₁ : 1/(t:ℝ) ≤ 2*(A+2)*(B*100^k/s) := by
      have h₂ := (div_le_iff₀ (by positivity : 0 < (A+2)*(B*100^k))).mp
        (by linarith : s/((A+2)*(B*100^k)) ≤ 2*t)
      rw [← mul_div_assoc,div_le_div_iff₀ htp hs]
      linarith
    rw [show geomCost A B p / (t:ℝ)^p = geomCost A B p * (1/t:ℝ)^p by rw [div_pow,one_pow,mul_one_div]]
    exact mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) h₁ _) (by positivity) (by positivity)
  · refine (measureReal_mono (subset_univ _)).trans (measureReal_univ_eq_one.trans_le ?_)
    apply one_le_mul_of_one_le_of_one_le (by linarith)
    apply one_le_pow₀
    rw [← mul_div_assoc,one_le_div hs]
    linarith

theorem region_two_ahead (j : ℕ) {s : ℝ} (hs : 0 < s) :
    (rows I).real {r | s < region q A B (j+2) r} ≤
      (radiusCost A B 4 * 10000^4) * (B*100^j/s)^4 := by
  refine (region_tail q hq hA hB 4 (j+2) hs).trans_eq ?_
  rw [pow_add]
  ring

#print axioms radiusCost_one
#print axioms attempt_ae
#print axioms region_tail
#print axioms region_two_ahead
end Paper1Tail.Planar
end
