import Pilot.Paper1Tail.PivotalCompare
import Pilot.Paper1Tail.PivotalThreshold

/-! The variance deficit at a finite stage controls the entire exterior
covariance mass of the limiting field. The norm on `Grid d` is the sup norm. -/
open MeasureTheory Finset Paper1Full.Resampling
noncomputable section
namespace Paper1Tail.Pivotal
variable {d : ℕ} {φ : ℝ}

theorem deficit (d : ℕ) (hφ : 0 ≤ φ ∧ φ ≤ 1) (k : ℕ) :
    φ - moment φ k (0 : Grid d) ≤ (source d).real (pending φ k 0) / 4 := by
  let Y := fun ω : Field d => loads φ ω k 0
  have hy : Integrable Y (source d) := bounded_integrable
    (show Measurable Y from (measurable_pi_apply 0).comp (loads_measurable φ k))
    (fun ω => loads_range hφ ω k 0)
  have hi : Integrable (fun ω => Y ω * Y ω) (source d) := loads_product_integrable hφ k 0 0
  have he : (∫ ω, Y ω - Y ω * Y ω ∂source d) = φ - moment φ k (0 : Grid d) := by
    rw [integral_sub hy hi,show (∫ ω, Y ω ∂source d) = φ from loads_mean hφ k 0]
    rfl
  rw [← he]
  have hp := pending_measurable (d:=d) φ k 0
  refine (integral_mono (hy.sub hi) ((integrable_const (1/4:ℝ)).indicator hp) ?_).trans_eq ?_
  · intro ω
    change Y ω - Y ω * Y ω ≤ _
    by_cases h : ω ∈ pending φ k 0
    · rw [Set.indicator_of_mem h]
      nlinarith [sq_nonneg (Y ω - 1/2)]
    · rw [Set.indicator_of_not_mem h]
      have hb : binary (Y ω) := (binary_or_pending hφ ω k 0).resolve_right h
      rcases hb with hh|hh <;> simp [hh]
  · rw [integral_indicator_const _ hp,smul_eq_mul]
    ring

def tailTerm (φ t : ℝ) (x : Grid d) := if t < ‖x‖ then |cov φ x| else 0

theorem tail_summable (hd : 0 < d) (hφ : 0 ≤ φ ∧ φ ≤ 1) (t : ℝ) :
    Summable (tailTerm (d:=d) φ t) := by
  refine Summable.of_nonneg_of_le (fun x => ?_) (fun x => ?_) (cov_hasSum hd hφ).summable.abs
  · unfold tailTerm
    split <;> positivity
  · unfold tailTerm
    split <;> simp [abs_nonneg]

theorem tail_le (hd : 0 < d) (hφ : 0 ≤ φ ∧ φ ≤ 1) (S : Finset (Grid d)) (hz : 0 ∈ S)
    {t : ℝ} (hs : ∀ x ∈ S, ‖x‖ ≤ t) : ∑' x : Grid d, tailTerm φ t x ≤ ∑ x ∈ S, cov φ x := by
  let f := fun x : Grid d => if x ∈ S then cov φ x else 0
  have hf : HasSum f (∑ x ∈ S, cov φ x) := by
    have he : (∑ x ∈ S, f x) = ∑ x ∈ S, cov φ x := sum_congr rfl fun x hx => if_pos hx
    rw [← he]
    exact hasSum_sum_of_ne_finset_zero (s:=S) (fun x hx => if_neg hx)
  have hh := hf.sub (cov_hasSum hd hφ)
  rw [sub_zero] at hh
  refine ((tail_summable hd hφ t).tsum_le_tsum ?_ hh.summable).trans_eq hh.tsum_eq
  intro x
  change tailTerm φ t x ≤ f x - cov φ x
  by_cases hx : x ∈ S
  · simp [f,hx,tailTerm,not_lt.mpr (hs x hx)]
  · have hn := cov_nonpos hd hφ (show x ≠ 0 from fun e => hx (e.symm ▸ hz))
    simp only [f,if_neg hx,zero_sub,tailTerm,abs_of_nonpos hn]
    split <;> simp [hn]

theorem box_norm {r : ℕ} {x : Grid d} (hx : x ∈ box d r) : ‖x‖ ≤ (r : ℝ) := by
  rw [pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)]
  intro i
  rw [Int.norm_eq_abs,abs_le]
  exact_mod_cast (box_mem x).mp hx i

theorem covariance_tail (hd : 0 < d) (hφ : 0 ≤ φ ∧ φ ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    (∑' x : Grid d, tailTerm φ t x) ≤ (36:ℝ)^d/(1+t)^d := by
  refine dyadic_to_real d (fun r => ∑' x : Grid d, tailTerm φ r x) ?_ ?_ ?_ ht
  · intro a b hab
    refine (tail_summable hd hφ b).tsum_le_tsum (fun x => ?_) (tail_summable hd hφ a)
    by_cases hx : b < ‖x‖
    · simp [tailTerm,hx,hab.trans_lt hx]
    · rw [tailTerm,if_neg hx,tailTerm]
      split <;> positivity
  · intro a ha
    refine (tail_le hd hφ {0} (mem_singleton_self _) (t:=a) (by simpa using ha)).trans ?_
    rw [sum_singleton,cov_zero hd hφ]
    nlinarith [sq_nonneg (φ-1/2)]
  · intro k
    have hz : (0 : Grid d) ∈ box d (scale k) := by rw [box_mem];simp
    have hs (x : Grid d) (hx : x ∈ box d (scale k)) : ‖x‖ ≤ 4 * (scale k : ℝ) :=
      (box_norm hx).trans (by linarith [Nat.cast_nonneg (α:=ℝ) (scale k)])
    refine (tail_le hd hφ _ hz hs).trans ((finite_sum_upper hd hφ (box d (scale k)) (k+1) (fun _ h => h)).trans
      ((deficit d hφ (k+1)).trans ?_))
    exact (div_le_self measureReal_nonneg (by norm_num : (1:ℝ) ≤ 4)).trans (pending_bound hφ k 0)

#print axioms deficit
#print axioms tail_summable
#print axioms tail_le
#print axioms box_norm
#print axioms covariance_tail
end Paper1Tail.Pivotal
end
