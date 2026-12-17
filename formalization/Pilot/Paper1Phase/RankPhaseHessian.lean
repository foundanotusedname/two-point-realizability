import Pilot.Paper1Phase.RankPhaseProjection
import Pilot.Paper1Phase.RankPhaseSupport

/-! Positive definiteness for the mixed-sign endpoint and its entire segment. -/
open Finset Paper1Full.Resampling Paper1.Closure Paper1.Boxes Paper1.Closure.Spectral
open scoped Classical
noncomputable section
namespace Paper1.RankPhase
set_option maxHeartbeats 1200000
variable {d n m : ℕ} {v t : ℝ}

theorem sum_by_diff (g : Site d n → Site d n → ℝ) (f : Grid d → ℝ) :
    (∑ x, ∑ y, g x y * f (diff x y)) =
      ∑ h ∈ offsets d n, (∑ x, ∑ y, if diff x y = h then g x y else 0) * f h := by
  simp only [sum_mul,ite_mul,zero_mul]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro x _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [sum_ite_eq,if_pos ((mem_offsets _).mpr ⟨x,y,rfl⟩)]

theorem moment_gap (i : Fin d) (hm : 0 < m) (hn : m ∣ n) (hs : m < n)
    {w : Fin d → ℝ} (hw : w ≠ 0) :
    let K := (Fintype.card (Label i m n):ℝ)
    K * (∑ h ∈ offsets d n, block i m h * dot h w ^ 2) <
      ∑ h ∈ offsets d n, window n h * dot h w ^ 2 := by
  intro K
  have h₀ := sum_by_diff (fun x y : Site d n => if label i m x = label i m y then 1 else 0)
    (fun h => dot h w ^ 2)
  have h₁ := sum_by_diff (fun _ _ : Site d n => 1) (fun h => dot h w ^ 2)
  simp only [ite_mul,one_mul,zero_mul,block_count hm hn,mul_assoc,← mul_sum] at h₀
  simp only [one_mul,box_count (hm.trans hs),mul_assoc,← mul_sum] at h₁
  have h := box_strict i hm hn hs hw
  rw [h₀,h₁,mul_left_comm] at h
  have hn' : (0:ℝ) < n := by exact_mod_cast (hm.trans hs)
  exact lt_of_mul_lt_mul_left h (pow_nonneg hn'.le _)

theorem segment_form_pos (i : Fin d) (hm : 2 ≤ m) (hn : m ∣ n) (hs : m < n)
    (hk : m+2 ≤ Fintype.card (Label i m n)) (hv : 0 < v) (ht : t ∈ Set.Icc (0:ℝ) 1)
    {w : Fin d → ℝ} (hw : w ≠ 0) :
    let K := (Fintype.card (Label i m n):ℝ)
    0 < ∑ h ∈ offsets d n, -segment i m n K v t h * dot h w ^ 2 := by
  intro K
  let B := ∑ h ∈ offsets d n, block i m h * dot h w ^ 2
  let W := ∑ h ∈ offsets d n, window n h * dot h w ^ 2
  have hK : (2:ℝ) ≤ K := by unfold K; exact_mod_cast (show 2 ≤ Fintype.card (Label i m n) by omega)
  have hM : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hp : 0 < K - 1 := by linarith
  have hq : 0 < (m:ℝ)*K - 1 := by nlinarith
  have hb : 0 ≤ B := sum_nonneg fun h _ => mul_nonneg (block_nonneg i m h) (sq_nonneg _)
  have hg : K*B < W := moment_gap i (by omega) hn hs hw
  have hW : 0 < W := lt_of_le_of_lt (mul_nonneg (by linarith) hb) hg
  have he (h : Grid d) : -segment i m n K v t h * dot h w ^ 2 =
      (1-t) * (v / (K-1)) * (window n h * dot h w ^ 2 - K * (block i m h * dot h w ^ 2)) +
      t * (v / ((m:ℝ)*K-1)) * (window n h * dot h w ^ 2) := by
    by_cases hz : h = 0
    · simp [hz,dot]
    · simp only [segment,start,finish,if_neg hz]; ring
  simp only [he,sum_add_distrib,← mul_sum,sum_sub_distrib]
  change 0 < (1-t)*(v/(K-1))*(W-K*B) + t*(v/((m:ℝ)*K-1))*W
  have hP := div_pos hv hp
  have hQ := div_pos hv hq
  rcases ht.1.eq_or_lt with h|h
  · rw [← h,zero_mul,zero_mul,add_zero,sub_zero,one_mul]
    exact mul_pos hP (sub_pos.mpr hg)
  · exact add_pos_of_nonneg_of_pos
      (mul_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hP.le) (sub_nonneg.mpr hg.le))
      (mul_pos (mul_pos h hQ) hW)

theorem segment_posDef (i : Fin d) (hm : 2 ≤ m) (hn : m ∣ n) (hs : m < n)
    (hk : m+2 ≤ Fintype.card (Label i m n)) (hv : 0 < v) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    let C := segment i m n (Fintype.card (Label i m n)) v t
    (∀ h, h ∉ offsets d n → C h = 0) ∧ (hessian C (offsets d n)).PosDef := by
  intro C
  have hn' : 0 < n := by omega
  constructor
  · intro h hh
    have hz : h ≠ 0 := by
      rintro rfl
      exact hh ((offsets_iff _).mpr fun j => by simp [hn'])
    exact segment_vanish hm hs.le hz (window_zero hn' hh) i _ _ _
  constructor
  · ext a b
    simp only [Matrix.conjTranspose_apply,star_trivial,hessian_entry]
    exact sum_congr rfl fun _ _ => by ring
  · intro w hw
    rw [hessian_form]
    exact segment_form_pos i hm hn hs hk hv ht hw

#print axioms sum_by_diff
#print axioms moment_gap
#print axioms segment_form_pos
#print axioms segment_posDef
end Paper1.RankPhase
end
