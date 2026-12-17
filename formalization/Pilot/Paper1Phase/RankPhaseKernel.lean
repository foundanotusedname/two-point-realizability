import Pilot.Paper1Phase.RankPhaseCounts
import Pilot.Paper1Phase.RankPhaseBlocks
import Pilot.Paper1Closure.LegalProjection

/-! The two explicit covariance kernels as actual fixed-count box laws. -/
open Finset Paper1Full.Resampling Paper1.Closure Paper1.Boxes Paper1.Boxes.Mixed
open scoped Classical
noncomputable section
namespace Paper1.RankPhase
set_option maxHeartbeats 1400000
variable {d n m l k : ℕ} {i : Fin d} {K φ t : ℝ}

theorem same_point_count (n : ℕ) (h : Grid d) :
    (∑ x : Site d n, ∑ y : Site d n, if diff x y = h then
      (if x = y then (1:ℝ) else 0) else 0) = (n:ℝ)^d * (if h = 0 then 1 else 0) := by
  have he (x y : Site d n) :
      (if diff x y = h then (if x = y then (1:ℝ) else 0) else 0) =
      (if x = y then (if h = 0 then 1 else 0) else 0) := by
    by_cases hxy : x = y
    · simp only [if_pos hxy,(diff_zero_iff _ _).mpr hxy,eq_comm (a:=(0:Grid d))]
    · simp [hxy]
  simp_rw [he]
  simp [Site,Fintype.card_fun]

theorem projected_kernel [NeZero n] {T : Type} [DecidableEq T] (π : Site d n → T)
    {p : Finset (Site d n) → ℝ} (hp : Legal k φ p) (h : Grid d) (b : ℝ)
    (hcov : ∀ x y, avg p (fun X => occ x X * occ y X) - φ^2 =
      φ*(1-φ) * (K*(if π x = π y then 1 else 0)-1) / (K-1))
    (hcount : (∑ x : Site d n, ∑ y : Site d n, if diff x y = h then
      (if π x = π y then (1:ℝ) else 0) else 0) = (n:ℝ)^d * b) :
    boxKernel φ p h = φ*(1-φ) * (K*b-window n h)/(K-1) := by
  rw [kernel_displacement hp,centered_displacement hp]
  let v := φ*(1-φ)
  have he (x y : Site d n) : (if diff x y = h then
      avg p (fun X => occ x X * occ y X) - φ^2 else 0) =
      v/(K-1) * (K * (if diff x y = h then (if π x = π y then 1 else 0) else 0) -
        (if diff x y = h then 1 else 0)) := by
    by_cases hh : diff x y = h
    · simp only [if_pos hh,hcov,v]; ring
    · simp [hh]
  simp_rw [he,← mul_sum,sum_sub_distrib]
  simp only [← mul_sum]
  rw [hcount,box_count (NeZero.pos n)]
  have hn : (n:ℝ)^d ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne n))
  rw [div_eq_iff hn]
  unfold v
  ring

theorem start_kernel [NeZero n] (i : Fin d) (hm : 0 < m) (hn : m ∣ n)
    (hl : l ≤ Fintype.card (Label i m n)) (ht : 2 ≤ Fintype.card (Label i m n)) :
    let K := (Fintype.card (Label i m n):ℝ)
    let ρ := (l:ℝ)/K
    boxKernel ρ (push (label i m) (uniform l : Finset (Label i m n) → ℝ)) =
      start i m n K (ρ*(1-ρ)) := by
  intro K ρ
  funext h
  apply projected_kernel (label i m) (push_legal _ (fiber_count i hm hn)
    (uniform_legal hl (by omega))) h (block i m h)
  · exact push_cov (label i m) hl ht
  · exact block_count hm hn i h

theorem finish_kernel [NeZero n] (m : ℕ) (hK : (m:ℝ)*K = (n:ℝ)^d)
    (hk : 2 ≤ k) (hs : k+2 ≤ n^d) :
    let ρ := (k:ℝ)/(n:ℝ)^d
    boxKernel ρ (uniform k : Finset (Site d n) → ℝ) = finish m n K (ρ*(1-ρ)) := by
  intro ρ
  funext h
  unfold finish
  rw [hK]
  apply projected_kernel id (box_uniform hk hs) h (if h = 0 then 1 else 0)
  · intro x y
    have hc : Fintype.card (Site d n) = n^d := by simp [Site,Fintype.card_fun]
    simpa only [hc,Nat.cast_pow,id_eq] using
      uniform_cov (l:=k) (by omega) (by omega) x y
  · exact same_point_count n h

theorem mixed_kernel (φ t : ℝ) (p q : Finset (Site d n) → ℝ) (h : Grid d) :
    boxKernel φ (mix t p q) h = (1-t) * boxKernel φ p h + t * boxKernel φ q h := by
  have hc := coefficient_mix φ p q t h
  dsimp only at hc
  unfold boxKernel extend
  linarith

#print axioms same_point_count
#print axioms projected_kernel
#print axioms start_kernel
#print axioms finish_kernel
#print axioms mixed_kernel
end Paper1.RankPhase
end
