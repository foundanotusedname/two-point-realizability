import Pilot.Paper2Full.Geometry
import Pilot.Paper2Full.RadialVolume

/-! The Euclidean-ball upper density in Paper 2, Theorem 2. Infinite
counts give infinite ratios, without assuming local finiteness. -/
open Filter Matrix MeasureTheory Metric
open scoped ENNReal Classical
noncomputable section
namespace Paper2
variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I]
set_option maxHeartbeats 850000

def inBall (X : Set (Fin n → ℝ)) (R : ℝ) : Set X :=
  {x | Real.sqrt (sizeSq x.val) < R}

def ballDensity (X : Set (Fin n → ℝ)) (R : ℝ) : ℝ≥0∞ :=
  if (inBall X R).Finite then
    ENNReal.ofReal ((inBall X R).ncard / (volume (ball (0 : EuclideanSpace ℝ (Fin n)) R)).toReal)
  else ∞

theorem abundant_of_ball_limsup [Nonempty (Fin n)] (X : Set (Fin n → ℝ))
    (hd : 0 < limsup (ballDensity X) atTop) : Abundant ((↑) : X → Fin n → ℝ) := by
  obtain ⟨δ,_,hδ,hf⟩ := ENNReal.lt_iff_exists_real_btwn.mp hd
  have hp := ENNReal.ofReal_pos.mp hδ
  let m := (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal
  have hm : 0 < m := ENNReal.toReal_pos (Metric.measure_ball_pos volume _ one_pos).ne'
    measure_ball_lt_top.ne
  refine ⟨δ*m,mul_pos hp hm,fun N => ?_⟩
  have freq : ∃ᶠ R in atTop, ENNReal.ofReal δ < ballDensity X R :=
    frequently_lt_of_lt_limsup (h:=hf)
  obtain ⟨R,hR,hN,hpos⟩ := (freq.and_eventually ((eventually_ge_atTop N).and (eventually_gt_atTop 0))).exists
  have bound : ∀ x ∈ inBall X R, sizeSq x.val ≤ R^2 := by
    intro x hx
    have hh : Real.sqrt (sizeSq x.val) < R := hx
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hh.le 2
    rw [Real.sq_sqrt (size_nonneg x.val)] at hsq
    exact hsq
  refine ⟨R,hN,?_⟩
  by_cases h : (inBall X R).Finite
  · rw [ballDensity,if_pos h] at hR
    have he : (volume (ball (0 : EuclideanSpace ℝ (Fin n)) R)).toReal = R^n*m := by
      rw [Measure.addHaar_ball volume _ hpos.le,ENNReal.toReal_mul,finrank_euclideanSpace_fin,
        ENNReal.toReal_ofReal (by positivity)]
    rw [he] at hR
    have lt := (lt_div_iff₀ (mul_pos (pow_pos hpos n) hm)).mp (lt_of_not_ge fun ha =>
      (not_le_of_gt hR) (ENNReal.ofReal_le_ofReal ha))
    refine ⟨h.toFinset,?_,fun x hx => bound x (h.mem_toFinset.mp hx)⟩
    rw [← Set.ncard_eq_toFinset_card _ h]
    linarith only [lt]
  · obtain ⟨k,hk⟩ := exists_nat_gt (δ*m*R^n)
    obtain ⟨T,hT,hfin,he⟩ := Set.Infinite.exists_subset_ncard_eq h k
    refine ⟨hfin.toFinset,?_,fun x hx => bound x (hT (hfin.mem_toFinset.mp hx))⟩
    rw [← Set.ncard_eq_toFinset_card _ hfin,he]
    exact hk.le

theorem containment_release [Nonempty (Fin n)] [Nonempty I]
    (V : Matrix (Fin n) (Fin n ⊕ I) ℝ) (hv : generic V) (X : Set (Fin n → ℝ))
    (hd : 0 < limsup (ballDensity X) atTop)
    (hD : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → Real.sqrt (sizeSq (x-y)) ∈ DistSet V) :
    ∃ (Q : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ), Qᵀ * Q = 1 ∧
      X ⊆ (fun y => Q *ᵥ y + b) '' Template V :=
  containment_from_distances V hv X (abundant_of_ball_limsup X hd) hD

#print axioms abundant_of_ball_limsup
#print axioms containment_release
end Paper2
end
