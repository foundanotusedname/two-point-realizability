import Pilot.Paper1Closure.TileMass
import Pilot.Paper1Closure.RealBoxLaw

/-! Integrate same-box contributions over the actual priority field before
taking any absolute values. The formula remains valid when the probability
of a retained box is zero. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1.Boxes Paper1.Boxes.Greedy
noncomputable section
namespace Paper1.Closure.Tiling
variable {d n : ℕ}

def byPosition (h : Grid d) (D : Site d n → Site d n → ℝ) (_ : Unit) (i : Site d n) : ℝ :=
  ∑ j, if diff i j = h then D i j else 0

theorem integrate_retained (α : ℝ) (hn : 0 < n) (r : ℕ) (h : Grid d)
    (D : Site d n → Site d n → ℝ) :
    (∫ w, Mixed.score (byPosition h D) (atSite α hn r 0 w) ∂tapeLaw d) =
      (1 - (tapeLaw d).real {w | inSpill α n r w}) * displacement h D := by
  rw [(Mixed.score_integral (ρ:=tapeLaw d) (byPosition h D) (atSite_meas α hn r 0)).2]
  rw [Fintype.sum_unique]
  change (∑ i, partMass (tapeLaw d) (atSite α hn r 0) () i * byPosition h D () i) = _
  simp only [retained_location,← mul_sum]
  unfold byPosition displacement
  ring

theorem weighted_displacement {I : Type} [Fintype I] (p : I → ℝ)
    (D : I → Site d n → Site d n → ℝ) (h : Grid d) :
    displacement h (fun x y => weighted p (fun j => D j x y)) =
      weighted p (fun j => displacement h (D j)) := by
  unfold displacement weighted
  simp only [← mul_div_assoc,← sum_div,mul_sum]
  congr 1
  symm
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  by_cases hh : diff i j = h <;> simp [hh]

theorem average_displacement (p : Finset (Site d n) → ℝ)
    (D : Finset (Site d n) → Site d n → Site d n → ℝ) (h : Grid d) :
    displacement h (fun i j => avg p (fun X => D X i j)) =
      avg p (fun X => displacement h (D X)) := weighted_displacement p D h

variable [NeZero n]

def correctedMoment (μ : Measure (Field d)) (p : Fin (n^d+1) → ℝ) (φ : ℝ)
    (i j : Site d n) : ℝ := weighted p (fun k => avg (fixedLaw μ n k.val) (fun X => pairMatrix φ X i j))

theorem retained_projection (α : ℝ) (hn : 0 < n) (r : ℕ) (h : Grid d)
    (μ : Measure (Field d)) (p : Fin (n^d+1) → ℝ) (φ : ℝ) :
    (∫ w, Mixed.score (byPosition h (correctedMoment (n:=n) μ p φ)) (atSite α hn r 0 w) ∂tapeLaw d) =
      (1 - (tapeLaw d).real {w | inSpill α n r w}) * fullBox (n:=n) μ p Fin.val φ h := by
  rw [integrate_retained]
  apply congrArg ((1 - (tapeLaw d).real {w | inSpill α n r w}) * ·)
  unfold correctedMoment
  rw [weighted_displacement p (fun k i j => avg (fixedLaw μ n k.val) (fun X => pairMatrix φ X i j)),
    ← random_projection μ p Fin.val φ h]
  exact sum_congr rfl fun k _ => congrArg (p k * ·) (average_displacement (fixedLaw μ n k.val) (pairMatrix (n:=n) (d:=d) φ) h)

#print axioms byPosition
#print axioms integrate_retained
#print axioms weighted_displacement
#print axioms average_displacement
#print axioms correctedMoment
#print axioms retained_projection
end Paper1.Closure.Tiling
end
