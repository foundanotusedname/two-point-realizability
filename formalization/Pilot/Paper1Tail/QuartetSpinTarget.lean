import Pilot.Paper1Tail.QuartetSpinLong
import Pilot.Paper1Tail.QuartetPattern

/-! Exact off-diagonal summation over the long reserved rows. A target of
zero contributes zero even if its formal set of sites is degenerate. -/
open MeasureTheory Paper1Full.Resampling Paper1Tail.QuartetMesh Paper1Tail.Request Paper1Tail.Square
open Paper1Tail.QuartetSwitch (unitVec unit_ne)
noncomputable section
namespace Paper1Tail.QuartetSpin
set_option maxHeartbeats 1800000
variable {d : ℕ} {A L : ℝ} {z : Grid d} {P : Grid d → ℝ}

theorem short_weight (i j : Fin d) (hz : z ≠ 0) (b : Bool) :
    orderedWeight (sites i j (.inl b)) (charge (.inl b)) z =
      -both (if b then unitVec j else unitVec i) z := by
  cases b
  · exact orderedWeight_pair_off (unit_ne i) (by simp [charge]) (by simp [charge,unit_ne]) hz
  · exact orderedWeight_pair_off (unit_ne j) (by simp [charge]) (by simp [charge,unit_ne]) hz

theorem long_target_term (i j : Fin d) (hl : 200000 ≤ L)
    (hp : ∀ h, P h ≠ 0 → L ≤ ‖h‖) (hz : z ≠ 0) (v : Grid d × Option (Grid d)) :
    2 * targetRate A L (unitVec i) P (0,v) *
        orderedWeight (sites i j (.inr v)) (charge (.inr v)) z =
      longTerm A L (unitVec i) P z v := by
  rcases v with ⟨h,_|u⟩
  · simp only [targetRate,longTerm,sites]
    by_cases h₀ : P h = 0
    · simp [h₀]
    have hh : h ≠ 0 := neq_far (by linarith [hp h h₀])
    rw [orderedWeight_pair_off hh (by simp [charge]) (by simp [charge,hh]) hz]
    ring
  · simp only [targetRate,longTerm,sites]
    by_cases h₀ : weight A L (unitVec i) h u = 0
    · simp [h₀]
    obtain ⟨_,_,_,hh,hu,_,hhu⟩ := weight_scale hl (axis_norm i) h₀
    have ha : apart ((0:Grid d),h,some u) := by
      refine ⟨hh,?_⟩
      intro a h₁
      cases h₁
      exact ⟨hu,hhu⟩
    obtain ⟨a,b,c,m,n,r⟩ := quartet_distinct i ha
    rw [orderedWeight_quartet_off a b c m n r (by simp [charge]) (by simp [charge])
      (by simp [charge,b,c]) (by simp [charge,m,n]) hz]
    unfold crossWeight
    ring

theorem long_target_sum (hd : 0 < d) (i j : Fin d) (hl : 200000 ≤ L) (hA : 0 ≤ A)
    (hp : ∀ h, P h ≠ 0 → L ≤ ‖h‖) (hz : z ≠ 0) :
    HasSum (fun v : Grid d × Option (Grid d) => 2 * targetRate A L (unitVec i) P (0,v) *
      orderedWeight (sites i j (.inr v)) (charge (.inr v)) z)
      (longValue A L (unitVec i) P z) :=
  (long_sum hd (by linarith : 1 ≤ L) hA (axis_norm i) P z).congr_fun
    (long_target_term i j hl hp hz)

theorem long_target_tsum (hd : 0 < d) (i j : Fin d) (hl : 200000 ≤ L) (hA : 0 ≤ A)
    (hp : ∀ h, P h ≠ 0 → L ≤ ‖h‖) (hz : z ≠ 0) :
    (∑' v : Grid d × Option (Grid d), 2 * targetRate A L (unitVec i) P (0,v) *
      orderedWeight (sites i j (.inr v)) (charge (.inr v)) z) =
      -(P z + P (-z)) + (outgoing A L (unitVec i) z + outgoing A L (unitVec i) (-z) +
        (∑' h, outgoing A L (unitVec i) h) * both (unitVec i) z -
        demand A L (unitVec i) z - demand A L (unitVec i) (-z)) :=
  (long_target_sum hd i j hl hA hp hz).tsum_eq

theorem root_sum (hd : 0 < d) {i j : Fin d} (hij : i ≠ j) {K : ℕ} (hl : 200000 ≤ L)
    (hA : 0 ≤ A) (hp : ∀ h, P h ≠ 0 → L ≤ ‖h‖)
    (ht : ∀ t, (source d).real (chosen K A L (unitVec i) P t) = targetRate A L (unitVec i) P t)
    (hz : z ≠ 0) :
    HasSum (fun g : Kind d => (source d).real (root i j K A L P g 0) *
        orderedWeight (sites i j g) (charge g) z)
      (-(2 * (source d).real (idle K A L (unitVec i) P 0) * both (unitVec i) z) -
        (source d).real (upright i K A L P 0) * both (unitVec j) z + longValue A L (unitVec i) P z) := by
  apply HasSum.sum
  · let f : Bool → ℝ := fun b => (source d).real (root i j K A L P (.inl b) 0) *
        orderedWeight (sites i j (.inl b)) (charge (.inl b)) z
    have hf := hasSum_fintype f
    rw [Fintype.sum_bool] at hf
    have hf' : f true + f false = -(2 * (source d).real (idle K A L (unitVec i) P 0) * both (unitVec i) z) -
        (source d).real (upright i K A L P 0) * both (unitVec j) z := by
      unfold f
      rw [short_weight i j hz,short_weight i j hz]
      simp only [root,ite_true,Bool.false_eq_true,if_false,horizontal_prob hij (by linarith : 0 ≤ L)]
      ring
    rw [hf'] at hf
    exact hf
  · apply (long_target_sum hd i j hl hA hp hz).congr_fun
    intro v
    simp only [Function.comp_apply,root,requestRows_prob hij (by linarith : 0 ≤ L) ht]

#print axioms root_sum
#print axioms short_weight
#print axioms long_target_term
#print axioms long_target_sum
#print axioms long_target_tsum
end Paper1Tail.QuartetSpin
end
