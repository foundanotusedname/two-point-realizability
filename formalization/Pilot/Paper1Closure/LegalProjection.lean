import Pilot.Paper1Closure.ShiftIdentity
import Pilot.Paper1Closure.RationalBoxes

/-! From the pair matrix of a genuine fixed-size law to all integer displacements. -/
open Paper1.Boxes Paper1.Boxes.Mixed Paper1Full.Resampling Finset
noncomputable section
namespace Paper1.Closure
variable {d n k : ℕ} {φ : ℝ} {p : Finset (Site d n) → ℝ}

theorem centered_avg (hp : Legal k φ p) (x y : Site d n) :
    avg p (fun X => pairMatrix φ X x y) = avg p (fun X => occ x X * occ y X) - φ^2 := by
  have hm : ∑ X, p X = 1 := by simpa [avg] using hp.2.2.1
  have he (X : Finset (Site d n)) : p X * pairMatrix φ X x y =
      p X * (occ x X * occ y X) - p X * occ x X * φ - p X * occ y X * φ + p X * φ^2 := by
    unfold pairMatrix
    ring
  have hx := hp.2.2.2 x
  have hy := hp.2.2.2 y
  unfold avg at hx hy ⊢
  simp only [he,sum_add_distrib,sum_sub_distrib,← sum_mul,hx,hy,hm]
  ring

theorem centered_displacement (hp : Legal k φ p) (h : Grid d) :
    avg p (fun X => displacement h (pairMatrix φ X)) =
      (∑ x, ∑ y, if diff x y = h then avg p (fun X => occ x X * occ y X) - φ^2 else 0) /
        (n:ℝ)^d := by
  unfold displacement
  change (∑ X, p X * ((∑ x, ∑ y, if diff x y = h then pairMatrix φ X x y else 0) / (n:ℝ)^d)) = _
  simp only [← mul_div_assoc,← sum_div,mul_sum]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  by_cases he : diff x y = h
  · simp only [if_pos he]
    exact centered_avg hp x y
  · simp [he]

theorem displacement_even (φ : ℝ) (X : Finset (Site d n)) (h : Grid d) :
    displacement (-h) (pairMatrix φ X) = displacement h (pairMatrix φ X) := by
  unfold displacement
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp only [diff_symm x y,neg_inj,pairMatrix,mul_comm]

theorem centered_zero [NeZero n] (hp : Legal k φ p) :
    avg p (fun X => displacement 0 (pairMatrix φ X)) = φ*(1-φ) := by
  have he (x : Site d n) : avg p (fun X => occ x X * occ x X) = φ := by
    have hh : (fun X => occ x X * occ x X) = occ x := by
      funext X
      unfold occ
      split <;> norm_num
    rw [hh,hp.2.2.2 x]
  have hn0 : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  rw [centered_displacement hp]
  simp only [diff_zero_iff,sum_ite_eq,mem_univ,if_true,he,sum_const,card_univ,nsmul_eq_mul]
  rw [show Fintype.card (Site d n) = n^d by simp [Site,Fintype.card_fun],Nat.cast_pow,
    mul_div_cancel_left₀ _ (by positivity)]
  ring

theorem kernel_displacement [NeZero n] (hp : Legal k φ p) (h : Grid d) :
    boxKernel φ p h = avg p (fun X => displacement h (pairMatrix φ X)) := by
  have hr (j : Axis d n) : boxKernel φ p (representative d n j) =
      avg p (fun X => displacement (representative d n j) (pairMatrix φ X)) := by
    rw [boxKernel,extend_rep,coordinate_formula _ hp,centered_displacement hp]
  by_cases hz : h = 0
  · subst h
    rw [boxKernel,extend_zero,centered_zero hp]
  by_cases ho : h ∈ offsets d n
  · obtain ⟨x,y,rfl⟩ := (mem_offsets h).mp ho
    obtain ⟨j,hj|hj⟩ := rep_cover x y (fun e => hz ((diff_zero_iff x y).mpr e))
    · rw [hj,hr]
    · rw [hj]
      simp_rw [displacement_even]
      rw [boxKernel,extend_even]
      exact hr j
  · have he (x y : Site d n) : diff x y ≠ h := fun e => ho ((mem_offsets h).mpr ⟨x,y,e⟩)
    rw [boxKernel,extend_off φ _ h hz ho,centered_displacement hp]
    simp [he]

#print axioms centered_avg
#print axioms centered_displacement
#print axioms displacement_even
#print axioms centered_zero
#print axioms kernel_displacement
end Paper1.Closure
end
