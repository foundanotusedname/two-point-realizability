import Pilot.Paper1Closure.CountMoments

/-! Normalize the true flow counts to conditional one-site occupancies.
The two integrals are over the common iid face tape. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1.Boxes.OldGroups Paper1Phase.FluxReal
noncomputable section
namespace Paper1.Closure.Flow
variable {d : ℕ} {A B : Finset (Grid d)}

def proportion (φ : ℝ) (w : Grid d → Bool) (A : Finset (Grid d)) (U : Grid d → ℝ) : ℝ :=
  fluxCount (axis d 0) (axis d 1) φ A (masked (axis d 0) (axis d 1) φ w U) / A.card

theorem proportion_mean (hd : 2 ≤ d) (φ : ℝ) (w : Grid d → Bool) (ha : A.Nonempty) :
    (∫ U, proportion φ w A U ∂iid uniform (Grid d)) = φ := by
  have h : (A.card:ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr ha).ne'
  unfold proportion
  rw [integral_div,count_mean hd φ w A,mul_div_cancel_right₀ _ h]

theorem proportion_center (φ : ℝ) (w : Grid d → Bool) (ha : A.Nonempty) (U : Grid d → ℝ) :
    proportion φ w A U - φ =
      (fluxCount (axis d 0) (axis d 1) φ A (masked (axis d 0) (axis d 1) φ w U) - φ*A.card)/A.card := by
  have h : (A.card:ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr ha).ne'
  rw [sub_div,mul_div_cancel_right₀ _ h,proportion]

theorem proportion_cross (hd : 2 ≤ d) (φ : ℝ) (w : Grid d → Bool) (ha : A.Nonempty)
    (hb : B.Nonempty) (h : Disjoint A B) :
    (∫ U, (proportion φ w A U - φ) * (proportion φ w B U - φ) ∂iid uniform (Grid d)) =
      -((between (axis d 0) (axis d 1) A B).card:ℝ)/(12*A.card*B.card) := by
  simp_rw [proportion_center φ w ha,proportion_center φ w hb,div_mul_div_comm]
  rw [integral_div,count_cross hd φ w h,div_div,mul_assoc]

theorem proportion_variance (hd : 2 ≤ d) (φ : ℝ) (w : Grid d → Bool) (ha : A.Nonempty) :
    (∫ U, (proportion φ w A U - φ)^2 ∂iid uniform (Grid d)) =
      (boundarySize (axis d 0) (axis d 1) A:ℝ)/(12*(A.card:ℝ)^2) := by
  simp_rw [proportion_center φ w ha,div_pow]
  rw [integral_div,count_variance hd φ w A,div_div]

#print axioms proportion
#print axioms proportion_mean
#print axioms proportion_center
#print axioms proportion_cross
#print axioms proportion_variance
end Paper1.Closure.Flow
end
