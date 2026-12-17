import Pilot.Paper2Full.PeriodStationary

/-!
# Reversing the phase

Observation at a positive center translates the particles by its negative.
Reflection across the middle of the unit cube preserves Lebesgue measure,
and the resulting shift by one permutes the periodic labels.
-/

open Set MeasureTheory
noncomputable section
namespace Paper2.Period

variable {d p k : Type} [Fintype d] [Fintype k]

theorem cube_reflection (H : (d → ℝ) → ℝ) :
    (∫ u in Icc (0 : d → ℝ) 1, H (1 - u) ∂volume) = ∫ u in Icc (0 : d → ℝ) 1, H u ∂volume := by
  let e : (d → ℝ) ≃ᵐ (d → ℝ) :=
    { toFun := fun x => 1 - x
      invFun := fun x => 1 - x
      left_inv := fun x => sub_sub_cancel _ _
      right_inv := fun x => sub_sub_cancel _ _
      measurable_toFun := measurable_const.sub measurable_id
      measurable_invFun := measurable_const.sub measurable_id }
  have hm : MeasurePreserving e volume volume := by
    have he : (e : (d → ℝ) → (d → ℝ)) = (fun x => 1 + x) ∘ Neg.neg :=
      funext fun x => sub_eq_add_neg 1 x
    rw [he]
    exact (measurePreserving_add_left volume 1).comp (Measure.measurePreserving_neg volume)
  have hi : ∀ x ∈ Icc (0 : d → ℝ) 1, e x ∈ Icc (0 : d → ℝ) 1 :=
    fun x hx => ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩
  have hs : e '' Icc (0 : d → ℝ) 1 = Icc (0 : d → ℝ) 1 := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact hi y hy
    · intro hx
      exact ⟨e x, hi x hx, sub_sub_cancel _ _⟩
  exact (hm.setIntegral_image_emb e.measurableEmbedding H _).symm.trans (by rw [hs])

theorem average_at_centers (f : (k → d → ℝ) → ℝ) (g : ℝ → ℝ) (V : Matrix d (d ⊕ p) ℝ) :
    (∫ u in Icc (0 : d → ℝ) 1, g (factorial f V (-u)) ∂volume) = average f g V := by
  unfold average
  refine Eq.trans ?_ (cube_reflection (fun u => g (factorial f V u)))
  apply setIntegral_congr_fun measurableSet_Icc
  intro u _
  apply congrArg g
  have he : (fun _ : d => ((1 : ℤ) : ℝ)) = 1 := funext fun i => by simp
  simpa only [he, sub_eq_add_neg] using (factorial_integer f V (fun _ => 1) (-u)).symm

#print axioms cube_reflection
#print axioms average_at_centers

end Paper2.Period
