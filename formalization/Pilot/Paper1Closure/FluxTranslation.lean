import Pilot.Paper1Closure.FluxLocal

/-! Translation of the actual flux count via its local divergence formula. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1.Boxes.Arrow Paper1.Boxes.OldGroups
open Paper1Phase.FluxReal
noncomputable section
namespace Paper1.Closure.Flow
variable {d : ℕ}

theorem count_as_div (u v : Grid d) (φ : ℝ) (A : Finset (Grid d)) (F : Edge d → ℝ) :
    fluxCount u v φ A F = φ*A.card - ∑ x ∈ A, div u v F x := by
  rw [fluxCount,← divergence_theorem]
  exact congrArg (fun a : ℝ => φ*A.card-a) (sum_congr rfl fun x hx => div_eq u v A F x hx)

theorem div_shift (u v : Grid d) (φ : ℝ) (w : Grid d → Bool) (U : Grid d → ℝ)
    (z x : Grid d) :
    div u v (masked u v φ (translate z w) (fun i => U (z+i))) x =
      div u v (masked u v φ w U) (z+x) := by
  simp only [div,mask_shift,add_sub_assoc]

theorem count_shift (u v : Grid d) (φ : ℝ) (w : Grid d → Bool) (U : Grid d → ℝ)
    (z : Grid d) (A : Finset (Grid d)) :
    fluxCount u v φ A (masked u v φ (translate z w) (fun i => U (z+i))) =
      fluxCount u v φ (A.image (fun x => z+x)) (masked u v φ w U) := by
  have hi : Function.Injective (fun x : Grid d => z+x) := fun _ _ h => add_left_cancel h
  rw [count_as_div,count_as_div,card_image_of_injective _ hi,sum_image hi.injOn]
  simp only [div_shift]

theorem raw_joint_meas (u v : Grid d) (φ : ℝ) (e : Edge d) :
    Measurable (fun p : (Grid d → Bool) × (Grid d → ℝ) => raw u v φ p.1 e.1 e.2) := by
  apply Measurable.ite
  · have he : Measurable (fun p : (Grid d → Bool) × (Grid d → ℝ) => p.1 e.1) :=
      (measurable_pi_apply e.1).comp measurable_fst
    exact he (measurableSet_singleton e.2)
  · have ht : Measurable (fun n : ℕ => (n:ℝ)) := measurable_of_countable _
    exact measurable_const.mul (ht.comp ((ancestors_meas u v e.1).comp measurable_fst))
  · exact measurable_const

theorem mask_joint_meas (u v : Grid d) (φ : ℝ) (e : Edge d) :
    Measurable (fun p : (Grid d → Bool) × (Grid d → ℝ) => masked u v φ p.1 p.2 e) := by
  let T := (Grid d → Bool) × (Grid d → ℝ)
  have h (x : Grid d) : Measurable (fun p : T => p.2 x) :=
    (measurable_pi_apply x).comp measurable_snd
  have hj : Measurable (fun p : T => if e.2 then p.2 e.1 - p.2 (e.1-v) else p.2 (e.1-u) - p.2 e.1) := by
    cases e.2
    · exact (h _).sub (h _)
    · exact (h _).sub (h _)
  have hf := (raw_joint_meas u v φ e).add hj
  exact center_meas.comp hf

theorem count_joint_meas (u v : Grid d) (φ : ℝ) (A : Finset (Grid d)) :
    Measurable (fun p : (Grid d → Bool) × (Grid d → ℝ) => fluxCount u v φ A (masked u v φ p.1 p.2)) := by
  exact measurable_const.sub (Finset.measurable_sum _ fun e _ =>
    measurable_const.mul (mask_joint_meas u v φ e))

#print axioms count_as_div
#print axioms div_shift
#print axioms count_shift
#print axioms raw_joint_meas
#print axioms mask_joint_meas
#print axioms count_joint_meas
end Paper1.Closure.Flow
end
