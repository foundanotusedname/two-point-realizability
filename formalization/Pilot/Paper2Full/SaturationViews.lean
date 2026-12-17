import Pilot.Paper2Full.SaturationPhase

/-! Recenter a template at the observation point. Its integer period group
acts on particle labels by bijections, hence on the unlabelled point set. -/
open Set MeasureTheory Filter Matrix Paper2.Period
open scoped Topology
noncomputable section
namespace Paper2.Saturation
set_option maxHeartbeats 1700000
variable {d m : ℕ} {V : Matrix (Fin d) (Fin d ⊕ Fin m) ℝ}
  {Q : Matrix (Fin d) (Fin d) ℝ} {M : ℝ}

def view (X : Set (Fin d → ℝ)) (x : Fin d → ℝ) := (-x + ·) '' X

def phaseMean (F : Set (Fin d → ℝ) → ℝ) (V : Matrix (Fin d) (Fin d ⊕ Fin m) ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ) :=
  ∫ u in Icc (0 : Fin d → ℝ) 1, F (copySet V Q ((Q * basis V) *ᵥ u))

theorem view_copy (V : Matrix (Fin d) (Fin d ⊕ Fin m) ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ) (b x : Fin d → ℝ) :
    view (copySet V Q b) x = copySet V Q (b-x) := by
  unfold view copySet
  rw [Set.image_image]
  apply Set.image_congr
  intro y _
  change -x + (Q *ᵥ y + b) = Q *ᵥ y + (b - x)
  abel

theorem copy_period (V : Matrix (Fin d) (Fin d ⊕ Fin m) ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ) (z : Fin d → ℤ) :
    copySet V Q ((Q * basis V) *ᵥ (fun i => (z i : ℝ)) + b) = copySet V Q b := by
  let v := fun i => (z i : ℝ)
  have h : Set.range (point V v) = Template V := by
    have he : point V v = point V 0 ∘ reindex z := by
      funext a
      simpa only [add_zero,v,Function.comp_apply] using point_integer V z 0 a
    rw [he,Set.range_comp,(reindex z).surjective.range_eq,Set.image_univ,point_image]
    simp
  rw [point_image] at h
  unfold copySet
  calc
    _ = (fun y => Q *ᵥ y + b) '' ((fun x => x + basis V *ᵥ v) '' Template V) := by
      rw [Set.image_image]
      apply Set.image_congr
      intro x _
      simp only [v,mulVec_add,mulVec_mulVec,add_assoc]
    _ = _ := by rw [h]

theorem view_average (hv : generic V) (hq : Qᵀ * Q = 1)
    (F : Set (Fin d → ℝ) → ℝ) (hf : Measurable (fun x => F (copySet V Q x)))
    (hb : ∀ x, |F (copySet V Q x)| ≤ M) (b : Fin d → ℝ) :
    Tendsto (spatial (fun x => F (view (copySet V Q b) x))) atTop (𝓝 (phaseMean F V Q)) := by
  let A := Q * basis V
  have ha : IsUnit A.det := by
    apply isUnit_iff_ne_zero.mpr
    apply abs_pos.mp
    rw [show |A.det| = |(basis V).det| from rotated_det hq _]
    exact abs_pos.mpr (prefix_invertible V hv).ne_zero
  let f := fun x => F (copySet V Q (-x))
  have hm : Measurable f := hf.comp measurable_neg
  have hp (z : Fin d → ℤ) (x : Fin d → ℝ) : f ((-A) *ᵥ (fun i => (z i : ℝ)) + x) = f x := by
    unfold f
    rw [neg_mulVec,neg_add,neg_neg]
    exact congrArg F (copy_period V Q (-x) z)
  have ha' : IsUnit (-A).det := by rw [det_neg]; exact (isUnit_one.neg.pow _).mul ha
  have ht := periodic_spatial (-A) ha' hm (fun x => hb (-x)) hp
  have hlim : Tendsto (spatial f) atTop (𝓝 (phaseMean F V Q)) := by
    simpa only [phaseMean,f,neg_mulVec,neg_neg,A] using ht
  have hd := (translated_spatial hm (fun x => hb (-x)) (-b)).add hlim
  rw [zero_add] at hd
  refine hd.congr' (Eventually.of_forall fun n => ?_)
  rw [sub_add_cancel]
  have hfun : (fun x => f (-b + x)) = (fun x => F (view (copySet V Q b) x)) := by
    funext x
    rw [view_copy]
    unfold f
    rw [neg_add,neg_neg,sub_eq_add_neg]
  rw [hfun]

#print axioms view_copy
#print axioms copy_period
#print axioms view_average
end Paper2.Saturation
end
