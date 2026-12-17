import Pilot.Paper1Boxes.RandomFilling

/-! A single iid layer realizes different legal laws at different sites.
A label contains one coordinate for every candidate count and shape. Only
one coordinate, determined before consulting the label, is read. -/
open MeasureTheory ProbabilityTheory Finset Paper1Full.Resampling Paper1.Boxes
open scoped Classical
noncomputable section
namespace Paper1.Closure.Marks
variable {I J S : Type} [Fintype S] [DecidableEq S]
variable [MeasurableSpace (Finset S)] [MeasurableSingletonClass (Finset S)]
variable {k : J → ℕ} {φ : J → ℝ} {a : J → Finset S → ℝ}

def source (ha : ∀ j, Legal (k j) (φ j) (a j)) : Measure (J → Finset S) :=
  Measure.infinitePi (fun j => RandomFilling.law (ha j))

instance source_prob (ha : ∀ j, Legal (k j) (φ j) (a j)) : IsProbabilityMeasure (source ha) := by
  unfold source
  infer_instance

theorem coordinate (ha : ∀ j, Legal (k j) (φ j) (a j)) (j : J) :
    (source ha).map (fun m => m j) = RandomFilling.law (ha j) := by
  ext s hs
  rw [Measure.map_apply (measurable_pi_apply j) hs]
  have h := Measure.infinitePi_pi (fun t => RandomFilling.law (ha t)) (s := {j})
    (t := fun _ => s) (fun _ _ => hs)
  simpa [source,Set.pi,Set.preimage] using h

theorem selected_expect (ha : ∀ j, Legal (k j) (φ j) (a j)) (x : I) (j : J) (g : Finset S → ℝ) :
    (∫ w, g (w x j) ∂iid (source ha) I) = avg (a j) g := by
  have hm : Measurable (fun w : I → J → Finset S => w x j) :=
    (measurable_pi_apply j).comp (measurable_pi_apply x)
  have he : (iid (source ha) I).map (fun w => w x j) = RandomFilling.law (ha j) := by
    change (iid (source ha) I).map ((fun m : J → Finset S => m j) ∘ (fun w => w x)) = _
    rw [← Measure.map_map (measurable_pi_apply j) (measurable_pi_apply x),eval_law,coordinate]
  have h := integral_map (μ:=iid (source ha) I) hm.aemeasurable (measurable_of_finite g).aestronglyMeasurable
  rw [he,RandomFilling.law_expect] at h
  exact h.symm

theorem selected_mean (ha : ∀ j, Legal (k j) (φ j) (a j)) (x : I) (j : J) (s : S) :
    (∫ w, occ s (w x j) ∂iid (source ha) I) = φ j :=
  (selected_expect ha x j (occ s)).trans ((ha j).2.2.2 s)

theorem selected_pair (ha : ∀ j, Legal (k j) (φ j) (a j)) (x : I) (j : J) (s t : S) :
    (∫ w, occ s (w x j) * occ t (w x j) ∂iid (source ha) I) =
      avg (a j) (fun X => occ s X * occ t X) :=
  selected_expect ha x j (fun X => occ s X * occ t X)

theorem distinct_pair (ha : ∀ j, Legal (k j) (φ j) (a j)) {x y : I} (hxy : x ≠ y)
    (j l : J) (s t : S) :
    (∫ w, occ s (w x j) * occ t (w y l) ∂iid (source ha) I) = φ j * φ l := by
  have h := (independent_labels (source ha) I).indepFun hxy
  have fm : Measurable (fun a : J → Finset S => occ s (a j)) :=
    (measurable_of_finite (occ s)).comp (measurable_pi_apply j)
  have gm : Measurable (fun a : J → Finset S => occ t (a l)) :=
    (measurable_of_finite (occ t)).comp (measurable_pi_apply l)
  have h1 : Measurable (fun w : I → J → Finset S => occ s (w x j)) := fm.comp (measurable_pi_apply x)
  have h2 : Measurable (fun w : I → J → Finset S => occ t (w y l)) := gm.comp (measurable_pi_apply y)
  have hm : Measurable (fun p : ℝ × ℝ => p.1*p.2) := measurable_fst.mul measurable_snd
  have he := integral_map (μ:=iid (source ha) I) (h1.prodMk h2).aemeasurable hm.aestronglyMeasurable
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map h1.aemeasurable h2.aemeasurable).mp (h.comp fm gm)
  rw [hmap,integral_prod_mul (fun z : ℝ => z) (fun z : ℝ => z),
    integral_map h1.aemeasurable (show Measurable (fun z : ℝ => z) from measurable_id).aestronglyMeasurable,
    integral_map h2.aemeasurable (show Measurable (fun z : ℝ => z) from measurable_id).aestronglyMeasurable] at he
  exact he.symm.trans (congrArg₂ (· * ·) (selected_mean ha x j s) (selected_mean ha y l t))

#print axioms source
#print axioms source_prob
#print axioms coordinate
#print axioms selected_expect
#print axioms selected_mean
#print axioms selected_pair
#print axioms distinct_pair
end Paper1.Closure.Marks
end
