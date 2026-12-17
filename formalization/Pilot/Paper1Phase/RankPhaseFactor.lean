import Pilot.Paper1Phase.RankPhaseMixing

/-! An arbitrary measurable factor of an iid field is mixing. This applies
to the actual finitary witnesses from the rational box construction. -/
open MeasureTheory Filter Topology Set Function ProbabilityTheory
open Paper1Full.Resampling Paper1Full.Conservation Paper1.Boxes Paper1.Closure
noncomputable section
namespace Paper1.RankPhase
set_option maxHeartbeats 1300000
variable {d : ℕ} {B : Type} [MeasurableSpace B] (μ : Measure B) [IsProbabilityMeasure μ]

theorem iid_shift (z : Grid d) : MeasurePreserving (shift z) (iid μ (Grid d)) (iid μ (Grid d)) :=
  ⟨shift_meas _,injective_law μ _ (fun _ _ e => add_left_cancel e)⟩

theorem disjoint_shift (s t : Finset (Grid d)) :
    ∀ᶠ z in cofinite, Disjoint s (t.image (fun i => z+i)) := by
  let D := (s ×ˢ t).image (fun p => p.1 - p.2)
  have ho : ∀ᶠ z in cofinite, z ∉ D := D.finite_toSet.compl_mem_cofinite
  filter_upwards [ho] with z hz
  apply Finset.disjoint_left.mpr
  intro i hi hj
  obtain ⟨j,hjt,rfl⟩ := Finset.mem_image.mp hj
  exact hz (Finset.mem_image.mpr ⟨(z+j,j),Finset.mem_product.mpr ⟨hi,hjt⟩,add_sub_cancel_right _ _⟩)

theorem iid_cylinders {A E : Set (Grid d → B)}
    (ha : A ∈ measurableCylinders (fun _ : Grid d => B))
    (he : E ∈ measurableCylinders (fun _ : Grid d => B)) :
    Decorrelates (iid μ (Grid d)) A E := by
  obtain ⟨s,U,hU,rfl⟩ := (mem_measurableCylinders _).mp ha
  obtain ⟨t,V,hV,rfl⟩ := (mem_measurableCylinders _).mp he
  apply tendsto_const_nhds.congr'
  filter_upwards [disjoint_shift s t] with z hz
  let W := t.image (fun i => z+i)
  let e : t → W := fun j => ⟨z+j.val,Finset.mem_image_of_mem _ j.property⟩
  have hd := (independent_labels μ (Grid d)).indepFun_finset s W hz (fun j => measurable_pi_apply j)
  have hg : Measurable (fun x : W → B => fun j : t => x (e j)) :=
    measurable_pi_lambda _ (fun j => measurable_pi_apply (e j))
  have h := (hd.comp measurable_id hg).measure_inter_preimage_eq_mul U V hU hV
  let ν := iid μ (Grid d)
  change ν (cylinder s U ∩ (shift z ⁻¹' cylinder t V)) = ν (cylinder s U) *
    ν (shift z ⁻¹' cylinder t V) at h
  rw [(iid_shift μ z).measure_preimage (hV.cylinder _).nullMeasurableSet] at h
  exact (by simpa only [measureReal_def,ENNReal.toReal_mul] using congrArg ENNReal.toReal h.symm)

theorem iid_mixing : Mixing (iid μ (Grid d)) := by
  intro A E ha he
  refine decorrelates_all (iid_shift μ) ha ?_ E he
  intro S hs
  have hS := MeasurableSet.of_mem_measurableCylinders hs
  apply decorrelates_swap (iid_shift μ) hS ha
  exact decorrelates_all (iid_shift μ) hS (fun _ ht => iid_cylinders μ hs ht) A ha

theorem factor_mixing {Y : (Grid d → B) → Bool} (hy : Measurable Y) :
    Mixing ((iid μ (Grid d)).map (process Y)) := by
  intro A E ha he
  have hf : Measurable (process Y) := measurable_pi_lambda _ (fun i => hy.comp (shift_meas i))
  have h := iid_mixing μ _ _ (ha.preimage hf) (he.preimage hf)
  have hmap {S} (hs : MeasurableSet S) : ((iid μ (Grid d)).map (process Y)).real S =
      (iid μ (Grid d)).real (process Y ⁻¹' S) := by rw [measureReal_def,Measure.map_apply hf hs]; rfl
  have heq (z : Grid d) : process Y ⁻¹' (A ∩ shift z ⁻¹' E) =
      (process Y ⁻¹' A) ∩ (shift z ⁻¹' (process Y ⁻¹' E)) := by
    ext x
    simp only [mem_preimage,mem_inter_iff,process_shift]
  unfold Decorrelates
  simp_rw [hmap ha,hmap he,fun z => hmap (ha.inter (he.preimage (shift_meas z))),heq]
  exact h

theorem finitary_mixing {φ : ℝ} {C : Grid d → ℝ} (h : FinitaryCovariance φ C) :
    MixingCovariance φ C := by
  obtain ⟨_,_,_,A,m,ν,hν,Y,H,hY,_,hshift,_,_,_,_,hm,hc⟩ := h
  have hy : Measurable (process Y) := measurable_pi_lambda _ (fun i => hY.comp (shift_meas i))
  refine ⟨(iid ν (Grid d)).map (process Y),⟨isProbabilityMeasure_map hy.aemeasurable,
    hshift,?_,?_⟩,factor_mixing ν hY⟩
  · intro i
    rw [integral_map hy.aemeasurable (read_continuous i).aestronglyMeasurable]
    exact hm i
  · intro i j
    rw [integral_map hy.aemeasurable ((read_continuous i).mul (read_continuous j)).aestronglyMeasurable]
    exact hc i j

#print axioms iid_shift
#print axioms disjoint_shift
#print axioms iid_cylinders
#print axioms iid_mixing
#print axioms factor_mixing
#print axioms finitary_mixing
end Paper1.RankPhase
end
