import Pilot.Paper1Closure.WholeKernel

/-! Integrating the actual Voronoi rows against the iid law of priorities. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1.Boxes.Greedy Paper1.Boxes.OldGroups
open Paper1.Closure.Voronoi Paper1.Closure.Flow
noncomputable section
namespace Paper1.Closure.Tiling
variable {d r : ℕ} {φ : ℝ}

theorem whole_fiber (r : ℕ) (x : Grid d) (A : Finset (Grid d)) :
    MeasurableSet {w : Tape d | whole r w x = A} := by
  have hr (c : Grid d) : MeasurableSet {w : Tape d | region r w c = A} := by
    have hm := region_meas r c (fun B => if B = A then (1:ℝ) else 0)
    have he := hm (measurableSet_singleton (1:ℝ))
    simpa [Set.preimage] using he
  have he : {w : Tape d | whole r w x = A} = ⋃ c : Grid d,
      {w : Tape d | cellOwner r w x = c} ∩ {w | region r w c = A} := by
    ext w
    simp [whole]
  rw [he]
  exact MeasurableSet.iUnion fun c => (measurableSet_eq_fun (cell_meas r x) measurable_const).inter (hr c)

theorem whole_meas (φ : ℝ) (r : ℕ) (x y : Grid d) :
    Measurable (fun w : Tape d => wholeRow φ r w x y) := by
  let u := axis d 0
  let v := axis d 1
  let f (A B : Finset (Grid d)) := inside u v φ A x y +
    (if B = A then 0 else -((between u v A B).card:ℝ)/(12*A.card*B.card))
  intro S _
  have he : (fun w : Tape d => wholeRow φ r w x y) ⁻¹' S =
      ⋃ A : Finset (Grid d), ⋃ B : Finset (Grid d),
        {w | whole r w x = A} ∩ {w | whole r w y = B} ∩ {w : Tape d | f A B ∈ S} := by
    ext w
    simp only [Set.mem_preimage,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_setOf_eq]
    constructor
    · exact fun h => ⟨_,_,⟨rfl,rfl⟩,h⟩
    · rintro ⟨A,B,⟨rfl,rfl⟩,h⟩
      exact h
  rw [he]
  refine MeasurableSet.iUnion fun A => MeasurableSet.iUnion fun B =>
    ((whole_fiber r x A).inter (whole_fiber r y B)).inter ?_
  by_cases h : f A B ∈ S <;> simp [h]

def averagedRow (φ : ℝ) (r : ℕ) (y : Grid d) := ∫ w, wholeRow φ r w 0 y ∂tapeLaw d

theorem averaged_signs (hd : 2 ≤ d) (hp : 0 < φ) (hq : φ < 1) :
    ∃ r : ℕ, (∀ᵐ w ∂tapeLaw d, ∀ x : Grid d,
      (boundarySize (axis d 0) (axis d 1) (whole r w x):ℝ) ≤ min φ (1-φ)*(whole r w x).card) ∧
      (Function.support (averagedRow (d:=d) φ r)).Finite ∧
      HasSum (averagedRow (d:=d) φ r) 0 ∧
      (∀ y : Grid d, y ≠ 0 → averagedRow φ r y ≤ 0) ∧
      (∀ i : Fin d, averagedRow φ r (axis d i.val) < 0) := by
  obtain ⟨r,hc,hcap,hw⟩ := whole_parameters hd hp hq
  let D := box d (4*r+1)
  let g := fun y (w : Tape d) => wholeRow φ r w 0 y
  have hrow : ∀ᵐ w ∂tapeLaw d, (∀ y, y ∉ D → g y w = 0) ∧
      (∑ y ∈ D, g y w) = 0 ∧ (∑ y ∈ D, |g y w|) = 2*(φ*(1-φ)) := by
    filter_upwards [hw] with w h
    have ho (y) (hy : y ∉ D) : g y w = 0 := (h.1 0).2.2.1 y (by simpa using hy)
    refine ⟨ho,(tsum_eq_sum ho).symm.trans (h.1 0).1,?_⟩
    rw [← tsum_eq_sum (s:=D) (f:=fun y => |g y w|) (fun y hy => by simp only [ho y hy,abs_zero])]
    exact (h.1 0).2.1
  have hi (y : Grid d) : Integrable (g y) (tapeLaw d) := by
    refine (integrable_const (2*(φ*(1-φ)))).mono' (whole_meas φ r 0 y).aestronglyMeasurable ?_
    filter_upwards [hrow] with w h
    rw [Real.norm_eq_abs]
    by_cases hy : y ∈ D
    · exact (single_le_sum (f:=fun z => |g z w|) (fun z _ => abs_nonneg _) hy).trans_eq h.2.2
    · rw [h.1 y hy,abs_zero]
      exact mul_nonneg (by norm_num) (mul_nonneg hp.le (sub_nonneg.mpr hq.le))
  have hout (y : Grid d) (hy : y ∉ D) : averagedRow φ r y = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hrow] with w h
    exact h.1 y hy
  refine ⟨r,hcap,(finite_toSet D).subset ?_,?_,?_,?_⟩
  · intro y hy
    change y ∈ D
    exact of_not_not (fun hn => hy (hout y hn))
  · have hz : (∑ y ∈ D, averagedRow φ r y) = 0 := by
      change (∑ y ∈ D, ∫ w, g y w ∂tapeLaw d) = 0
      rw [← integral_finset_sum _ (fun y _ => hi y)]
      apply integral_eq_zero_of_ae
      filter_upwards [hrow] with w h
      exact h.2.1
    have hs := hasSum_sum_of_ne_finset_zero hout
    rw [hz] at hs
    exact hs
  · intro y hy
    apply integral_nonpos_of_ae
    filter_upwards [hw] with w h
    exact (h.1 0).2.2.2 y hy
  · intro i
    let y := axis d i.val
    have hle : 0 ≤ᵐ[tapeLaw d] fun w => -g y w := by
      filter_upwards [hw] with w h
      exact neg_nonneg.mpr ((h.1 0).2.2.2 y (axis_ne i))
    have hpos : 0 < tapeLaw d (Function.support (fun w => -g y w)) := by
      apply hc.trans_le
      apply measure_mono_ae
      filter_upwards [hw] with w h
      exact fun h' => neg_ne_zero.mpr (h.2 h' i).ne
    have ht := (integral_pos_iff_support_of_nonneg_ae hle (hi y).neg).mpr hpos
    rw [integral_neg] at ht
    exact neg_pos.mp ht

#print axioms whole_fiber
#print axioms whole_meas
#print axioms averagedRow
#print axioms averaged_signs
end Paper1.Closure.Tiling
end
