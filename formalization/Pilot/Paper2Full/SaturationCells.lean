import Pilot.Paper2Full.PeriodTemplate
import Pilot.Paper2Full.Geometry

/-! Periodic counting for arbitrary translated orthogonal images. The windows
are cubes in coordinates. Distances and the orthogonal group remain Euclidean. -/
open MeasureTheory Set Matrix Metric Paper2.Period
open scoped ENNReal
noncomputable section
namespace Paper2.Saturation
set_option maxHeartbeats 1300000
variable {d m : ℕ}

def radiusLoss (A : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ‖(⟨A.mulVecLin,A.mulVecLin.continuous_of_finiteDimensional⟩ :
    (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))‖

theorem loss_nonneg (A : Matrix (Fin d) (Fin d) ℝ) : 0 ≤ radiusLoss A := norm_nonneg _

def unitTile (z : Fin d → ℤ) : Set (Fin d → ℝ) :=
  univ.pi fun i => Ico (z i : ℝ) ((z i : ℝ) + 1)

theorem tile_volume (z : Fin d → ℤ) : volume (unitTile z) = 1 := by
  simp [unitTile,volume_pi_pi,Real.volume_Ico]

theorem tile_bound (A : Matrix (Fin d) (Fin d) ℝ) {z : Fin d → ℤ}
    {x : Fin d → ℝ} (hx : x ∈ unitTile z) :
    ‖A *ᵥ x - A *ᵥ (fun i => (z i : ℝ))‖ ≤ radiusLoss A := by
  let B : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
    ⟨A.mulVecLin,A.mulVecLin.continuous_of_finiteDimensional⟩
  rw [← mulVec_sub]
  refine (B.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) ?_)
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Real.norm_eq_abs,Pi.sub_apply,abs_le]
  obtain ⟨hl,hr⟩ := hx i (mem_univ i)
  constructor <;> linarith

theorem preimage_closed_volume (A : Matrix (Fin d) (Fin d) ℝ) (ha : A.det ≠ 0)
    (b : Fin d → ℝ) {R : ℝ} (hr : 0 ≤ R) :
    volume (A.toLin' ⁻¹' closedBall b R) = ENNReal.ofReal (|A.det|⁻¹ * (2*R)^d) := by
  rw [← Measure.map_apply A.toLin'.continuous_of_finiteDimensional.measurable
    measurableSet_closedBall,Real.map_matrix_volume_pi_eq_smul_volume_pi ha,
    Measure.smul_apply,smul_eq_mul,Real.volume_pi_closedBall _ hr,
    Fintype.card_fin,abs_inv,ENNReal.ofReal_mul (by positivity)]

/-- In a single motif fiber the half-open lattice cells are disjoint.
The union lies in the preimage of a cube enlarged by one cell diameter. -/
theorem fiber_count {ι : Type} (s : Finset ι) (z : ι → Fin d → ℤ)
    (hi : InjOn z (s : Set ι)) (A : Matrix (Fin d) (Fin d) ℝ) (ha : A.det ≠ 0)
    (b : Fin d → ℝ) {R : ℝ} (hr : 0 ≤ R)
    (hp : ∀ i ∈ s, ‖A *ᵥ (fun j => (z i j : ℝ)) + b‖ ≤ R) :
    (s.card : ℝ) ≤ |A.det|⁻¹ * (2*(R + radiusLoss A))^d := by
  have hd : PairwiseDisjoint (s : Set ι) (fun i => unitTile (z i)) := by
    intro i hi' j hj' hij
    refine Set.disjoint_left.mpr fun x hx hy => hij (hi hi' hj' ?_)
    funext k
    exact (Int.floor_eq_iff.mpr (hx k (mem_univ k))).symm.trans
      (Int.floor_eq_iff.mpr (hy k (mem_univ k)))
  have hm (i : ι) (_ : i ∈ s) : MeasurableSet (unitTile (z i)) :=
    MeasurableSet.pi countable_univ fun _ _ => measurableSet_Ico
  have hsub : (⋃ i ∈ s, unitTile (z i)) ⊆ A.toLin' ⁻¹' closedBall (-b) (R + radiusLoss A) := by
    intro x hx
    obtain ⟨i,hi',hx⟩ := mem_iUnion₂.mp hx
    change dist (A *ᵥ x) (-b) ≤ R + radiusLoss A
    rw [dist_eq_norm,sub_neg_eq_add,add_comm R]
    have h := (norm_add_le _ _).trans (add_le_add (tile_bound A hx) (hp i hi'))
    rwa [← add_assoc,sub_add_cancel] at h
  have ht := measure_mono (μ := volume) hsub
  have h0 := add_nonneg hr (loss_nonneg A)
  rw [measure_biUnion_finset hd hm,preimage_closed_volume A ha _ h0] at ht
  simp only [tile_volume,Finset.sum_const,nsmul_eq_mul,mul_one] at ht
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top ht
  simpa only [ENNReal.toReal_natCast,ENNReal.toReal_ofReal (by positivity :
    0 ≤ |A.det|⁻¹ * (2*(R + radiusLoss A))^d)] using h

def density (V : Matrix (Fin d) (Fin d ⊕ Fin m) ℝ) : ℝ :=
  (m : ℝ) / |(basis V).det|

theorem rotated_det {Q : Matrix (Fin d) (Fin d) ℝ} (hq : Qᵀ * Q = 1)
    (L : Matrix (Fin d) (Fin d) ℝ) : |(Q * L).det| = |L.det| := by
  have h := congrArg Matrix.det hq
  rw [det_mul,det_transpose,det_one] at h
  have he : |Q.det| = 1 := by nlinarith [sq_abs Q.det,abs_nonneg Q.det]
  rw [det_mul,abs_mul,he,one_mul]

theorem template_count {V : Matrix (Fin d) (Fin d ⊕ Fin m) ℝ} (hv : generic V)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hq : Qᵀ * Q = 1) (b : Fin d → ℝ)
    (s : Finset (Fin d → ℝ)) {R : ℝ} (hr : 0 ≤ R)
    (hs : ∀ x ∈ s, ‖x‖ ≤ R) (ht : (s : Set (Fin d → ℝ)) ⊆
      (fun y => Q *ᵥ y + b) '' Template V) :
    (s.card : ℝ) ≤ density V * (2 * (R + radiusLoss (Q * basis V)))^d := by
  classical
  let A := Q * basis V
  let c := fun i => Q *ᵥ offset V i + b
  have hA : |A.det| = |(basis V).det| := rotated_det hq _
  have ha : A.det ≠ 0 := by
    apply abs_pos.mp
    rw [hA]
    exact abs_pos.mpr (prefix_invertible V hv).ne_zero
  have hrepr : ∀ x ∈ s, ∃ i : Fin m, ∃ z : Fin d → ℤ,
      A *ᵥ (fun j => (z j : ℝ)) + c i = x := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := ht hx
    have hy' : y ∈ Set.range (point V 0) := by
      rw [point_image]
      exact ⟨y,hy,by simp⟩
    obtain ⟨⟨i,z⟩,rfl⟩ := hy'
    refine ⟨i,z,?_⟩
    simp only [A,c,point,add_zero,mulVec_add,mulVec_mulVec,add_assoc]
  by_cases hm : Nonempty (Fin m)
  · choose! i z he using hrepr
    have hsum := Finset.card_eq_sum_card_fiberwise (f := i) (s := s) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)
    rw [hsum,Nat.cast_sum]
    calc
      _ ≤ ∑ _j : Fin m, |A.det|⁻¹ * (2 * (R + radiusLoss A))^d := by
        apply Finset.sum_le_sum
        intro j _
        refine fiber_count _ z ?_ A ha (c j) hr ?_
        · intro x hx y hy hxy
          obtain ⟨hx,hix⟩ := Finset.mem_filter.mp hx
          obtain ⟨hy,hiy⟩ := Finset.mem_filter.mp hy
          have hx' := he x hx
          have hy' := he y hy
          rw [hix,hxy] at hx'
          rw [hiy] at hy'
          exact hx'.symm.trans hy'
        · intro x hx
          obtain ⟨hx,hix⟩ := Finset.mem_filter.mp hx
          rw [← hix,he x hx]
          exact hs x hx
      _ = _ := by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
        hA,density,div_eq_mul_inv,mul_assoc]
  · have hempty : s = ∅ := Finset.eq_empty_iff_forall_not_mem.mpr fun x hx =>
      hm ⟨(hrepr x hx).choose⟩
    rw [hempty,Finset.card_empty,Nat.cast_zero,density]
    have := loss_nonneg (Q * basis V)
    positivity

#print axioms loss_nonneg
#print axioms tile_volume
#print axioms tile_bound
#print axioms preimage_closed_volume
#print axioms fiber_count
#print axioms rotated_det
#print axioms template_count
end Paper2.Saturation
end
