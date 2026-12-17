import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Tactic

/-! Relative interior of the image of a finite affine slice of the positive orthant.
The coordinates outside the chosen set are controlled by the linear constraints. -/
open Set Filter Topology
noncomputable section
namespace Paper1.Boxes
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  (D : Submodule ℝ (ι → ℝ)) (p : ι → ℝ) (K : Set ι) (A : (ι → ℝ) →ₗ[ℝ] E)

def poly : Set E := {y | ∃ q, q - p ∈ D ∧ (∀ i ∈ K, 0 ≤ q i) ∧ A q = y}

omit [Fintype ι] in
theorem affine_difference {q : ι → ℝ} (hq : q - p ∈ D) :
    affineSpan ℝ (poly D p K A) ≤ AffineSubspace.mk' (A q) (LinearMap.range (A.comp D.subtype)) := by
  apply affineSpan_le.mpr
  rintro _ ⟨u,hu,_,rfl⟩
  rw [SetLike.mem_coe,AffineSubspace.mem_mk',vsub_eq_sub]
  have h : u-q ∈ D := by simpa only [sub_sub_sub_cancel_right] using D.sub_mem hu hq
  exact ⟨⟨u-q,h⟩,map_sub A u q⟩

theorem local_lift {q : ι → ℝ} (hq : q - p ∈ D) (hq' : ∀ i ∈ K, 0 < q i) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z : E, z - A q ∈ (LinearMap.range (A.comp D.subtype)) →
      dist z (A q) < ε → z ∈ poly D p K A := by
  let L := A.comp D.subtype
  have hon : LinearMap.range L.rangeRestrict = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    rintro ⟨y,⟨u,hu⟩⟩
    exact ⟨u,Subtype.ext hu⟩
  obtain ⟨R,hR⟩ := L.rangeRestrict.exists_rightInverse_of_surjective hon
  have hc := R.continuous_of_finiteDimensional
  have hp : ∀ᶠ x : (LinearMap.range L) in 𝓝 0, ∀ i : ι, i ∈ K → 0 < q i + (R x).val i := by
    rw [eventually_all]
    intro i
    by_cases hi : i ∈ K
    · have ht : Continuous (fun x : (LinearMap.range L) => q i + (R x).val i) :=
        continuous_const.add ((continuous_apply i).comp (continuous_subtype_val.comp hc))
      have hb : 0 < q i + (R 0).val i := by simpa using hq' i hi
      have h : ∀ᶠ x in 𝓝 (0 : LinearMap.range L), 0 < q i + (R x).val i :=
        (ht.continuousAt (x := 0)).eventually (lt_mem_nhds hb)
      filter_upwards [h] with x hx _
      exact hx
    · exact Eventually.of_forall fun _ h => (hi h).elim
  obtain ⟨ε,hε,hball⟩ := Metric.eventually_nhds_iff.mp hp
  refine ⟨ε,hε,?_⟩
  intro z hz he
  let w : (LinearMap.range L) := ⟨z - A q,hz⟩
  have hw : dist w 0 < ε := by
    rw [dist_zero_right]
    change ‖z - A q‖ < ε
    rwa [← dist_eq_norm]
  have hv : A (R w).val = z - A q := by
    have h : L.rangeRestrict (R w) = w := DFunLike.congr_fun hR w
    exact congrArg Subtype.val h
  refine ⟨q + (R w).val, ?_,fun i hi => (hball hw i hi).le,?_⟩
  · rw [add_sub_right_comm]
    exact D.add_mem hq (R w).property
  · rw [map_add,hv];abel

theorem positive_interior {q : ι → ℝ} (hq : q - p ∈ D) (hq' : ∀ i ∈ K, 0 < q i) :
    A q ∈ intrinsicInterior ℝ (poly D p K A) := by
  obtain ⟨ε,hε,hb⟩ := local_lift D p K A hq hq'
  have hmem : A q ∈ poly D p K A := ⟨q,hq,fun i hi => (hq' i hi).le,rfl⟩
  refine mem_intrinsicInterior.mpr ⟨⟨A q,subset_affineSpan ℝ _ hmem⟩,?_,rfl⟩
  apply mem_interior_iff_mem_nhds.mpr
  refine Metric.mem_nhds_iff.mpr ⟨ε,hε,?_⟩
  intro z hz
  have h := affine_difference D p K A hq z.property
  exact hb z.val ((AffineSubspace.mem_mk' _ _ _).mp h) hz

theorem extend_ray {B : Set E} {y b : E} (hy : y ∈ intrinsicInterior ℝ B) (hb : b ∈ B) :
    ∃ t : ℝ, 0 < t ∧ y + t • (y-b) ∈ B := by
  obtain ⟨u,hu,rfl⟩ := mem_intrinsicInterior.mp hy
  obtain ⟨ε,hε,h⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hu)
  have hc : Continuous (fun t : ℝ => u.val + t • (u.val-b)) := by fun_prop
  have ht : ∀ᶠ t : ℝ in 𝓝 0, u.val + t • (u.val-b) ∈ Metric.ball u.val ε := by
    apply (hc.continuousAt (x:=0)).eventually
    simpa using Metric.ball_mem_nhds u.val hε
  obtain ⟨t,ht',ht''⟩ := ((frequently_gt_nhds (0:ℝ)).and_eventually ht).exists
  have hv := AffineSubspace.vsub_mem_direction u.property (subset_affineSpan ℝ _ hb)
  have hm : u.val + t • (u.val-b) ∈ affineSpan ℝ B := by
    rw [add_comm]
    exact AffineSubspace.vadd_mem_of_mem_direction ((affineSpan ℝ B).direction.smul_mem t hv) u.property
  exact ⟨t,ht',h (show (⟨_,hm⟩ : affineSpan ℝ B) ∈ Metric.ball u ε from ht'')⟩

theorem positive_iff (hp : ∀ i ∈ K, 0 < p i) (y : E) :
    y ∈ intrinsicInterior ℝ (poly D p K A) ↔
      ∃ q, q - p ∈ D ∧ (∀ i ∈ K, 0 < q i) ∧ A q = y := by
  constructor
  · intro hy
    have hb : A p ∈ poly D p K A := ⟨p,by simp,fun i hi => (hp i hi).le,rfl⟩
    obtain ⟨t,ht,q,hq,hpos,he⟩ := extend_ray hy hb
    have ht' : (1+t) ≠ 0 := by positivity
    refine ⟨(1+t)⁻¹ • (q + t • p),?_,?_,?_⟩
    · have heq : (1+t)⁻¹ • (q + t • p) - p = (1+t)⁻¹ • (q-p) := by
        ext i
        simp only [Pi.smul_apply,Pi.sub_apply,Pi.add_apply,smul_eq_mul]
        field_simp
        ring
      rw [heq]
      exact D.smul_mem _ hq
    · intro i hi
      simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul]
      exact mul_pos (by positivity) (add_pos_of_nonneg_of_pos (hpos _ hi) (mul_pos ht (hp _ hi)))
    · rw [map_smul,map_add,map_smul,he,smul_sub,← add_sub_assoc,sub_add_cancel,show y + t • y = (1+t) • y by rw [add_smul,one_smul],inv_smul_smul₀ ht']
  · rintro ⟨q,hq,hpos,rfl⟩
    exact positive_interior D p K A hq hpos

#print axioms affine_difference
#print axioms local_lift
#print axioms positive_interior
#print axioms extend_ray
#print axioms positive_iff
end Paper1.Boxes
end
