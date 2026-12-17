import Mathlib

/-!
# Orthogonal matrices and joint supports of rotated kernels

The orientation space is defined by the same equation as in the geometric
containment theorem, including determinant minus one. The inverse image of a
fixed support under all rotations is contained in a single compact set.
-/

open Matrix Set
noncomputable section
namespace Paper2.Period

variable {d k : Type} [Fintype d] [DecidableEq d]

abbrev Orientation (d : Type) [Fintype d] [DecidableEq d] :=
  {A : Matrix d d ℝ // Aᵀ * A = 1}

theorem identity_orientation : (1 : Matrix d d ℝ)ᵀ * 1 = 1 := by simp

theorem compact_orientations (d : Type) [Fintype d] [DecidableEq d] :
    CompactSpace (Orientation d) := by
  have hcl : IsClosed {A : Matrix d d ℝ | Aᵀ * A = 1} :=
    isClosed_eq (continuous_id.matrix_transpose.matrix_mul continuous_id) continuous_const
  let C : Set (d → d → ℝ) := Icc (fun _ _ => -1) (fun _ _ => 1)
  have hC : IsCompact C := isCompact_Icc
  have hf : Continuous (fun t : d → d → ℝ => Matrix.of t) :=
    continuous_matrix fun i j => (continuous_apply j).comp (continuous_apply i)
  apply isCompact_iff_compactSpace.mp
  apply (hC.image hf).of_isClosed_subset hcl
  intro A hA
  change Aᵀ * A = 1 at hA
  have hb (i j : d) : -1 ≤ A i j ∧ A i j ≤ 1 := by
    have he : (∑ l, A l j * A l j) = 1 := by
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] using
        congrArg (fun B : Matrix d d ℝ => B j j) hA
    have hle : A i j * A i j ≤ ∑ l, A l j * A l j :=
      Finset.single_le_sum (f := fun l => A l j * A l j)
        (fun l _ => mul_self_nonneg _) (Finset.mem_univ i)
    rw [he] at hle
    constructor <;> nlinarith
  exact ⟨fun i j => A i j, ⟨fun i j => (hb i j).1,fun i j => (hb i j).2⟩,rfl⟩

def rotated (f : (k → d → ℝ) → ℝ) (Q : Orientation d) (x : k → d → ℝ) : ℝ :=
  f (fun i => Q.val *ᵥ x i)

theorem continuous_rotated {f : (k → d → ℝ) → ℝ} (hf : Continuous f) :
    Continuous (rotated f).uncurry := by
  have hq : Continuous (fun z : Orientation d × (k → d → ℝ) => z.1.val) :=
    continuous_subtype_val.comp continuous_fst
  exact hf.comp (continuous_pi fun i => hq.matrix_mulVec ((continuous_apply i).comp continuous_snd))

theorem rotated_support {f : (k → d → ℝ) → ℝ} (hs : HasCompactSupport f) :
    ∃ K : Set (k → d → ℝ), IsCompact K ∧ ∀ Q x, x ∉ K → rotated f Q x = 0 := by
  letI := compact_orientations d
  let R (z : Orientation d × (k → d → ℝ)) := fun i => z.1.valᵀ *ᵥ z.2 i
  have hq : Continuous (fun z : Orientation d × (k → d → ℝ) => z.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have hr : Continuous R := continuous_pi fun i =>
    hq.matrix_transpose.matrix_mulVec ((continuous_apply i).comp continuous_snd)
  exact ⟨_, ((isCompact_univ (X := Orientation d)).prod hs).image hr, by
    intro Q x hx
    by_contra hn
    apply hx
    refine ⟨(Q,fun i => Q.val *ᵥ x i),⟨mem_univ _,subset_tsupport f hn⟩,?_⟩
    funext i
    change Q.valᵀ *ᵥ (Q.val *ᵥ x i) = x i
    rw [Matrix.mulVec_mulVec,Q.property,Matrix.one_mulVec]⟩

#print axioms identity_orientation
#print axioms compact_orientations
#print axioms rotated
#print axioms continuous_rotated
#print axioms rotated_support

end Paper2.Period
