import Pilot.Paper2Full.PeriodPhase

/-!
# The indexed phase law uses the geometric template

For a generic period-motif matrix every label gives a different particle.
The range of the indexed configuration is the translate of the exact set
appearing in the containment theorem.
-/

open Set Matrix
noncomputable section
namespace Paper2.Period

variable {d p : Type} [Fintype d] [Fintype p] [DecidableEq p]

def particleLabel (a : p × (d → ℤ)) : d ⊕ p → ℤ := Sum.elim a.2 (Roots.unit a.1)

theorem point_label (V : Matrix d (d ⊕ p) ℝ) (u : d → ℝ) (a : p × (d → ℤ)) :
    point V u a = pt V (particleLabel a) + basis V *ᵥ u := by
  have hp : pt V (particleLabel a) =
      basis V *ᵥ (fun i => (a.2 i : ℝ)) + offset V a.1 := by
    ext i
    simp [pt, particleLabel, basis, offset, mulVec, dotProduct, Fintype.sum_sum_type,
      Roots.unit, mul_ite]
  rw [hp, point, mulVec_add, add_right_comm]

theorem point_image (V : Matrix d (d ⊕ p) ℝ) (u : d → ℝ) :
    Set.range (point V u) = (fun x => x + basis V *ᵥ u) '' Template V := by
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨pt V (particleLabel a), ⟨particleLabel a, a.1, rfl, rfl⟩, (point_label V u a).symm⟩
  · rintro ⟨y, ⟨t, i, ht, rfl⟩, rfl⟩
    let a : p × (d → ℤ) := (i, fun j => t (.inl j))
    have he : particleLabel a = t := by
      funext j
      cases j with
      | inl z => rfl
      | inr z => exact congrFun ht.symm z
    exact ⟨a, by rw [point_label, he]⟩

theorem point_injective [Nonempty d] {V : Matrix d (d ⊕ p) ℝ} (hv : generic V)
    (u : d → ℝ) : Function.Injective (point V u) := by
  intro a b hab
  rw [point_label, point_label, add_left_inj] at hab
  have hz : pt V (particleLabel a - particleLabel b) = 0 := by rw [pt_sub, hab, sub_self]
  have hs : sqLen V (particleLabel a - particleLabel b) = sqLen V 0 := by
    unfold sqLen
    have h0 : pt V 0 = 0 := by
      simpa only [sub_self] using pt_sub V (particleLabel a) (particleLabel a)
    rw [hz, h0]
  have he : particleLabel a = particleLabel b := by
    apply sub_eq_zero.mp
    rcases length_unique V hv _ _ hs with h | h <;> simpa using h
  apply Prod.ext
  · have h := congrFun he (.inr a.1)
    apply Classical.byContradiction
    intro hne
    simp [particleLabel, Roots.unit, hne] at h
  · exact funext fun i => congrFun he (.inl i)

#print axioms particleLabel
#print axioms point_label
#print axioms point_image
#print axioms point_injective

end Paper2.Period
