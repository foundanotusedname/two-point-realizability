import Pilot.Paper1Full.Resampling
import Pilot.Paper1Phase.FluxReal
import Mathlib.Order.WellFounded

/-! Each strict ordering of the marks along an injectively labelled path
has the same mass. The factorial upper bound needs no atom hypothesis. -/
open MeasureTheory Paper1Full.Resampling Paper1Phase.FluxReal
open scoped Function
noncomputable section
namespace Paper1Tail.Planar
attribute [local instance] Paper1Phase.FluxReal.uniform_prob
variable {I : Type} {n : ℕ}

def orderedPath (g : Fin n → I) := {r : I → ℝ | StrictAnti (r ∘ g)}

theorem ordered_meas (g : Fin n → I) : MeasurableSet (orderedPath g) := by
  have he : orderedPath g = ⋂ i : Fin n, ⋂ j : Fin n, ⋂ _ : i < j, {r : I → ℝ | r (g j) < r (g i)} := by
    ext r
    simp only [orderedPath,StrictAnti,Function.comp_apply,Set.mem_setOf_eq,Set.mem_iInter]
  rw [he]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_lt (measurable_pi_apply (g j)) (measurable_pi_apply (g i))

theorem ordered_mass (g : Fin n → I) (hg : Function.Injective g) :
    (iid uniform I) (orderedPath g) = Measure.pi (fun _ : Fin n => uniform) (orderedPath id) := by
  rw [← finite_law uniform g hg,Measure.map_apply
    (measurable_pi_lambda _ (fun k => measurable_pi_apply (g k))) (ordered_meas _)]
  rfl

theorem order_disjoint (g : Fin n → I) :
    Pairwise (Disjoint on (fun σ : Equiv.Perm (Fin n) => orderedPath (g ∘ σ))) := by
  intro σ τ hστ
  apply Set.disjoint_left.mpr
  intro r hr hr'
  have h₁ : StrictAnti (r ∘ (g ∘ σ)) := hr
  have h₂ : StrictAnti (r ∘ (g ∘ τ)) := hr'
  have he : r ∘ (g ∘ σ) = r ∘ (g ∘ τ) := by
    apply (h₁.range_inj h₂).mp
    ext y
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨τ.symm (σ i),by simp⟩
    · rintro ⟨i,rfl⟩
      exact ⟨σ.symm (τ i),by simp⟩
  apply hστ
  apply Equiv.ext
  intro i
  have hh : i = σ.symm (τ i) := h₁.injective (by rw [congrFun he i]; simp)
  exact σ.apply_eq_iff_eq_symm_apply.mpr hh

theorem ordered_bound (g : Fin n → I) :
    (iid uniform I).real (orderedPath g) ≤ 1 / (n.factorial : ℝ) := by
  by_cases hg : Function.Injective g
  · let E (σ : Equiv.Perm (Fin n)) := orderedPath (g ∘ σ)
    have he (σ : Equiv.Perm (Fin n)) : (iid uniform I).real (E σ) =
        (iid uniform I).real (orderedPath g) := by
      unfold E
      rw [measureReal_def,ordered_mass _ (hg.comp σ.injective),measureReal_def,ordered_mass _ hg]
    have hh : (iid uniform I).real (⋃ σ, E σ) ≤ 1 :=
      (measureReal_mono (Set.subset_univ _)).trans_eq measureReal_univ_eq_one
    rw [measureReal_iUnion_fintype (order_disjoint g) (fun _ => ordered_meas _)] at hh
    change (∑ σ, (iid uniform I).real (E σ)) ≤ 1 at hh
    simp_rw [he] at hh
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul] at hh
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact hh
  · have he : orderedPath g = ∅ := by
      ext r
      exact iff_of_false (fun hr => hg (fun _ _ h =>
        (show StrictAnti (r ∘ g) from hr).injective (congrArg r h))) (fun h => h)
    rw [he,measureReal_empty]
    positivity

#print axioms ordered_meas
#print axioms ordered_mass
#print axioms order_disjoint
#print axioms ordered_bound
end Paper1Tail.Planar
end
