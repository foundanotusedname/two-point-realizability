import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Tactic

/-! Measurable radial sorting by a finite comparison table. The choice of
ordering within a tie is immaterial, but its measurability is essential. -/
open Set MeasureTheory
open scoped Classical
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 1800000
variable {n : ℕ}

abbrev OrderTable (n : ℕ) := Fin n → Fin n → Bool

def tableOf (r : Fin n → ℝ) : OrderTable n := fun i j => if r i ≤ r j then true else false

def tablePerm (t : OrderTable n) : Equiv.Perm (Fin n) :=
  if h : ∃ σ : Equiv.Perm (Fin n), ∀ i j : Fin n, i ≤ j → t (σ i) (σ j) = true then
    Classical.choose h else Equiv.refl _

def radialPerm (r : Fin n → ℝ) : Equiv.Perm (Fin n) := tablePerm (tableOf r)

theorem perm_order (r : Fin n → ℝ) : Monotone (r ∘ radialPerm r) := by
  have h : ∃ σ : Equiv.Perm (Fin n), ∀ i j : Fin n, i ≤ j → tableOf r (σ i) (σ j) = true := by
    refine ⟨Tuple.sort r,?_⟩
    intro i j hij
    have hh : r (Tuple.sort r i) ≤ r (Tuple.sort r j) := Tuple.monotone_sort r hij
    simp only [tableOf,if_pos hh]
  intro i j hij
  simp only [Function.comp_apply,radialPerm,tablePerm,dif_pos h]
  simpa only [tableOf,ite_eq_left_iff, Bool.false_eq_true,imp_false,not_not] using
    (Classical.choose_spec h i j hij)

theorem table_measurable (n : ℕ) : Measurable (tableOf (n:=n)) := by
  apply measurable_pi_lambda
  intro i
  apply measurable_pi_lambda
  intro j
  exact Measurable.ite (measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j))
    measurable_const measurable_const

theorem permute_measurable {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    {r : Ω → Fin n → ℝ} (hr : Measurable r) {x : Ω → Fin n → E} (hx : Measurable x)
    (i : Fin n) : Measurable (fun ω => x ω (radialPerm (r ω) i)) := by
  have hm (t : OrderTable n) := ((measurable_pi_apply (tablePerm t i)).comp hx)
  have ht := (table_measurable n).comp hr
  intro S hS
  have he : (fun ω => x ω (radialPerm (r ω) i)) ⁻¹' S =
      ⋃ t : OrderTable n, (tableOf ∘ r) ⁻¹' {t} ∩ ((fun ω => x ω (tablePerm t i)) ⁻¹' S) := by
    ext ω
    simp only [mem_preimage,mem_iUnion,mem_inter_iff,mem_singleton_iff]
    constructor
    · exact fun h => ⟨_,rfl,h⟩
    · rintro ⟨t,rfl,h⟩
      exact h
  rw [he]
  exact MeasurableSet.iUnion fun t => (ht (measurableSet_singleton t)).inter (hm t hS)

#print axioms perm_order
#print axioms table_measurable
#print axioms permute_measurable
end Paper2.Selection
end
