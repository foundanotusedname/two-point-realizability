import Pilot.Paper1Boxes.IndependentLayers
import Pilot.Paper1Full.RiskSummability

/-! Resample one coordinate of a dependent stream at every lattice site.
Cylinder probabilities identify the resulting law. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1Full.RiskSummability Paper1.Boxes
noncomputable section
namespace Paper1Tail.Pivotal
variable {A : ℕ → Type} [∀ n, MeasurableSpace (A n)] (μ : ∀ n, Measure (A n))
  [∀ n, IsProbabilityMeasure (μ n)]

def refreshOne (n : ℕ) (p : ((k : ℕ) → A k) × A n) := Function.update p.1 n p.2

theorem refreshOne_law (n : ℕ) : MeasurePreserving (refreshOne (A:=A) n)
    ((Measure.infinitePi μ).prod (μ n)) (Measure.infinitePi μ) := by
  have hm : Measurable (refreshOne (A:=A) n) := measurable_update'
  refine ⟨hm,Measure.eq_infinitePi μ (fun s t ht => ?_)⟩
  have he : refreshOne n ⁻¹' Set.pi (↑s) t = (Set.pi (↑(s.erase n)) t) ×ˢ
      (if n ∈ s then t n else Set.univ) := by
    ext p
    constructor
    · intro h
      constructor
      · intro j hj
        obtain ⟨hne,hj'⟩ := mem_erase.mp hj
        simpa only [refreshOne,Function.update_of_ne hne] using h (i:=j) hj'
      · split
        next hi => simpa only [refreshOne,Function.update_self] using h (i:=n) hi
        next => exact Set.mem_univ _
    · rintro ⟨h,g⟩ j hj
      by_cases he' : j = n
      · subst j
        simpa only [refreshOne,Function.update_self,if_pos (show n ∈ s from hj)] using g
      · simpa only [refreshOne,Function.update_of_ne he'] using h (i:=j) (mem_erase.mpr ⟨he',hj⟩)
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet ht),he,Measure.prod_prod,
    Measure.infinitePi_pi _ (fun j hj => ht j (mem_of_mem_erase hj))]
  by_cases hi : n ∈ s
  · rw [if_pos hi]
    exact prod_erase_mul _ _ hi
  · rw [if_neg hi,measure_univ,mul_one,Finset.erase_eq_of_not_mem hi]

def refreshField {I : Type} (n : ℕ) (p : (I → (k : ℕ) → A k) × (I → A n))
    (i : I) := refreshOne n (p.1 i,p.2 i)

theorem refreshField_law (I : Type) (n : ℕ) : MeasurePreserving (refreshField (A:=A) (I:=I) n)
    ((iid (Measure.infinitePi μ) I).prod (iid (μ n) I)) (iid (Measure.infinitePi μ) I) :=
  (iid_action ((Measure.infinitePi μ).prod (μ n)) (Measure.infinitePi μ)
    (fun _ : I => refreshOne n) (fun _ => refreshOne_law μ n)).comp
      (Layers.join_law (Measure.infinitePi μ) (μ n) I)

theorem refresh_integral {I : Type} (n : ℕ) (F : (I → (k : ℕ) → A k) → ℝ) (hf : Measurable F)
    (hi : Integrable F (iid (Measure.infinitePi μ) I)) :
    (∫ ω, F ω ∂iid (Measure.infinitePi μ) I) =
      ∫ ω, ∫ u, F (refreshField n (ω,u)) ∂iid (μ n) I ∂iid (Measure.infinitePi μ) I := by
  have hp := refreshField_law μ I n
  have he := integral_map (μ:=(iid (Measure.infinitePi μ) I).prod (iid (μ n) I))
    hp.measurable.aemeasurable hf.aestronglyMeasurable
  rw [hp.map_eq] at he
  exact he.trans (integral_prod _ ((hp.integrable_comp hf.aestronglyMeasurable).mpr hi))

#print axioms refreshOne_law
#print axioms refreshField_law
#print axioms refresh_integral
end Paper1Tail.Pivotal
end
