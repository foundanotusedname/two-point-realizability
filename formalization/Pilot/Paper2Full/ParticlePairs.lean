import Pilot.Paper2Full.RepulsiveRealization

/-! Distinct particle indices at possibly repeated locations. The extra diagonal
term counts m(m-1) ordered pairs at a site of multiplicity m. -/
open MeasureTheory Set Paper3.PoissonPartition Paper3.PoissonMarked Paper2.PairProcess
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Particles
set_option maxHeartbeats 1200000
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {Z : Ω → Measure (Space d)} {ρ : ℝ} {g : Space d → ℝ}

def indexedTwo (ξ : Measure (Space d)) (w : Space d → Space d → ℝ≥0∞) : ℝ≥0∞ :=
  factorialTwo ξ w + ∫⁻ x, (ξ {x} - 1) * w x x ∂ξ

def counting (ξ : Measure (Space d)) : Prop :=
  ∃ S : Set (Space d), S.Countable ∧ ξ.restrict S = ξ ∧ ∀ x ∈ S, 1 ≤ ξ {x}

theorem count_restricted (S : Set (Space d)) (hS : S.Countable) :
    counting (Measure.count.restrict S) := by
  refine ⟨S,hS,?_,?_⟩
  · rw [Measure.restrict_restrict hS.measurableSet,inter_self]
  · intro x hx
    rw [Measure.restrict_apply (measurableSet_singleton _),inter_eq_left.mpr (singleton_subset_iff.mpr hx)]
    simp

theorem simple_indexed {ξ : Measure (Space d)} {S : Set (Space d)}
    (h : ξ = Measure.count.restrict S) (w : Space d → Space d → ℝ≥0∞) :
    indexedTwo ξ w = factorialTwo ξ w := by
  have he : (fun x => (ξ {x} - 1) * w x x) = fun _ => 0 := by
    funext x
    have hx : ξ {x} ≤ 1 := by
      rw [h]
      exact (Measure.restrict_le_self (s:=S) {x}).trans (by simp)
    rw [tsub_eq_zero_of_le hx,zero_mul]
  unfold indexedTwo
  rw [he,lintegral_zero,add_zero]

theorem no_multiplicity {ξ : Measure (Space d)} (hs : counting ξ)
    (hd : (∫⁻ x, ξ {x} - 1 ∂ξ) = 0) :
    ∃ S : Set (Space d), S.Countable ∧ ξ = Measure.count.restrict S := by
  obtain ⟨S,hS,he,hx⟩ := hs
  have h1 (x : Space d) (hm : x ∈ S) : ξ {x} = 1 := by
    apply le_antisymm _ (hx x hm)
    have hle : (∫⁻ y in {x}, ξ {y} - 1 ∂ξ) ≤ 0 := by
      exact (lintegral_mono' Measure.restrict_le_self (le_refl (fun y => ξ {y} - 1))).trans_eq hd
    rw [Measure.restrict_singleton,lintegral_smul_measure,lintegral_dirac,smul_eq_mul] at hle
    have hne : ξ {x} ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (hx x hm))
    exact tsub_eq_zero_iff_le.mp ((mul_eq_zero.mp (nonpos_iff_eq_zero.mp hle)).resolve_left hne)
  have hzero : ξ Sᶜ = 0 := by
    have ha := congrArg (fun ν : Measure (Space d) => ν Sᶜ) he
    simpa [Measure.restrict_apply hS.measurableSet.compl] using ha.symm
  have hor : ∀ x, ξ {x} = 0 ∨ ξ {x} = 1 := by
    intro x
    by_cases hx' : x ∈ S
    · exact Or.inr (h1 x hx')
    · exact Or.inl (measure_mono_null (singleton_subset_iff.mpr hx') hzero)
  obtain ⟨hcount,hrepr⟩ := countable_measure_atoms ξ hS hzero hor
  exact ⟨_,hcount,hrepr⟩

#print axioms count_restricted
#print axioms simple_indexed
#print axioms no_multiplicity
end Paper2.Particles
end
