import Pilot.Paper1Tail.QuartetSwitchClasses

/-! The signed displacement list of any finite symmetric support can be
reduced to one direction per opposite pair while retaining a chosen axis. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1Full.AnchorDensity
open Paper1Full.Conservation Paper1Tail.Reserve Paper1Tail.Pairing
open scoped Classical
noncomputable section
namespace Paper1Tail.QuartetSwitch
variable {d : ℕ}
set_option maxHeartbeats 1500000

theorem representatives (S : Finset (Grid d)) (i : Fin d)
    (hs : ∀ u ∈ S, -u ∈ S) (h₀ : (0 : Grid d) ∉ S)
    (ho : ∃ u ∈ S, ¬sameDir u (unitVec i)) :
    ∃ T : Finset (Grid d), T.Nonempty ∧ T ⊆ S ∧ (∀ z ∈ T, z ≠ 0 ∧ ¬sameDir z (unitVec i)) ∧
      (∀ z ∈ T, ∀ w ∈ T, sameDir z w → z = w) ∧
      ∀ u ∈ S, ¬sameDir u (unitVec i) → ∃ z ∈ T, sameDir z u := by
  obtain ⟨f,hf⟩ := Countable.exists_injective_nat (Grid d)
  let T := S.filter fun z => ¬sameDir z (unitVec i) ∧ f z < f (-z)
  have cover (u) (hu : u ∈ S) (he : ¬sameDir u (unitVec i)) : ∃ z ∈ T, sameDir z u := by
    have hn : f u ≠ f (-u) := by
      intro e
      have hne := hf e
      apply h₀
      have hz : u = 0 := by
        ext k
        have hk := congrFun hne k
        simp only [Pi.neg_apply,Pi.zero_apply] at hk ⊢
        omega
      rwa [← hz]
    rcases lt_or_gt_of_ne hn with ha|ha
    · exact ⟨u,mem_filter.mpr ⟨hu,he,ha⟩,Or.inl rfl⟩
    · refine ⟨-u,mem_filter.mpr ⟨hs u hu,fun e => he (dir_trans ?_ e),by simpa using ha⟩,Or.inr rfl⟩
      exact Or.inr (neg_neg u).symm
  refine ⟨T,?_,filter_subset _ _,?_,?_,cover⟩
  · obtain ⟨u,hu,he⟩ := ho
    obtain ⟨z,hz,_⟩ := cover u hu he
    exact ⟨z,hz⟩
  · intro z hz
    obtain ⟨hz,he,_⟩ := mem_filter.mp hz
    exact ⟨fun e => h₀ (e ▸ hz),he⟩
  · intro z hz w hw he
    rcases he with he|he
    · exact he
    · have ha := (mem_filter.mp hz).2.2
      have hb := (mem_filter.mp hw).2.2
      rw [he,neg_neg] at ha
      exact (not_lt_of_ge hb.le ha).elim

#print axioms representatives
end Paper1Tail.QuartetSwitch
end
