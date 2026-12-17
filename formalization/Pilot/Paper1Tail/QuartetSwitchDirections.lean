import Pilot.Paper1Tail.QuartetSwitchSimplexLaw

/-! The exact support omits zero and contains every axis. In the high-dimensional
case its enlargements always have a nonempty transverse parameter list. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1Full.AnchorDensity
open Paper1Full.Conservation Paper1Tail.Reserve Paper1Tail.Pairing
noncomputable section
namespace Paper1Tail.QuartetSwitch
variable {d : ℕ}
set_option maxHeartbeats 1700000

theorem exists_support (C : Grid d → ℝ) (he : ∀ u, C (-u) = C u)
    (hf : (Function.support C).Finite) (ha : ∀ a, C (unitVec a) < 0) :
    ∃ S : Finset (Grid d), (∀ u, u ∈ S ↔ u ≠ 0 ∧ C u ≠ 0) ∧ (0 : Grid d) ∉ S ∧
      (∀ u ∈ S, -u ∈ S) ∧ (∀ a, unitVec a ∈ S) := by
  let S := hf.toFinset.erase 0
  have hs (u : Grid d) : u ∈ S ↔ u ≠ 0 ∧ C u ≠ 0 := by
    simp only [S,mem_erase,Set.Finite.mem_toFinset,Function.mem_support]
  refine ⟨S,hs,by simp [S],?_,fun a => (hs _).mpr ⟨unit_ne a,(ha a).ne⟩⟩
  intro u hu
  obtain ⟨hn,hc⟩ := (hs _).mp hu
  exact (hs _).mpr ⟨neg_ne_zero.mpr hn,by rwa [he]⟩

theorem transverse_axis (hd : 3 ≤ d) (i : Fin d) : ∃ a, ¬sameDir (unitVec a) (unitVec i) := by
  have hx : ∃ a : Fin d, a ≠ i := by
    by_cases hi : i.val = 0
    · exact ⟨⟨1,by omega⟩,by intro h; have := congrArg Fin.val h; simp [hi] at this⟩
    · exact ⟨⟨0,by omega⟩,by intro h; exact hi (congrArg Fin.val h.symm)⟩
  obtain ⟨a,hne⟩ := hx
  refine ⟨a,?_⟩
  rintro (h|h) <;> have := congrFun h a <;> simp [unitVec,hne] at this

theorem directions (hd : 3 ≤ d) (i : Fin d) (S : Finset (Grid d))
    (h₀ : (0 : Grid d) ∉ S) (hs : ∀ u ∈ S, -u ∈ S) (ha : ∀ a, unitVec a ∈ S) :
    ∃ T : Finset (Grid d), T.Nonempty ∧ T ⊆ S ∧ (∀ j : T, j.val ≠ 0) ∧
      (∀ j : T, ¬sameDir j.val (unitVec i)) ∧ (∀ j k : T, sameDir j.val k.val → j = k) ∧
      (∀ u, u ∈ S ↔ ∃ j, sameDir u (disp i (fun j : T => j.val) j)) := by
  obtain ⟨a,hne⟩ := transverse_axis hd i
  obtain ⟨T,hT,ht,hn,hu,hc⟩ := representatives S i hs h₀ ⟨_,ha a,hne⟩
  refine ⟨T,hT,ht,fun j => (hn j j.property).1,fun j => (hn j j.property).2,
    fun j k e => Subtype.ext (hu _ j.property _ k.property e),?_⟩
  intro u
  constructor
  · intro h
    by_cases e : sameDir u (unitVec i)
    · exact ⟨none,e⟩
    obtain ⟨z,hz,he⟩ := hc u h e
    exact ⟨some ⟨z,hz⟩,dir_symm he⟩
  · rintro ⟨j,h⟩
    have hmem : disp i (fun j : T => j.val) j ∈ S := by
      cases j with
      | none => exact ha i
      | some k => exact ht k.property
    rcases h with rfl|rfl
    · exact hmem
    · exact hs _ hmem

#print axioms exists_support
#print axioms transverse_axis
#print axioms directions
end Paper1Tail.QuartetSwitch
end
