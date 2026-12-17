import Pilot.Paper1Tail.QuartetSurvival

/-! Across the infinite sequence of rounds, the nontrivial edges form a
measurable matching. Almost surely its domain is exactly the uncovered set. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1Full.Conservation
open Paper1Full.AnchorDensity Paper1Full.RiskSummability Paper1Tail.Reserve
open Paper1Tail.Pivotal (scale scale_pos)
noncomputable section
namespace Paper1Tail.Pairing
variable {d : ℕ} (D : Finset (Grid d))

def edge (x y : Grid d) := {ω : Sample d | x ≠ y ∧ ∃ k, nextMate D ω k x = y}

theorem edge_meas (x y : Grid d) : MeasurableSet (edge D x y) := by
  by_cases hn : x = y
  · simp [edge,hn]
  simp only [edge,hn,ne_eq,not_false_eq_true,true_and,Set.setOf_exists]
  exact MeasurableSet.iUnion fun k => ((measurable_pi_apply x).comp (nextMate_meas D k))
    (measurableSet_singleton y)

theorem edge_symm {ω : Sample d} {x y : Grid d} (h : ω ∈ edge D x y) : ω ∈ edge D y x := by
  obtain ⟨hn,k,rfl⟩ := h
  exact ⟨hn.symm,k,mate_involutive _ _ _ _ x⟩

theorem edge_shift (x y b : Grid d) : edge D (b+x) (b+y) = shift b ⁻¹' edge D x y := by
  ext ω
  simp only [edge,Set.mem_setOf_eq,Set.mem_preimage,nextMate_shift,ne_eq,add_right_inj]

theorem active_of_step {ω : Sample d} {x y : Grid d} {k : ℕ}
    (hn : x ≠ y) (he : nextMate D ω k x = y) : active D ω k x = true := by
  by_contra h
  exact hn ((mate_idle (scale_pos k) (ranking ω k) (active D ω k) (nominees ω k) x h).symm.trans he)

theorem edge_free {ω : Sample d} {x y : Grid d} (h : ω ∈ edge D x y) : free D ω x := by
  obtain ⟨hn,k,he⟩ := h
  exact (active_zero D ω x).mp (active_before D (Nat.zero_le k) (active_of_step D hn he))

theorem no_later_step {ω : Sample d} {x y z : Grid d} {k j : ℕ} (hn : x ≠ y) (hm : x ≠ z)
    (he : nextMate D ω k x = y) (hf : nextMate D ω j x = z) : j ≤ k := by
  by_contra! h
  have ha := active_before D (show k+1 ≤ j from h) (active_of_step D hm hf)
  exact hn (((active_step D ω k x).mp ha).2.symm.trans he)

theorem edge_unique {ω : Sample d} {x y z : Grid d} (h : ω ∈ edge D x y) (g : ω ∈ edge D x z) : y = z := by
  obtain ⟨hn,k,he⟩ := h
  obtain ⟨hm,j,hf⟩ := g
  have hk := le_antisymm (no_later_step D hn hm he hf) (no_later_step D hm hn hf he)
  subst j
  exact he.symm.trans hf

theorem edge_exists {ω : Sample d} {x : Grid d} {k : ℕ} (hf : free D ω x)
    (hk : active D ω k x ≠ true) : ∃ y, ω ∈ edge D x y := by
  by_contra! h
  apply hk
  clear hk
  induction k with
  | zero => exact (active_zero D ω x).mpr hf
  | succ k ih =>
    refine (active_step D ω k x).mpr ⟨ih,?_⟩
    by_contra hn
    exact h _ ⟨Ne.symm hn,k,rfl⟩

theorem perfect_off_tiles (hd : 0 < d) :
    ∀ᵐ ω ∂law d, ∀ x, free D ω x ↔ ∃! y, ω ∈ edge D x y := by
  filter_upwards [all_leave D hd] with ω hω
  intro x
  constructor
  · intro h
    obtain ⟨k,hk⟩ := hω x
    obtain ⟨y,hy⟩ := edge_exists D h hk
    exact ⟨y,hy,fun _ hz => edge_unique D hz hy⟩
  · rintro ⟨y,hy,_⟩
    exact edge_free D hy

#print axioms edge_meas
#print axioms edge_symm
#print axioms edge_shift
#print axioms active_of_step
#print axioms edge_free
#print axioms no_later_step
#print axioms edge_unique
#print axioms edge_exists
#print axioms perfect_off_tiles
end Paper1Tail.Pairing
end
