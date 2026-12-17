import Pilot.Paper1Tail.QuartetRadius

/-! The map evaluated at the stopping round realizes exactly the edge relation,
including on the null set of inputs where some vertices never match. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1Full.Conservation
open Paper1Full.AnchorDensity Paper1Full.RiskSummability Paper1Tail.Reserve
open Paper1Tail.Pivotal (scale scale_pos)
noncomputable section
namespace Paper1Tail.Pairing
variable {d : ℕ} (D : Finset (Grid d))

def resultAt (ω : Sample d) : ℕ → Grid d
  | 0 => 0
  | k+1 => nextMate D ω k 0

def result (ω : Sample d) := resultAt D ω (stopRound D ω)

theorem result_measurable : Measurable (result D) := by
  apply Pivotal.lookup_measurable (f:=resultAt D) _ (stopRound_measurable D)
  intro k
  cases k with
  | zero => exact measurable_const
  | succ k => exact (measurable_pi_apply 0).comp (nextMate_meas D k)

theorem edge_stop {ω : Sample d} {k : ℕ} {z : Grid d} (hn : (0 : Grid d) ≠ z)
    (he : nextMate D ω k 0 = z) : stopRound D ω = k+1 := by
  have hs : leftPool D (k+1) ω := fun ha => hn (((active_step D ω k 0).mp ha).2.symm.trans he)
  refine le_antisymm (stopRound_le D hs) (Nat.succ_le_of_lt ?_)
  by_contra! h
  exact stopRound_left D ⟨_,hs⟩ (active_before D h (active_of_step D hn he))

theorem result_edge (ω : Sample d) (z : Grid d) :
    ω ∈ edge D 0 z ↔ 0 ≠ z ∧ result D ω = z := by
  constructor
  · rintro ⟨hn,k,he⟩
    exact ⟨hn,by rw [result,edge_stop D hn he,resultAt,he]⟩
  · rintro ⟨hn,he⟩
    refine ⟨hn,?_⟩
    unfold result at he
    cases hk : stopRound D ω with
    | zero => rw [hk,resultAt] at he; exact (hn he).elim
    | succ k => rw [hk,resultAt] at he; exact ⟨k,he⟩

theorem result_local (hD : D ⊆ box d 1) {ω : Sample d} (hh : ∃ k, leftPool D k ω)
    (ω' : Sample d) (he : ∀ i ∈ box d (readRadius D ω), ω i = ω' i) :
    result D ω = result D ω' ∧ readRadius D ω = readRadius D ω' := by
  have hs := stop_certifies D hD hh ω' he
  refine ⟨?_,congrArg (fun k => (4:ℕ)*2^k) hs⟩
  rw [result,result,← hs]
  cases hk : stopRound D ω with
  | zero => rfl
  | succ k =>
    apply nextMate_local hD
    intro u hu
    rw [zero_add]
    apply he
    rw [readRadius,hk]
    exact hu

theorem result_certificate (hd : 0 < d) (hD : D ⊆ box d 1) :
    ∀ᵐ ω ∂law d, ∀ ω', (∀ i ∈ box d (readRadius D ω), ω i = ω' i) →
      result D ω = result D ω' ∧ readRadius D ω = readRadius D ω' := by
  filter_upwards [all_leave D hd] with ω hω
  exact result_local D hD (hω 0)

#print axioms result_measurable
#print axioms edge_stop
#print axioms result_edge
#print axioms result_local
#print axioms result_certificate
end Paper1Tail.Pairing
end
