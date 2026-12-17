import Pilot.Paper1Tail.QuartetSelect

/-! Read the unique incident request at a reserved start. This is a total
measurable function, also on completions of measure zero. -/
open MeasureTheory Paper1Full.Resampling Paper1Tail.QuartetMesh
open scoped Classical
noncomputable section
namespace Paper1Tail.Request
scoped instance ticketSpace (d : ℕ) : MeasurableSpace (Option (Ticket d)) := ⊤
scoped instance ticketSingleton (d : ℕ) : MeasurableSingletonClass (Option (Ticket d)) := ⟨fun _ => trivial⟩

variable {K d : ℕ} {L A : ℝ} {e : Grid d} {P : Grid d → ℝ} {x : Grid d} {ω : Fields d}

def ticketAt (K : ℕ) (A L : ℝ) (e : Grid d) (P : Grid d → ℝ) (ω : Fields d) (x : Grid d) :
    Option (Ticket d) :=
  if h : ∃ t : Ticket d, x ∈ footprint t ∧ ω ∈ chosen K A L e P t then some h.choose else none

theorem ticket_none : ticketAt K A L e P ω x = none ↔ ω ∉ usedAt K A L e P x := by
  simp only [ticketAt,usedAt,Set.mem_setOf_eq]
  split <;> simp_all

theorem ticket_some (hd : 0 < d) (hl : 200000 ≤ L) (he : ‖e‖ ≤ 1)
    (hp : ∀ h, P h ≠ 0 → L ≤ ‖h‖) (t : Ticket d) :
    ticketAt K A L e P ω x = some t ↔ x ∈ footprint t ∧ ω ∈ chosen K A L e P t := by
  unfold ticketAt
  split
  next h =>
    rw [Option.some.injEq]
    constructor
    · intro ht
      rw [← ht]
      exact h.choose_spec
    · intro ht
      exact packing hd hl he hp h.choose_spec.2 ht.2 h.choose_spec.1 ht.1
  next h => exact ⟨(fun ht => by cases ht),fun ht => (h ⟨t,ht⟩).elim⟩

theorem ticket_meas (hd : 0 < d) (hl : 200000 ≤ L) (he : ‖e‖ ≤ 1)
    (hp : ∀ h, P h ≠ 0 → L ≤ ‖h‖) (K : ℕ) (A : ℝ) (x : Grid d) :
    Measurable (fun ω => ticketAt K A L e P ω x) := by
  apply measurable_to_countable'
  intro u
  change MeasurableSet {ω | ticketAt K A L e P ω x = u}
  cases u with
  | none => simp only [ticket_none]; exact (usedAt_meas K A L e P x).compl
  | some t =>
    simp only [ticket_some hd hl he hp]
    by_cases h : x ∈ footprint t
    · simp only [h,true_and]; exact chosen_meas _ _ _ _ _ _
    · simp [h]

theorem ticket_shift (hd : 0 < d) (hl : 200000 ≤ L) (he : ‖e‖ ≤ 1)
    (hp : ∀ h, P h ≠ 0 → L ≤ ‖h‖) (K : ℕ) (A : ℝ) (x b : Grid d) (ω : Fields d) :
    ticketAt K A L e P ω (b+x) = (ticketAt K A L e P (move b ω) x).map (slide b) := by
  have hl' : 0 ≤ L := by linarith
  cases hh : ticketAt K A L e P (move b ω) x with
  | none =>
    change ticketAt K A L e P ω (b+x) = none
    rw [ticket_none,usedAt_shift hl']
    exact ticket_none.mp hh
  | some t =>
    obtain ⟨hx,ht⟩ := (ticket_some hd hl he hp t).mp hh
    change ticketAt K A L e P ω (b+x) = some (slide b t)
    rw [ticket_some hd hl he hp,chosen_shift hl']
    exact ⟨(footprint_shift b t x).mpr hx,ht⟩

#print axioms ticket_none
#print axioms ticket_some
#print axioms ticket_meas
#print axioms ticket_shift
end Paper1Tail.Request
end
