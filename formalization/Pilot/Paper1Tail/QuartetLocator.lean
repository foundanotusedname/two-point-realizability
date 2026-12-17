import Pilot.Paper1Tail.QuartetSquare
import Pilot.Paper1Tail.QuartetShift
import Pilot.Paper1Tail.QuartetActive

/-! A total, measurable and covariant site locator. Uncovered sites carry none. -/
open Finset MeasureTheory Paper1Full.Resampling Paper1Full.Conservation Paper1Full.RiskSummability
open Paper1Tail.Pairing Paper1Tail.Reserve Paper1Tail.Request
open scoped Classical
noncomputable section
namespace Paper1Tail.Square
scoped instance cellSpace : MeasurableSpace (Option (Bool × Bool)) := ⊤
scoped instance cellSingleton : MeasurableSingletonClass (Option (Bool × Bool)) := ⟨fun _ => trivial⟩

variable {d : ℕ} {i j : Fin d} {x : Grid d} {ω : Sample d}

def locate (i j : Fin d) (ω : Sample d) (x : Grid d) : Option (Bool × Bool) :=
  if h : ∃ p, ω ∈ reserved (x-offset i j p) then some h.choose else none

theorem locate_some (hij : i ≠ j) (p : Bool × Bool) :
    locate i j ω x = some p ↔ ω ∈ reserved (x-offset i j p) := by
  unfold locate
  split
  next h =>
    rw [Option.some.injEq]
    exact ⟨fun he => he ▸ h.choose_spec,fun hp => tile_index hij h.choose_spec hp⟩
  next h => exact ⟨(fun he => by cases he),fun hp => (h ⟨p,hp⟩).elim⟩

theorem locate_none (i j : Fin d) (ω : Sample d) (x : Grid d) :
    locate i j ω x = none ↔ free (tiles i j) ω x := by
  have he : free (tiles i j) ω x ↔ ¬∃ p, ω ∈ reserved (x-offset i j p) := by
    constructor
    · rintro hf ⟨p,hp⟩
      exact hf _ (tiles_mem.mpr ⟨p,rfl⟩) hp
    · intro hn u hu hu'
      obtain ⟨p,rfl⟩ := tiles_mem.mp hu
      exact hn ⟨p,hu'⟩
  rw [he,locate]
  split <;> simp_all

theorem locate_ext (hij : i ≠ j) {ω' : Sample d} {y : Grid d}
    (h : ∀ p, ω ∈ reserved (x-offset i j p) ↔ ω' ∈ reserved (y-offset i j p)) :
    locate i j ω x = locate i j ω' y := by
  simp only [← locate_some hij] at h
  cases ha : locate i j ω x with
  | some p => exact ((h p).mp ha).symm
  | none =>
    cases hb : locate i j ω' y with
    | none => rfl
    | some p => have hf := (h p).mpr hb; rw [ha] at hf; cases hf

theorem locate_shift (hij : i ≠ j) (ω : Sample d) (x b : Grid d) :
    locate i j ω (b+x) = locate i j (shift b ω) x := by
  apply locate_ext hij
  intro p
  rw [add_sub_assoc]
  exact start_shift _ b 3 (seed ω)

theorem locate_meas (hij : i ≠ j) (x : Grid d) : Measurable (fun ω => locate i j ω x) := by
  apply measurable_to_countable'
  intro a
  change MeasurableSet {ω | locate i j ω x = a}
  cases a with
  | some p => simp only [locate_some hij]; exact reserved_meas _
  | none =>
    have hh : {ω | locate i j ω x = none} = (⋃ p, reserved (x-offset i j p))ᶜ := by
      ext ω
      simp only [Set.mem_setOf_eq,Set.mem_compl_iff,Set.mem_iUnion,← locate_some hij]
      cases locate i j ω x <;> simp
    rw [hh]
    exact (MeasurableSet.iUnion fun _ => reserved_meas _).compl

#print axioms locate_some
#print axioms locate_none
#print axioms locate_ext
#print axioms locate_shift
#print axioms locate_meas
end Paper1Tail.Square
end
