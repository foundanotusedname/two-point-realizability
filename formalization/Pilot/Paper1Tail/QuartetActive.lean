import Pilot.Paper1Tail.QuartetLabel
import Pilot.Paper1Tail.QuartetMeasurable

/-! Active means outside the reserved tiles and still unmatched. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1Full.Conservation
open Paper1Full.AnchorDensity Paper1Full.RiskSummability Paper1Tail.Reserve
open Paper1Tail.Pivotal (scale scale_pos)
open scoped Classical
noncomputable section
namespace Paper1Tail.Pairing
variable {d : ℕ} (D : Finset (Grid d))

def free (ω : Sample d) (x : Grid d) : Prop := ∀ u ∈ D, seed ω ∉ start (x-u) 3

def active (ω : Sample d) : ℕ → Grid d → Bool
  | 0 => fun x => decide (free D ω x)
  | k+1 => fun x => decide (active ω k x = true ∧
      mate (scale_pos k) (ranking ω k) (active ω k) (nominees ω k) x = x)

def nextMate (ω : Sample d) (k : ℕ) := mate (scale_pos k) (ranking ω k) (active D ω k) (nominees ω k)

theorem active_zero (ω : Sample d) (x : Grid d) : active D ω 0 x = true ↔ free D ω x := by
  simp [active]

theorem active_step (ω : Sample d) (k : ℕ) (x : Grid d) : active D ω (k+1) x = true ↔
    active D ω k x = true ∧ nextMate D ω k x = x := by
  simp only [active,decide_eq_true_eq,nextMate]

theorem active_before {ω : Sample d} {n k : ℕ} {x : Grid d} (hn : n ≤ k) (ha : active D ω k x = true) :
    active D ω n x = true := by
  induction k, hn using Nat.le_induction with
  | base => exact ha
  | succ k _ ih => exact ih ((active_step D ω k x).mp ha).1

theorem active_shift (ω : Sample d) (k : ℕ) (x b : Grid d) :
    active D ω k (b+x) = active D (shift b ω) k x := by
  induction k generalizing x with
  | zero =>
    have he : free D ω (b+x) ↔ free D (shift b ω) x := by
      unfold free
      simp only [add_sub_assoc,start_shift]
      rfl
    simp only [active,he]
  | succ k ih =>
    have ha : shift b (active D ω k) = active D (shift b ω) k := funext ih
    simp only [active,ih,mate_shift,ha,add_right_inj]
    rfl

theorem nextMate_shift (ω : Sample d) (k : ℕ) (x b : Grid d) :
    nextMate D ω k (b+x) = b + nextMate D (shift b ω) k x := by
  have ha : shift b (active D ω k) = active D (shift b ω) k := funext fun y => active_shift D ω k y b
  rw [nextMate,mate_shift,ha]
  rfl

theorem bool_meas {Ω : Type} [MeasurableSpace Ω] {f : Ω → Bool} (h : MeasurableSet {ω | f ω = true}) :
    Measurable f := by
  apply measurable_to_countable'
  rintro (_|_)
  · simpa [Set.preimage,Set.compl_setOf] using h.compl
  · exact h

theorem active_meas (k : ℕ) : Measurable (fun ω : Sample d => active D ω k) := by
  induction k with
  | zero =>
    apply measurable_pi_lambda
    intro x
    apply bool_meas
    simp only [active_zero,free,Set.setOf_forall]
    exact MeasurableSet.iInter fun u => MeasurableSet.iInter fun _ =>
      (seed_meas (start_meas (x-u) 3)).compl
  | succ k ih =>
    have hm := mate_measurable (scale_pos k) (ranking_law d k).measurable ih (nominees_meas k)
    apply measurable_pi_lambda
    intro x
    apply bool_meas
    simp only [active_step]
    exact (((measurable_pi_apply x).comp ih) (measurableSet_singleton true)).inter
      (((measurable_pi_apply x).comp hm) (measurableSet_singleton x))

theorem nextMate_meas (k : ℕ) : Measurable (fun ω : Sample d => nextMate D ω k) :=
  mate_measurable (scale_pos k) (ranking_law d k).measurable (active_meas D k) (nominees_meas k)

#print axioms active_zero
#print axioms active_step
#print axioms active_before
#print axioms active_shift
#print axioms nextMate_shift
#print axioms bool_meas
#print axioms active_meas
#print axioms nextMate_meas
end Paper1Tail.Pairing
end
