import Pilot.Paper1Boxes.CellShift
import Pilot.Paper1Boxes.FiniteRead

/-! The entire allocation procedure is a measurable finitary factor of the
center decisions and the initial flow. No choice is made on an infinite list
of transfer amounts. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1.Boxes.Greedy Paper1.Boxes.Transfer
open scoped Classical
noncomputable section
namespace Paper1.Boxes.Balance
set_option maxHeartbeats 1500000
variable {d q r : ℕ} {A : Type} [MeasurableSpace A] {μ : Measure (Grid d → A)}
  {W : (Grid d → A) → Tape d} {F : (Grid d → A) → Flow d q}
  (hc : ∀ x, Readable μ (fun w => decide (centers (square d r) (W w) x)))
  (hf : ∀ x y, Readable μ (fun w => F w x y))

include hc in
theorem read_owner (x : Grid d) : Readable μ (fun w => owner r (W w) x) := by
  have hm : Readable μ (fun w => options r (W w) x) :=
    Readable.filt (square d r) (fun z w => centers (square d r) (W w) (x+z)) (fun z _ => hc _)
  exact hm.map (fun s => x + nearest s)

include hc in
theorem read_cell (b : Grid d) : Readable μ (fun w => cell r (W w) b) := by
  refine Readable.combine (ball b (square d r)) (fun x w => owner r (W w) x) (fun x _ => read_owner hc x) _ ?_
  intro w v he
  unfold cell
  apply filter_congr
  intro x hx
  have hh : owner r (W w) x = owner r (W v) x := he x hx
  rw [hh]

include hc in
theorem read_nbr (b : Grid d) : Readable μ (fun w => nbr r (W w) b) := by
  have hm : Readable μ (fun w => nearby r (W w) b) :=
    Readable.filt (ball b (square d (2*r+1))) (fun c w => centers (square d r) (W w) c)
      (fun c _ => hc c)
  exact hm.map (fun N => N.erase b)

variable [NeZero q]
include hc hf

theorem read_amount (b c : Grid d) : Readable μ (fun w => amount r (W w) (F w) b c) := by
  have hm : Readable μ (fun w => between r (W w) (F w) b c) := by
    apply (read_cell hc b).bind (fun S w => ∑ x ∈ S, ∑ y ∈ cell r (W w) c, F w x y)
    intro S
    apply (read_cell hc c).bind (fun T w => ∑ x ∈ S, ∑ y ∈ T, F w x y)
    intro T
    exact Readable.sum S (fun x w => ∑ y ∈ T, F w x y) (fun x _ =>
      Readable.sum T (fun y w => F w x y) (fun y _ => hf x y))
  exact hm.map ZMod.val

theorem read_sent (b c : Grid d) : Readable μ (fun w => sent r (W w) (F w) b c) := by
  let H (N C : Finset (Grid d)) (w : Grid d → A) :=
    (table N C (fun z => if z ∈ N then amount r (W w) (F w) b (b+z) else 0) (c-b)).image (b+·)
  apply ((read_nbr hc b).map (relSet b)).bind (fun N w => H N (relSet b (cell r (W w) b)) w)
  intro N
  apply ((read_cell hc b).map (relSet b)).bind (H N)
  intro C
  apply Readable.combine N (fun z w => amount r (W w) (F w) b (b+z))
    (fun z _ => read_amount hc hf b (b+z))
  intro w w' he
  unfold H
  have hm : (fun z => if z ∈ N then amount r (W w) (F w) b (b+z) else 0) =
      (fun z => if z ∈ N then amount r (W w') (F w') b (b+z) else 0) := by
    funext z
    by_cases hz : z ∈ N
    · simp only [if_pos hz,he z hz]
    · simp only [if_neg hz]
  rw [hm]

theorem read_regroup (b : Grid d) : Readable μ (fun w => regroup r (W w) (F w) b) := by
  apply (read_nbr hc b).bind (fun N w => (cell r (W w) b \ N.biUnion (sent r (W w) (F w) b)) ∪
    N.biUnion (fun c => sent r (W w) (F w) c b))
  intro N
  have ho := Readable.union N (fun c w => sent r (W w) (F w) b c) (fun c _ => read_sent hc hf b c)
  have hi := Readable.union N (fun c w => sent r (W w) (F w) c b) (fun c _ => read_sent hc hf c b)
  apply ho.bind (fun S w => (cell r (W w) b \ S) ∪ N.biUnion (fun c => sent r (W w) (F w) c b))
  intro S
  apply hi.bind (fun T w => (cell r (W w) b \ S) ∪ T)
  intro T
  exact (read_cell hc b).map (fun C => (C \ S) ∪ T)

theorem read_target (x : Grid d) : Readable μ (fun w => target r (W w) (F w) x) := by
  let s := square d (3*r+1)
  have hm : Readable μ (fun w => s.filter fun z => claims r (W w) (F w) x (x+z)) := by
    apply Readable.filt s (fun z w => claims r (W w) (F w) x (x+z))
    intro z _
    have he : (fun w => decide (claims r (W w) (F w) x (x+z))) =
        fun w => decide (centers (square d r) (W w) (x+z)) &&
          decide (x ∈ regroup r (W w) (F w) (x+z)) := by
      funext w
      simp [claims]
    rw [he]
    exact (hc (x+z)).bind (fun v w => v && decide (x ∈ regroup r (W w) (F w) (x+z)))
      (fun v => (read_regroup hc hf (x+z)).map (fun S => v && decide (x ∈ S)))
  exact hm.map (fun S => x + nearest S)

theorem read_old (x : Grid d) : Readable μ (fun w => old r (W w) (F w) x) := by
  apply (read_target hc hf x).bind (fun b w =>
    (chunks q (relSet b (regroup r (W w) (F w) b)) (x-b)).image (fun z => z-(x-b)))
  intro b
  exact (read_regroup hc hf b).map (fun S => (chunks q (relSet b S) (x-b)).image (fun z => z-(x-b)))

#print axioms read_owner
#print axioms read_cell
#print axioms read_nbr
#print axioms read_amount
#print axioms read_sent
#print axioms read_regroup
#print axioms read_target
#print axioms read_old
end Paper1.Boxes.Balance
end
