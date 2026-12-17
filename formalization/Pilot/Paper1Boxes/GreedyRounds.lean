import Pilot.Paper1Boxes.CoreLabels

/-! Parallel greedy thinning on a finite symmetric neighbourhood. Each round
reads a new binary layer. A singleton priority in the neighbourhood guarantees
that its site is either selected or already covered by an earlier center. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1Full.Conservation
open scoped Classical
noncomputable section
namespace Paper1.Boxes.Greedy
set_option maxHeartbeats 1200000
variable {d : ℕ}

abbrev Tape (d : ℕ) := Grid d → ℕ → Bool

def offer (R : Finset (Grid d)) (w : Tape d) (n : ℕ) (x : Grid d) : Prop :=
  w x n = true ∧ ∀ z ∈ R, z ≠ 0 → w (x+z) n = false

def selected (R : Finset (Grid d)) (w : Tape d) : ℕ → Grid d → Prop
  | 0, _ => False
  | n+1, x => selected R w n x ∨
    (offer R w n x ∧ ∀ z ∈ R, ¬ selected R w n (x+z))

def centers (R : Finset (Grid d)) (w : Tape d) (x : Grid d) := ∃ n, selected R w n x

theorem mono (R : Finset (Grid d)) (w : Tape d) (x : Grid d) {m n : ℕ} (h : m ≤ n)
    (hx : selected R w m x) : selected R w n x := by
  induction h with
  | refl => exact hx
  | step _ ih => exact Or.inl ih

theorem separated_round {R : Finset (Grid d)} (hs : ∀ z ∈ R, -z ∈ R) (w : Tape d)
    (n : ℕ) (x y : Grid d) (hx : selected R w n x) (hy : selected R w n y)
    (hr : y-x ∈ R) : x = y := by
  induction n with
  | zero => exact False.elim hx
  | succ n ih =>
    rw [selected] at hx hy
    have hr' : x-y ∈ R := by simpa using hs _ hr
    rcases hx with hx | ⟨hx,hxc⟩ <;> rcases hy with hy | ⟨hy,hyc⟩
    · exact ih hx hy
    · exact False.elim (hyc _ hr' (by rw [show y+(x-y) = x by abel]; exact hx))
    · exact False.elim (hxc _ hr (by rw [show x+(y-x) = y by abel]; exact hy))
    · by_contra h
      have hh := hx.2 _ hr (sub_ne_zero.mpr (Ne.symm h))
      rw [show x+(y-x) = y by abel,hy.1] at hh
      contradiction

theorem separated {R : Finset (Grid d)} (hs : ∀ z ∈ R, -z ∈ R) (w : Tape d)
    {x y : Grid d} (hx : centers R w x) (hy : centers R w y) (hr : y-x ∈ R) : x = y := by
  obtain ⟨m,hm⟩ := hx
  obtain ⟨n,hn⟩ := hy
  exact separated_round hs w (max m n) x y (mono R w x (le_max_left _ _) hm)
    (mono R w y (le_max_right _ _) hn) hr

theorem covered {R : Finset (Grid d)} (h0 : 0 ∈ R) {w : Tape d} {n : ℕ} {x : Grid d}
    (hx : offer R w n x) : ∃ z ∈ R, selected R w (n+1) (x+z) := by
  by_cases h : ∀ z ∈ R, ¬ selected R w n (x+z)
  · exact ⟨0,h0,by rw [add_zero,selected]; exact Or.inr ⟨hx,h⟩⟩
  · push_neg at h
    obtain ⟨z,hz,hs⟩ := h
    exact ⟨z,hz,Or.inl hs⟩

theorem stationary (R : Finset (Grid d)) (w : Tape d) (u x : Grid d) :
    centers R (fun v => w (u+v)) x ↔ centers R w (u+x) := by
  have he (n : ℕ) (y : Grid d) : selected R (fun v => w (u+v)) n y ↔ selected R w n (u+y) := by
    induction n generalizing y with
    | zero => simp [selected]
    | succ n ih => simp only [selected,offer,ih,add_assoc]
  exact exists_congr fun n => he n x

def reads (R : Finset (Grid d)) : ℕ → Grid d → Finset (Grid d)
  | 0, _ => ∅
  | n+1, x => insert x (reads R n x ∪ R.biUnion fun z => insert (x+z) (reads R n (x+z)))

theorem decided (R : Finset (Grid d)) (w w' : Tape d) (n : ℕ) (x : Grid d)
    (h : ∀ y ∈ reads R n x, w y = w' y) : selected R w n x ↔ selected R w' n x := by
  induction n generalizing x with
  | zero => simp [selected]
  | succ n ih =>
    rw [reads] at h
    have hx := h x (mem_insert_self ..)
    have h1 (z : Grid d) (hz : z ∈ R) := h (x+z) (mem_insert_of_mem (mem_union.mpr
      (Or.inr (mem_biUnion.mpr ⟨z,hz,mem_insert_self ..⟩))))
    have h2 := ih x fun y hy => h y (mem_insert_of_mem (mem_union.mpr (Or.inl hy)))
    have h3 (z : Grid d) (hz : z ∈ R) := ih (x+z) fun y hy => h y (mem_insert_of_mem
      (mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨z,hz,mem_insert_of_mem hy⟩))))
    rw [selected,selected,h2]
    have ho : offer R w n x ↔ offer R w' n x := by
      rw [offer,offer,hx]
      exact and_congr_right fun _ => forall_congr' fun z => forall_congr' fun hz => by rw [h1 z hz]
    rw [ho]
    exact or_congr_right (and_congr_right fun _ =>
      forall_congr' fun z => forall_congr' fun hz => not_congr (h3 z hz))

theorem local_centers {R : Finset (Grid d)} (h0 : 0 ∈ R) (hs : ∀ z ∈ R, -z ∈ R)
    {w : Tape d} {n : ℕ} {x : Grid d} (hx : offer R w n x) :
    ∃ s : Finset (Grid d), ∀ w' : Tape d, (∀ y ∈ s, w y = w' y) →
      (centers R w x ↔ centers R w' x) := by
  obtain ⟨z,hz,hh⟩ := covered h0 hx
  refine ⟨reads R (n+1) (x+z),?_⟩
  intro w' he
  have h1 : centers R w (x+z) := ⟨_,hh⟩
  have h2 : centers R w' (x+z) := ⟨_,(decided R w w' _ _ he).mp hh⟩
  have hr : x+z-x ∈ R := by simpa using hz
  exact ⟨fun h => (separated hs w h h1 hr).symm ▸ h2,
    fun h => (separated hs w' h h2 hr).symm ▸ h1⟩

theorem offer_meas (R : Finset (Grid d)) (n : ℕ) (x : Grid d) :
    MeasurableSet {w : Tape d | offer R w n x} := by
  have hm (y : Grid d) (b : Bool) : MeasurableSet {w : Tape d | w y n = b} :=
    (show Measurable (fun w : Tape d => w y n) from
      (measurable_pi_apply n).comp (measurable_pi_apply y)) (measurableSet_singleton b)
  apply (hm x true).inter
  change MeasurableSet {w : Tape d | ∀ z ∈ R, z ≠ 0 → w (x+z) n = false}
  simp only [Set.setOf_forall]
  exact MeasurableSet.iInter fun z => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => hm _ _

theorem centers_meas (R : Finset (Grid d)) (x : Grid d) :
    MeasurableSet {w : Tape d | centers R w x} := by
  have hm (n : ℕ) (y : Grid d) : MeasurableSet {w : Tape d | selected R w n y} := by
    induction n generalizing y with
    | zero => simp [selected]
    | succ n ih =>
      simp only [selected,Set.setOf_or,Set.setOf_and,Set.setOf_forall]
      exact (ih y).union ((offer_meas R n y).inter (MeasurableSet.iInter fun z =>
        MeasurableSet.iInter fun _ => (ih _).compl))
  rw [show {w : Tape d | centers R w x} = ⋃ n, {w | selected R w n x} by ext; simp [centers]]
  exact MeasurableSet.iUnion fun n => hm n x

#print axioms Tape
#print axioms offer
#print axioms selected
#print axioms centers
#print axioms mono
#print axioms separated_round
#print axioms separated
#print axioms covered
#print axioms stationary
#print axioms reads
#print axioms decided
#print axioms local_centers
#print axioms offer_meas
#print axioms centers_meas
end Paper1.Boxes.Greedy
end
