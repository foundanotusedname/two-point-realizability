import Pilot.Paper1Closure.EuclideanBall
import Mathlib.Algebra.Order.Group.PiLex
import Mathlib.Data.Prod.Lex

/-! Translation-equivariant nearest centers, ordered by squared Euclidean
distance and then by the lexicographic order of their displacement. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1.Boxes.Greedy
open scoped Classical
noncomputable section
namespace Paper1.Closure.Voronoi
variable {d r : ℕ}

def key (z : Grid d) : ℤ ×ₗ Lex (Grid d) := toLex (energy z,toLex z)

theorem key_le (z t : Grid d) : key z ≤ key t ↔
    energy z < energy t ∨ energy z = energy t ∧ toLex z ≤ toLex t :=
  Prod.Lex.toLex_le_toLex

theorem key_injective : Function.Injective (key (d:=d)) := by
  intro z t h
  exact congrArg (fun a : ℤ ×ₗ Lex (Grid d) => ofLex (ofLex a).2) h

def closest (A : Finset (Grid d)) : Grid d :=
  if h : A.Nonempty then (exists_min_image A key h).choose else 0

theorem closest_spec {A : Finset (Grid d)} (h : A.Nonempty) :
    closest A ∈ A ∧ ∀ z ∈ A, key (closest A) ≤ key z := by
  rw [closest,dif_pos h]
  exact (exists_min_image A key h).choose_spec

def available (r : ℕ) (w : Tape d) (x : Grid d) :=
  (ball d r).filter fun z => centers (ball d r) w (x+z)

def cellOwner (r : ℕ) (w : Tape d) (x : Grid d) := x + closest (available r w x)

theorem cell_shift (r : ℕ) (w : Tape d) (u x : Grid d) :
    u + cellOwner r (fun z => w (u+z)) x = cellOwner r w (u+x) := by
  simp only [cellOwner,available,stationary,add_assoc]

theorem cell_member {w : Tape d} {x : Grid d} (h : (available r w x).Nonempty) :
    centers (ball d r) w (cellOwner r w x) ∧ cellOwner r w x - x ∈ ball d r := by
  obtain ⟨ha,hc⟩ := mem_filter.mp (closest_spec h).1
  exact ⟨hc,by simpa [cellOwner] using ha⟩

theorem cell_comparison {w : Tape d} {x b : Grid d} (h : (available r w x).Nonempty)
    (hb : centers (ball d r) w b) : key (cellOwner r w x - x) ≤ key (b-x) := by
  by_cases hn : b-x ∈ ball d r
  · have he : b-x ∈ available r w x := mem_filter.mpr ⟨hn,by simpa using hb⟩
    simpa [cellOwner] using (closest_spec h).2 _ he
  · rw [key_le]
    exact Or.inl (((in_ball _).mp (cell_member h).2).trans_lt (lt_of_not_ge (mt (in_ball _).mpr hn)))

theorem cell_inner {w : Tape d} {x b : Grid d} (hc : centers (ball d r) w b)
    (hx : 4*energy (x-b) ≤ (r:ℤ)^2) : cellOwner r w x = b := by
  have hb : 4*energy (b-x) ≤ (r:ℤ)^2 := by rw [← neg_sub x b,energy_neg]; exact hx
  have hm : b-x ∈ ball d r := (in_ball _).mpr (by linarith [energy_nonneg (b-x)])
  have h : (available r w x).Nonempty := ⟨b-x,mem_filter.mpr ⟨hm,by simpa using hc⟩⟩
  have he := (key_le _ _).mp (cell_comparison h hc)
  have hq : energy (cellOwner r w x - x) ≤ energy (b-x) := he.elim LT.lt.le (fun e => e.1.le)
  apply separated (fun _ => ball_neg) w (cell_member h).1 hc
  rw [show b-cellOwner r w x = (b-x) - (cellOwner r w x - x) by abel]
  exact two_inside hb (by linarith)

theorem cell_local (d r : ℕ) : ∀ᵐ w ∂tapeLaw d, ∀ x, (available r w x).Nonempty ∧
    ∃ s : Finset (Grid d), ∀ w' : Tape d, (∀ y ∈ s, w y = w' y) →
      cellOwner r w x = cellOwner r w' x := by
  filter_upwards [maximal_finitary (ball_zero d r) (fun _ => ball_neg)] with w hw
  choose s hs using hw.2.2
  intro x
  obtain ⟨z,hz,hc⟩ := hw.2.1 x
  refine ⟨⟨z,mem_filter.mpr ⟨hz,hc⟩⟩,(ball d r).biUnion fun t => s (x+t),?_⟩
  intro w' h
  have he : available r w x = available r w' x := by
    apply filter_congr
    intro t ht
    exact hs (x+t) w' (fun y hy => h y (mem_biUnion.mpr ⟨t,ht,hy⟩))
  rw [cellOwner,cellOwner,he]

theorem cell_meas (r : ℕ) (x : Grid d) : Measurable (fun w : Tape d => cellOwner r w x) := by
  let I := ball d r
  let obs (w : Tape d) (z : I) := decide (centers I w (x+z.val))
  have hm : Measurable obs := by
    apply measurable_pi_lambda
    intro z
    have he : (fun w : Tape d => obs w z) = fun w => if centers I w (x+z.val) then true else false := by
      funext w
      unfold obs
      split <;> simp_all
    rw [he]
    exact Measurable.ite (centers_meas I (x+z.val)) measurable_const measurable_const
  let F (t : I → Bool) := x + closest ((I.attach.filter fun z => t z = true).image Subtype.val)
  have he : (fun w : Tape d => cellOwner r w x) = F ∘ obs := by
    funext w
    apply congrArg (x + ·)
    apply congrArg closest
    ext z
    simp [available,F,obs,I,and_comm]
  rw [he]
  exact (measurable_of_countable F).comp hm

#print axioms key
#print axioms key_le
#print axioms key_injective
#print axioms closest
#print axioms closest_spec
#print axioms available
#print axioms cellOwner
#print axioms cell_shift
#print axioms cell_member
#print axioms cell_comparison
#print axioms cell_inner
#print axioms cell_local
#print axioms cell_meas
end Paper1.Closure.Voronoi
end
