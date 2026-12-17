import Pilot.Paper1Tail.QuartetLongMembers
import Pilot.Paper1Tail.QuartetMembership

/-! Keys coincide precisely on a translated copy of the indicated shape.
Every reserved group is balanced, and has at most four sites. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1Tail.Request Paper1Tail.QuartetSwitch Paper1Tail.Pairing
noncomputable section
namespace Paper1Tail.Square
set_option maxHeartbeats 1700000
variable {d K : ℕ} {i j : Fin d} {x z : Grid d} {ω : Fields d} {A L : ℝ} {P : Grid d → ℝ} {g : Kind d}
variable (hd : 0 < d) (hij : i ≠ j) (hl : 200000 ≤ L) (hp : ∀ h, P h ≠ 0 → L ≤ ‖h‖)
include hd hij hl hp

theorem all_members (hg : ω ∈ root i j K A L P g z) {u : Grid d} (hu : u ∈ sites i j g) :
    ¬free (tiles i j) ω.1.1 (z+u) ∧ allocation i j K A L P ω (z+u) = (z,charge g u) := by
  rcases g with (_|_)|v
  · exact horizontal_members hij hg hu
  · exact vertical_members hd hij hl hp hg hu
  · exact long_members hd hij hl hp hg hu

theorem key_class (hg : ω ∈ root i j K A L P g z) (u : Grid d) :
    (allocation i j K A L P ω (z+u)).1 = z ↔ u ∈ sites i j g := by
  constructor
  · intro he
    have hf : ¬free (tiles i j) ω.1.1 (z+u) := by
      rw [← allocation_covered hd hij hl hp K A,he]
      exact root_covered hd hij hl hp hg
    obtain ⟨f,hf',hu⟩ := group_membership (K:=K) (A:=A) hd hij hl hp hf
    rw [he] at hf' hu
    rw [root_unique hd hij hl hp hf' hg,add_sub_cancel_left] at hu
    exact hu
  · intro hu
    exact congrArg Prod.fst (all_members hd hij hl hp hg hu).2

theorem reserved_balance (K : ℕ) (A : ℝ) (hf : ¬free (tiles i j) ω.1.1 x) :
    ∃ S : Finset (Grid d), (∀ y, y ∈ S ↔ (allocation i j K A L P ω x).1 = (allocation i j K A L P ω y).1) ∧
      S.card ≤ 4 ∧ ∑ y ∈ S, (allocation i j K A L P ω y).2 = 0 := by
  obtain ⟨g,hg⟩ := root_exists (K:=K) (A:=A) hd hij hl hp hf
  let a := (allocation i j K A L P ω x).1
  have hi : Function.Injective (a+·) := add_right_injective a
  obtain ⟨hc,hb⟩ := sites_balanced hl hp hg
  refine ⟨(sites i j g).image (a+·),?_,?_,?_⟩
  · intro y
    rw [mem_image]
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ((key_class hd hij hl hp hg u).mpr hu).symm
    · intro hy
      refine ⟨y-a,(key_class hd hij hl hp hg _).mp ?_,add_sub_cancel _ _⟩
      change (allocation i j K A L P ω (a+(y-a))).1 = a
      rw [add_sub_cancel]
      exact hy.symm
  · rw [card_image_of_injective _ hi]
    exact hc
  · rw [sum_image hi.injOn]
    exact (sum_congr rfl fun u hu => congrArg Prod.snd (all_members hd hij hl hp hg hu).2).trans hb

#print axioms all_members
#print axioms key_class
#print axioms reserved_balance
end Paper1Tail.Square
end
