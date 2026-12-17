import Pilot.Paper1Boxes.ShellGeometry

/-! Paper 1. Take the union of exactly those old classes that meet the central
cube. Remove its core and regroup all remaining points, including protrusions. -/
open Finset Paper1Full.Resampling Paper1Full.Conservation
open scoped Classical
noncomputable section
namespace Paper1.Boxes.ShellGroups
set_option maxHeartbeats 1200000
variable {X : Type} {d k q D : ℕ}

def FullGroups (q D : ℕ) (g : Grid d → Finset (Grid d)) : Prop :=
  ∀ x, x ∈ g x ∧ (g x).card = q ∧ ∀ y ∈ g x, g y = g x ∧ y-x ∈ box d D

theorem dvd_closed (g : X → Finset X)
    (hg : ∀ x, x ∈ g x ∧ (g x).card = q ∧ ∀ y ∈ g x, g y = g x)
    (A : Finset X) (hc : ∀ x ∈ A, g x ⊆ A) : q ∣ A.card := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases ha : A.Nonempty
    · obtain ⟨x,hx⟩ := ha
      have hs := hc x hx
      have ht : A \ g x ⊂ A := (ssubset_iff_of_subset sdiff_subset).mpr
        ⟨x,hx,fun h => (mem_sdiff.mp h).2 (hg x).1⟩
      have hm : q ∣ (A \ g x).card := by
        apply ih _ ht
        intro y hy z hz
        obtain ⟨hya,hyx⟩ := mem_sdiff.mp hy
        refine mem_sdiff.mpr ⟨hc y hya hz,?_⟩
        intro hzx
        have he := ((hg y).2.2 z hz).symm.trans ((hg x).2.2 z hzx)
        exact hyx (he ▸ (hg y).1)
      rw [← card_sdiff_add_card_eq_card hs]
      exact dvd_add hm (by rw [(hg x).2.1])
    · rw [not_nonempty_iff_eq_empty.mp ha, card_empty]
      exact dvd_zero _

def cube (d b l : ℕ) : Finset (Grid d) :=
  univ.image fun u : Site d l => fun i => (b:ℤ)+(u i).val

theorem cube_card (d b l : ℕ) : (cube d b l).card = l^d := by
  unfold cube
  rw [card_image_of_injective]
  · simp [Site,Fintype.card_fun]
  · intro u v h
    funext i
    apply Fin.ext
    have := congrFun h i
    simp only [add_right_inj, Nat.cast_inj] at this
    exact this

theorem cube_mem {b l : ℕ} (x : Grid d) : x ∈ cube d b l ↔
    ∀ i, (b:ℤ) ≤ x i ∧ x i < (b:ℤ)+l := by
  constructor
  · intro hx
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    intro i
    have hi := (u i).isLt
    dsimp only
    omega
  · intro hx
    let u : Site d l := fun i => ⟨(x i-b).toNat,by have := hx i; omega⟩
    refine mem_image.mpr ⟨u,mem_univ _,?_⟩
    funext i
    have := hx i
    simp only [u]
    omega

def middle (d q k : ℕ) := cube d 0 ((k+2)*q)
def core (d q k : ℕ) := cube d q (k*q)

theorem middle_mem (x : Grid d) : x ∈ middle d q k ↔ central q k x := by
  simp [middle,cube_mem,central]

theorem core_compl (x : Grid d) : x ∉ core d q k ↔ external q k x := by
  simp only [core,cube_mem,external, Nat.cast_mul, add_mul, one_mul,add_comm (q:ℤ)]
  simp only [not_forall,not_and_or,not_le,not_lt]

theorem core_middle : core d q k ⊆ middle d q k := by
  intro x hx
  rw [middle_mem]
  intro i
  have hi := (cube_mem _).mp hx i
  push_cast at hi
  rw [add_mul]
  omega

def touched (q k : ℕ) (g : Grid d → Finset (Grid d)) : Finset (Grid d) :=
  (middle d q k).biUnion g

def shell (q k : ℕ) (g : Grid d → Finset (Grid d)) : Finset (Grid d) :=
  touched q k g \ core d q k

theorem middle_touched {g : Grid d → Finset (Grid d)} (hg : FullGroups q D g) :
    middle d q k ⊆ touched q k g := fun x hx => mem_biUnion.mpr ⟨x,hx,(hg x).1⟩

theorem touched_closed {g : Grid d → Finset (Grid d)} (hg : FullGroups q D g) :
    ∀ x ∈ touched q k g, g x ⊆ touched q k g := by
  intro x hx y hy
  obtain ⟨a,ha,hax⟩ := mem_biUnion.mp hx
  rw [((hg a).2.2 x hax).1] at hy
  exact mem_biUnion.mpr ⟨a,ha,hy⟩

theorem touched_enlarged {g : Grid d → Finset (Grid d)} (hg : FullGroups q D g)
    {x : Grid d} (hx : x ∈ touched q k g) : enlarged q k D x := by
  obtain ⟨a,ha,hax⟩ := mem_biUnion.mp hx
  intro i
  have hb := (middle_mem a).mp ha i
  have hd := (box_mem _).mp ((hg a).2.2 x hax).2 i
  simp only [Pi.sub_apply] at hd
  omega

theorem shell_dvd (hd : 2 ≤ d) {g : Grid d → Finset (Grid d)} (hg : FullGroups q D g) :
    q ∣ (shell q k g).card := by
  rw [shell,card_sdiff (Subset.trans core_middle (middle_touched hg))]
  apply Nat.dvd_sub
  · exact dvd_closed g (fun x => ⟨(hg x).1,(hg x).2.1,fun y hy => ((hg x).2.2 y hy).1⟩)
      _ (touched_closed hg)
  · rw [core,cube_card]
    exact dvd_pow (dvd_mul_left _ _) (by omega)

theorem regroup (hd : 2 ≤ d) (hq : 0 < q) (k : ℕ) {g : Grid d → Finset (Grid d)}
    (hg : FullGroups q D g) : Grouped q (fun x y => y-x ∈ box d (2*q-1+2*D)) (shell q k g) := by
  apply shell_partition (k:=k) hd hq
  · exact fun x hx he => mem_sdiff.mpr ⟨middle_touched hg ((middle_mem _).mpr hx),
      (core_compl _).mpr he⟩
  · intro x hx
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hx
    exact ⟨touched_enlarged hg ha,(core_compl _).mp hb⟩
  · exact shell_dvd hd hg

#print axioms FullGroups
#print axioms dvd_closed
#print axioms cube
#print axioms cube_card
#print axioms cube_mem
#print axioms middle
#print axioms core
#print axioms middle_mem
#print axioms core_compl
#print axioms core_middle
#print axioms touched
#print axioms shell
#print axioms middle_touched
#print axioms touched_closed
#print axioms touched_enlarged
#print axioms shell_dvd
#print axioms regroup
end Paper1.Boxes.ShellGroups
end
