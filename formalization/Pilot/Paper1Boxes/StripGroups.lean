import Pilot.Paper1Boxes.ShellPatch

/-! A concrete deterministic witness for the full-lattice partition and the
shell algorithm at every q. The strip origin is fixed, so this witness is
used only for nonemptiness, independently of the equivariant construction. -/
open Finset Paper1Full.Resampling Paper1Full.Conservation
open scoped Classical
noncomputable section
namespace Paper1.Boxes.ShellGroups
set_option maxHeartbeats 1000000
variable {d q m : ℕ}

def stripIndex (m : ℕ) (i j : Fin d) (x : Grid d) : ℤ := x i % m + (m:ℤ)*x j

def stripPoint (q m : ℕ) (i j : Fin d) (x : Grid d) (a : Fin q) : Grid d :=
  let z := stripIndex m i j x - stripIndex m i j x % q + a.val
  fun l => if l = i then x i - x i % m + z % m else if l = j then z / m else x l

def stripGroup (q m : ℕ) (i j : Fin d) (x : Grid d) := univ.image (stripPoint q m i j x)

theorem mod_replace (x z : ℤ) (m : ℕ) : (x - x%m + z%m) % m = z%m := by
  rw [Int.add_emod,Int.sub_emod,Int.emod_emod,sub_self,Int.zero_emod,zero_add]
  simp

theorem stripIndex_point (m : ℕ) {i j : Fin d} (hij : i ≠ j) (x : Grid d) (a : Fin q) :
    stripIndex m i j (stripPoint q m i j x a) =
      stripIndex m i j x - stripIndex m i j x % q + a.val := by
  unfold stripIndex stripPoint
  simp only [if_true,if_neg hij.symm,mod_replace]
  exact Int.emod_add_ediv _ _

theorem stripPoint_self (hq : 0 < q) (i j : Fin d) (m : ℕ) (hm : 0 < m) (x : Grid d) :
    x ∈ stripGroup q m i j x := by
  have hq' : (0:ℤ) < q := by omega
  have hb := Int.emod_lt_of_pos (stripIndex m i j x) hq'
  have hz := Int.emod_nonneg (stripIndex m i j x) hq'.ne'
  let a : Fin q := ⟨(stripIndex m i j x % q).toNat,by omega⟩
  have he : stripIndex m i j x - stripIndex m i j x % q + a.val = stripIndex m i j x := by
    simp only [a]
    omega
  refine mem_image.mpr ⟨a,mem_univ _,?_⟩
  funext l
  simp only [stripPoint,he]
  by_cases hl : l = i
  · subst l
    simp [stripIndex,Int.add_mul_emod_self_left]
  · by_cases hl' : l = j
    · subst l
      rw [if_neg hl,if_pos rfl,stripIndex,Int.add_mul_ediv_left _ _ (by omega),
        Int.ediv_eq_zero_of_lt (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos _ (by omega)),zero_add]
    · simp [hl,hl']

theorem stripGroup_card (q m : ℕ) {i j : Fin d} (hij : i ≠ j) (x : Grid d) :
    (stripGroup q m i j x).card = q := by
  unfold stripGroup
  rw [card_image_of_injective,card_univ,Fintype.card_fin]
  intro a b he
  have h := congrArg (stripIndex m i j) he
  rw [stripIndex_point m hij,stripIndex_point m hij] at h
  exact Fin.ext (by omega)

theorem stripGroup_point (m : ℕ) {i j : Fin d} (hij : i ≠ j) (x : Grid d) (a : Fin q) :
    stripGroup q m i j (stripPoint q m i j x a) = stripGroup q m i j x := by
  let z := stripIndex m i j x - stripIndex m i j x % q + a.val
  have hz : z % q = (a.val:ℤ) := by
    have ha : (a.val:ℤ) % q = a.val := Int.emod_eq_of_lt (by omega) (by omega)
    simpa only [ha] using mod_replace (stripIndex m i j x) (a.val:ℤ) q
  have hs : stripIndex m i j (stripPoint q m i j x a) -
      stripIndex m i j (stripPoint q m i j x a) % q = stripIndex m i j x - stripIndex m i j x % q := by
    rw [stripIndex_point m hij,hz]
    omega
  unfold stripGroup
  congr 1
  funext b l
  unfold stripPoint at hs ⊢
  simp only [hs]
  by_cases h : l = i
  · subst l
    simp only [if_true,mod_replace]
    omega
  · by_cases h' : l = j
    · subst l
      simp [hij.symm]
    · simp [h,h']

theorem stripGroup_dist (hm : 0 < m) (hq : q ≤ m*m) {i j : Fin d}
    (x : Grid d) (a : Fin q) : stripPoint q m i j x a - x ∈ box d m := by
  rw [box_mem]
  intro l
  let z := stripIndex m i j x - stripIndex m i j x % q + a.val
  have hp : (0:ℤ) < m := by omega
  have h0 := Int.emod_nonneg (x i) hp.ne'
  have h1 := Int.emod_lt_of_pos (x i) hp
  have h2 := Int.emod_nonneg z hp.ne'
  have h3 := Int.emod_lt_of_pos z hp
  simp only [Pi.sub_apply,stripPoint]
  by_cases hl : l = i
  · subst l
    rw [if_pos rfl]
    change -(m:ℤ) ≤ x i - x i % m + z % m - x i ∧ _
    unfold z at *
    omega
  · rw [if_neg hl]
    by_cases hl' : l = j
    · subst l
      rw [if_pos rfl]
      have hq' : (q:ℤ) ≤ (m:ℤ)*m := by exact_mod_cast hq
      have ha := a.isLt
      have ht : (0:ℤ) < q := by omega
      have h4 := Int.emod_nonneg (stripIndex m i j x) ht.ne'
      have h5 := Int.emod_lt_of_pos (stripIndex m i j x) ht
      have h6 := Int.emod_add_ediv z m
      have he : z = x i % m + (m:ℤ)*x j - stripIndex m i j x % q + a.val := rfl
      change -(m:ℤ) ≤ z / m - x j ∧ z / m - x j ≤ (m:ℤ)
      constructor
      · by_contra! h
        have hlt : z / m ≤ x j - m - 1 := by omega
        have hm' := mul_le_mul_of_nonneg_left hlt hp.le
        rw [mul_sub,mul_sub,mul_one] at hm'
        omega
      · by_contra! h
        have hlt : x j + m + 1 ≤ z / m := by omega
        have hm' := mul_le_mul_of_nonneg_left hlt hp.le
        rw [mul_add,mul_add,mul_one] at hm'
        omega
    · rw [if_neg hl']
      omega

theorem full_example (hd : 2 ≤ d) (hq : 0 < q) (hm : 0 < m) (hs : q ≤ m*m) :
    ∃ g : Grid d → Finset (Grid d), FullGroups q m g := by
  let i : Fin d := ⟨0,by omega⟩
  let j : Fin d := ⟨1,by omega⟩
  have hij : i ≠ j := fun h => by have := congrArg Fin.val h; simp [i,j] at this
  refine ⟨stripGroup q m i j,fun x => ⟨stripPoint_self hq i j m hm x,stripGroup_card q m hij x,?_⟩⟩
  intro y hy
  obtain ⟨a,_,rfl⟩ := mem_image.mp hy
  exact ⟨stripGroup_point m hij x a,stripGroup_dist hm hs x a⟩

#print axioms stripIndex
#print axioms stripPoint
#print axioms stripGroup
#print axioms mod_replace
#print axioms stripIndex_point
#print axioms stripPoint_self
#print axioms stripGroup_card
#print axioms stripGroup_point
#print axioms stripGroup_dist
#print axioms full_example
end Paper1.Boxes.ShellGroups
end
