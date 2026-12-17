import Pilot.Paper1Boxes.ShellCoding

/-! An exterior class has a well-defined shape, independent of the observing site.
Choose a shape from the set of all translated enumerations and then the unique
index of the observer in that shape. -/
open Finset Paper1Full.Resampling Paper1.Boxes.CoreLabels Paper1.Boxes.ShellGroups
open scoped Classical
noncomputable section
namespace Paper1.Boxes.ShapeRoot
set_option maxHeartbeats 1200000
variable {d n q : ℕ} {x y : Grid d} {A : Finset (Grid d)}

def placed (f : Shape d n q) (z : Grid d) := univ.image (fun i => z + coord (f i))

theorem placed_mem (f : Shape d n q) (z x : Grid d) : x ∈ placed f z ↔ ∃ i, z+coord (f i) = x := by
  simp [placed]

theorem fits (hn : 0 < n) (ha : A.Nonempty) (hc : A.card = q)
    (hb : ∀ x ∈ A, ∀ y ∈ A, y-x ∈ box d (n-1)) :
    ∃ (f : Shape d n q) (z : Grid d), A = placed f z := by
  let z : Grid d := fun i => (A.image (fun x => x i)).min' (ha.image _)
  have fits_coord (a : A) (i : Fin d) : 0 ≤ a.val i - z i ∧ a.val i - z i < (n:ℤ) := by
    have h1 : z i ≤ a.val i := min'_le _ _ (mem_image_of_mem (fun x : Grid d => x i) a.property)
    have hz : z i ∈ A.image (fun x => x i) := min'_mem _ _
    obtain ⟨b,hb',he⟩ := mem_image.mp hz
    have h2 := ((box_mem _).mp (hb b hb' a.val a.property) i).2
    simp only [Pi.sub_apply] at h2
    omega
  let g (a : A) : Site d n := fun i => ⟨(a.val i-z i).toNat,by have := fits_coord a i; omega⟩
  have hg (a : A) : z + coord (g a) = a.val := by
    funext i
    change z i + ((a.val i-z i).toNat : ℤ) = a.val i
    have := fits_coord a i
    omega
  have hi : Function.Injective g := by
    intro a b h
    exact Subtype.ext ((hg a).symm.trans ((congrArg (fun s => z+coord s) h).trans (hg b)))
  let e : Fin q ≃ A := (Fintype.equivFinOfCardEq (by simpa using hc : Fintype.card A = q)).symm
  let f : Shape d n q := ⟨g ∘ e, hi.comp e.injective⟩
  refine ⟨f,z,?_⟩
  ext x
  rw [placed_mem]
  constructor
  · intro hx
    refine ⟨e.symm ⟨x,hx⟩,?_⟩
    change z + coord (g (e (e.symm ⟨x,hx⟩))) = x
    rw [e.apply_symm_apply,hg]
  · rintro ⟨i,rfl⟩
    change z + coord (g (e i)) ∈ A
    rw [hg]
    exact (e i).property

theorem origin_unique (f : Shape d n q) (i : Fin q) {z z' : Grid d}
    (he : placed f z = placed f z') : z = z' := by
  funext j
  let S := univ.image (fun k => coord (f k) j)
  have hs : S.Nonempty := ⟨_,mem_image_of_mem _ (mem_univ i)⟩
  obtain ⟨k,_,hk⟩ := mem_image.mp (min'_mem S hs)
  have hmin (l : Fin q) : coord (f k) j ≤ coord (f l) j := by
    rw [hk]
    exact min'_le _ _ (mem_image_of_mem _ (mem_univ l))
  have hle (a b : Grid d) (h : placed f a = placed f b) : b j ≤ a j := by
    have hx : a + coord (f k) ∈ placed f b := by rw [← h]; exact (placed_mem _ _ _).mpr ⟨k,rfl⟩
    obtain ⟨l,hl⟩ := (placed_mem _ _ _).mp hx
    have h1 := congrFun hl j
    simp only [Pi.add_apply] at h1
    have := hmin l
    omega
  exact le_antisymm (hle z' z he.symm) (hle z z' he)

def choices (n q : ℕ) (A : Finset (Grid d)) : Set (Shape d n q) := {f | ∃ z, A = placed f z}

def isIndex (A : Finset (Grid d)) (f : Shape d n q) (i : Fin q) :=
  ∃ z, A = placed f z ∧ z + coord (f i) = 0

def tag (n q : ℕ) (A : Finset (Grid d)) : Option (Shape d n q × Fin q) :=
  if h : (choices n q A).Nonempty then
    if hi : ∃ i, isIndex A h.choose i then some (h.choose,hi.choose) else none
  else none

theorem tag_iff (h : (choices n q A).Nonempty) (f : Shape d n q) (i : Fin q) :
    tag n q A = some (f,i) ↔ h.choose = f ∧ isIndex A f i := by
  rw [tag,dif_pos h]
  split
  · rename_i hi
    simp only [Option.some.injEq,Prod.mk.injEq]
    constructor
    · rintro ⟨rfl,rfl⟩
      exact ⟨rfl,hi.choose_spec⟩
    · rintro ⟨rfl,⟨z,hz,he⟩⟩
      obtain ⟨t,ht,he'⟩ := hi.choose_spec
      have heq := origin_unique h.choose i (ht.symm.trans hz)
      subst t
      exact ⟨rfl,h.choose.injective (coord_inj (add_left_cancel (he'.trans he.symm)))⟩
  · rename_i hi
    simp only [reduceCtorEq,false_iff,not_and]
    rintro rfl hi'
    exact hi ⟨i,hi'⟩

theorem tag_some (h : (choices n q A).Nonempty) (hz : (0 : Grid d) ∈ A) : tag n q A ≠ none := by
  obtain ⟨z,he⟩ := h.choose_spec
  rw [he] at hz
  obtain ⟨i,hi⟩ := (placed_mem _ _ _).mp hz
  have hh := (tag_iff h h.choose i).mpr ⟨rfl,z,he,hi⟩
  simp [hh]

theorem translated_placed (x z : Grid d) (f : Shape d n q) :
    (placed f z).image (x+·) = placed f (x+z) := by
  ext t
  simp only [mem_image,placed_mem]
  constructor
  · rintro ⟨y,⟨i,rfl⟩,rfl⟩
    exact ⟨i,add_assoc _ _ _⟩
  · rintro ⟨i,rfl⟩
    exact ⟨_,⟨i,rfl⟩,(add_assoc _ _ _).symm⟩

theorem translate_iff (A : Finset (Grid d)) (x z : Grid d) (f : Shape d n q) :
    A.image (x+·) = placed f z ↔ A = placed f (z-x) := by
  constructor
  · intro h
    have he := congrArg (fun S : Finset (Grid d) => S.image (-x+·)) h
    simp only [translated_placed,image_image,Function.comp_def,neg_add_cancel_left,image_id'] at he
    rw [show z-x = -x+z by abel]
    exact he
  · intro h
    rw [h,translated_placed,show x+(z-x) = z by abel]

theorem translate_choices (A : Finset (Grid d)) (x : Grid d) :
    choices n q (A.image (x+·)) = choices n q A := by
  ext f
  change (∃ z, A.image (x+·) = placed f z) ↔ ∃ z, A = placed f z
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨_,(translate_iff _ _ _ _).mp hz⟩
  · rintro ⟨z,hz⟩
    exact ⟨x+z,by rw [hz,translated_placed]⟩

theorem move {B : Finset (Grid d)} (f : Shape d n q) (i l : Fin q)
    (h : (choices n q A).Nonempty) (hi : tag n q A = some (f,i))
    (he : A.image (x+·) = B.image (y+·)) (hy : y = x + (coord (f l) - coord (f i))) :
    tag n q B = some (f,l) := by
  have hc : choices n q A = choices n q B := by
    rw [← translate_choices A x,he,translate_choices]
  have hb : (choices n q B).Nonempty := hc ▸ h
  have hch : h.choose = hb.choose := by
    exact congrArg (fun C : {S : Set (Shape d n q) // S.Nonempty} => C.property.choose)
      (show (⟨choices n q A,h⟩ : {S : Set (Shape d n q) // S.Nonempty}) = ⟨choices n q B,hb⟩
        from Subtype.ext hc)
  obtain ⟨hf,z,hz,hzi⟩ := (tag_iff h f i).mp hi
  rw [hz,translated_placed] at he
  refine (tag_iff hb f l).mpr ⟨hch.symm.trans hf,_,(translate_iff _ _ _ _).mp he.symm,?_⟩
  rw [hy,show x+z-(x+(coord (f l)-coord (f i))) + coord (f l) = z + coord (f i) by abel,hzi]

theorem exterior_valid {B : Grid d → Tag d n} {G : Groups d} (hn : 0 < n)
    (hg : exteriorLabels q n B (absGroup G)) (hx : B x = none) :
    (choices n q (G x)).Nonempty ∧ (0 : Grid d) ∈ G x := by
  obtain ⟨h1,h2,h3⟩ := hg x hx
  have hb (u : Grid d) (hu : u ∈ absGroup G x) (v : Grid d) (hv : v ∈ absGroup G x) :
      v-u ∈ box d (n-1) := by
    obtain ⟨hou,hgu,_⟩ := h3 u hu
    exact ((hg u hou).2.2 v (hgu.symm ▸ hv)).2.2
  obtain ⟨f,z,hz⟩ := fits hn ⟨x,h1⟩ h2 hb
  have hc : (choices n q (absGroup G x)).Nonempty := ⟨f,z,hz⟩
  rw [absGroup,translate_choices] at hc
  obtain ⟨t,ht,he⟩ := mem_image.mp h1
  have ht0 : t = 0 := add_left_cancel (he.trans (add_zero x).symm)
  exact ⟨hc,ht0 ▸ ht⟩

theorem exterior_move {B : Grid d → Tag d n} {G : Groups d} (hn : 0 < n)
    (hg : exteriorLabels q n B (absGroup G)) (hx : B x = none)
    (f : Shape d n q) (i l : Fin q) (hi : tag n q (G x) = some (f,i))
    (hy : y = x + (coord (f l) - coord (f i))) : B y = none ∧ tag n q (G y) = some (f,l) := by
  have hc := (exterior_valid hn hg hx).1
  obtain ⟨_,z,hz,he⟩ := (tag_iff hc f i).mp hi
  have hv : y ∈ absGroup G x := by
    rw [absGroup,hz,translated_placed,placed_mem]
    have hz' : z = -coord (f i) := eq_neg_of_add_eq_zero_left he
    exact ⟨l,by rw [hy,hz']; abel⟩
  obtain ⟨hy',he',_⟩ := (hg x hx).2.2 y hv
  exact ⟨hy',move f i l hc hi he'.symm hy⟩

#print axioms tag_some
#print axioms translated_placed
#print axioms translate_iff
#print axioms translate_choices
#print axioms move
#print axioms exterior_valid
#print axioms exterior_move
#print axioms placed
#print axioms placed_mem
#print axioms fits
#print axioms origin_unique
#print axioms choices
#print axioms isIndex
#print axioms tag
#print axioms tag_iff
end Paper1.Boxes.ShapeRoot
end
