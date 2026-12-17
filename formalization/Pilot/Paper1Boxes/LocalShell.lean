import Pilot.Paper1Boxes.ShellLabels

/-! For each accepted cube the same deterministic grouping function is evaluated
on its finite shell in coordinates relative to the central cube. Only the
label at the query site and the old groups in one bounded window are used. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1Full.Conservation Paper1.Boxes.CoreLabels
open scoped Classical
noncomputable section
namespace Paper1.Boxes.ShellGroups
set_option maxHeartbeats 1500000
variable {d q k D a l : ℕ}

abbrev Groups (d : ℕ) := Grid d → Finset (Grid d)

def absGroup (C : Groups d) (x : Grid d) := (C x).image (x+·)

def solve (q D : ℕ) (A : Finset (Grid d)) : Groups d :=
  if h : Grouped q (fun x y => y-x ∈ box d (2*q-1+2*D)) A then h.choose else fun _ => ∅

theorem solve_spec {A : Finset (Grid d)}
    (h : Grouped q (fun x y => y-x ∈ box d (2*q-1+2*D)) A) (x : Grid d) (hx : x ∈ A) :
    x ∈ solve q D A x ∧ solve q D A x ⊆ A ∧ (solve q D A x).card = q ∧
      ∀ y ∈ solve q D A x, solve q D A y = solve q D A x ∧ y-x ∈ box d (2*q-1+2*D) := by
  rw [solve,dif_pos h]
  exact h.choose_spec x hx

def offset (D : ℕ) (i : Site d l) : Grid d := (fun _ => (D:ℤ)) - coord i

def patch (q k D : ℕ) (i : Site d l) (C : Groups d) :=
  (middle d q k).biUnion fun u => (C (offset D i + u)).image (u+·)

def response (q k D : ℕ) (L : Tag d l) (C : Groups d) : Finset (Grid d) :=
  match L with
  | none => C 0
  | some (_,i) =>
    let A := patch q k D i C
    if -offset D i ∈ A then
      (solve q D (A \ core d q k) (-offset D i)).image (offset D i + ·)
    else C 0

def probes (d l q k D : ℕ) : Finset (Grid d) :=
  insert 0 ((univ : Finset (Site d l)).biUnion fun i =>
    (middle d q k).image (offset D i + ·))

theorem response_local (L : Tag d l) {C C' : Groups d}
    (hc : ∀ z ∈ probes d l q k D, C z = C' z) : response q k D L C = response q k D L C' := by
  have h0 := hc 0 (mem_insert_self ..)
  cases L with
  | none => exact h0
  | some p =>
    obtain ⟨_,i⟩ := p
    have he : patch q k D i C = patch q k D i C' := by
      apply biUnion_congr rfl
      intro u hu
      rw [hc _ (mem_insert_of_mem (mem_biUnion.mpr ⟨i,mem_univ _,mem_image_of_mem _ hu⟩))]
    simp only [response,he,h0]

theorem patch_eq (q k D : ℕ) (i : Site d l) (C : Groups d) (x : Grid d) :
    patch q k D i (fun z => C (x+z)) = touched q k (relative (x+offset D i) (absGroup C)) := by
  apply biUnion_congr rfl
  intro u _
  rw [relative,absGroup,image_image,add_assoc]
  congr 1
  funext y
  simp only [Function.comp_apply]
  abel

def update (q k D a : ℕ) (hl : 0 < l) (ω : Marks d) (C : Groups d) : Groups d :=
  fun x => response q k D (field a hl ω x) (fun z => C (x+z))

theorem update_shift (q k D a : ℕ) (hl : 0 < l) (ω : Marks d) (C : Groups d) (z x : Grid d) :
    update q k D a hl (shift z ω) (fun u => C (z+u)) x = update q k D a hl ω C (z+x) := by
  simp only [update,field_shift,add_assoc]

theorem update_none (hl : 0 < l) (ω : Marks d) (C : Groups d) (x : Grid d)
    (hx : ¬ ∃ b, accepted a D hl ω b ∧ hit q k (absGroup C) b x) :
    absGroup (update q k D a hl ω C) x = absGroup C x := by
  unfold absGroup update
  cases h : field a hl ω x with
  | none => simp [response]
  | some p =>
    obtain ⟨w,i⟩ := p
    cases w
    have ha : accepted a D hl ω (x+offset D i) := ⟨x,i,h,by unfold offset; abel⟩
    have he : -offset D i ∉ patch q k D i (fun z => C (x+z)) := by
      rw [patch_eq]
      intro hh
      apply hx
      refine ⟨_,ha,?_⟩
      rw [hit,show x-(x+offset D i) = -offset D i by abel]
      exact hh
    simp only [response,if_neg he,add_zero]

theorem update_some (hl : 0 < l) (hlen : l = (k+2)*q+2*D) {ω : Marks d} {C : Groups d}
    (hg : FullGroups q D (absGroup C)) {b x : Grid d} (hb : accepted a D hl ω b)
    (hx : hit q k (absGroup C) b x) :
    absGroup (update q k D a hl ω C) x =
      (solve q D (shell q k (relative b (absGroup C))) (x-b)).image (b + ·) := by
  have hz := touched_enlarged (relative_full hg b) hx
  have hc : x-(b-(fun _ => (D:ℤ))) ∈ cube d 0 l := by
    rw [cube_mem]
    intro j
    have h1 := hz j
    simp only [Pi.sub_apply] at h1 ⊢
    have h2 : (l:ℤ) = ((k:ℤ)+2)*q+2*D := by exact_mod_cast hlen
    omega
  obtain ⟨i,_,hi⟩ := mem_image.mp hc
  have he : coord i = x-(b-(fun _ => (D:ℤ))) := by simpa [coord,coreSites] using hi
  have hf : field a hl ω x = some ((),i) := by
    obtain ⟨v,j,hv,hb⟩ := hb
    have hm := field_move hl hv i
    rw [he,hb] at hm
    rw [show v-coord j+(x-(v-coord j+(fun _ => (D:ℤ))-(fun _ => (D:ℤ)))) = x by abel] at hm
    exact hm
  have hoff : offset D i = b-x := by rw [offset,he]; abel
  have hoff' : x+offset D i = b := by rw [hoff]; abel
  have hoff'' : -offset D i = x-b := by rw [hoff]; abel
  rw [absGroup,update,hf,response]
  change x-b ∈ touched q k (relative b (absGroup C)) at hx
  rw [patch_eq,hoff',hoff'',if_pos hx,image_image,shell]
  congr 1
  funext y
  simp only [Function.comp_apply,hoff]
  abel

theorem update_correct (hd : 2 ≤ d) (hq : 0 < q) (hl : 0 < l) (hlen : l = (k+2)*q+2*D)
    (ω : Marks d) (C : Groups d) (hg : FullGroups q D (absGroup C)) :
    outside q k D (accepted a D hl ω) (absGroup (update q k D a hl ω C)) := by
  let acc := accepted a D hl ω
  let g := absGroup C
  let G := absGroup (update q k D a hl ω C)
  let F (b : Grid d) := solve q D (shell q k (relative b g))
  have hf (b : Grid d) := solve_spec (regroup hd hq k (relative_full hg b))
  have hs : separate q k D acc := fun {_ _ _} => accepted_unique hl hlen
  let H (x : Grid d) := ∃ b, acc b ∧ hit q k g b x
  have hnone (x : Grid d) (hx : ¬ H x) : G x = g x := update_none hl ω C x hx
  have hsome (x b : Grid d) (hb : acc b) (hx : hit q k g b x) :
      G x = (F b (x-b)).image (b + ·) := update_some hl hlen hg hb hx
  change outside q k D acc G
  intro x hx
  by_cases ht : H x
  · obtain ⟨b,hb,ht⟩ := ht
    have hx' : x-b ∈ shell q k (relative b g) :=
      mem_sdiff.mpr ⟨ht,fun h => hx ⟨b,hb,h⟩⟩
    obtain ⟨hh,hsub,hcard,hclass⟩ := hf b (x-b) hx'
    rw [hsome x b hb ht]
    refine ⟨mem_image.mpr ⟨x-b,hh,by abel⟩,?_,?_⟩
    · rw [card_image_of_injective _ (fun _ _ he => add_left_cancel he)]
      exact hcard
    · intro y hy
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
      obtain ⟨hz1,hz2⟩ := mem_sdiff.mp (hsub hz)
      have he : b+z-b = z := by abel
      have hhit : hit q k g b (b+z) := by unfold hit; rw [he]; exact hz1
      obtain ⟨heq,hdiam⟩ := hclass z hz
      refine ⟨?_,?_,?_⟩
      · rintro ⟨c,hc,hc'⟩
        have hbc := unique_hit hs hg hb hc hhit (core_hit hg hc')
        subst c
        rw [he] at hc'
        exact hz2 hc'
      · change F b z = F b (x-b) at heq
        rw [hsome _ _ hb hhit,he,heq]
      · rw [show b+z-x = z-(x-b) by abel]
        exact hdiam
  · rw [hnone _ ht]
    refine ⟨(hg x).1,(hg x).2.1,?_⟩
    intro y hy
    obtain ⟨he,hdiam⟩ := (hg x).2.2 y hy
    change g y = g x at he
    have hxy : x ∈ g y := by rw [he]; exact (hg x).1
    have hny : ¬ H y := by
      rintro ⟨b,hb,hh⟩
      exact ht ⟨b,hb,hit_closed hg hxy hh⟩
    refine ⟨?_,(hnone y hny).trans he,?_⟩
    · rintro ⟨b,hb,hh⟩
      exact hny ⟨b,hb,core_hit hg hh⟩
    · rw [box_mem] at hdiam ⊢
      intro i
      have := hdiam i
      omega

#print axioms Groups
#print axioms absGroup
#print axioms solve
#print axioms solve_spec
#print axioms offset
#print axioms patch
#print axioms response
#print axioms probes
#print axioms response_local
#print axioms patch_eq
#print axioms update
#print axioms update_shift
#print axioms update_none
#print axioms update_some
#print axioms update_correct
end Paper1.Boxes.ShellGroups
end
