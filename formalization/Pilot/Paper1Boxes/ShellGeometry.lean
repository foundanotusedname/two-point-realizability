import Pilot.Paper1Boxes.ShellGroups

/-! A shell of q-cubes is rooted at its lower corner. Each child reaches its
parent by subtracting one coordinate, so the parent can dedicate a different
axis segment of length q-1 to each child. -/
open Finset Paper1Full.Resampling Paper1Full.Conservation
open scoped Classical
noncomputable section
namespace Paper1.Boxes.ShellGroups
set_option maxHeartbeats 1200000
variable {d k q D : ℕ}

abbrev Index (d k : ℕ) := Fin d → Fin (k+2)

def boundary (u : Index d k) := ∃ i, (u i).val = 0 ∨ (u i).val = k+1

def vertices (d k : ℕ) := univ.filter (boundary (d:=d) (k:=k))

theorem vertex_iff (u : Index d k) : u ∈ vertices d k ↔ boundary u := by simp [vertices]

def dec (u : Index d k) (j : Fin d) : Index d k :=
  fun i => ⟨if i = j then (u i).val - 1 else (u i).val,by split <;> omega⟩

theorem exists_dec (hd : 2 ≤ d) {u : Index d k} (hu : boundary u) (hz : u ≠ 0) :
    ∃ j, 0 < (u j).val ∧ boundary (dec u j) := by
  obtain ⟨i,hi⟩ := hu
  by_cases h : ∃ j, j ≠ i ∧ 0 < (u j).val
  · obtain ⟨j,hji,hj⟩ := h
    exact ⟨j,hj,i,by simpa [dec,Ne.symm hji] using hi⟩
  push_neg at h
  have hp : 0 < (u i).val := by
    by_contra! he
    apply hz
    funext j
    apply Fin.ext
    change (u j).val = 0
    by_cases hj : j = i
    · subst j
      omega
    · exact Nat.eq_zero_of_le_zero (h j hj)
  have hj : ∃ j : Fin d, j ≠ i := by
    let a : Fin d := ⟨0,by omega⟩
    let b : Fin d := ⟨1,by omega⟩
    by_cases ha : a = i
    · exact ⟨b,by rw [← ha]; exact fun h => by have := congrArg Fin.val h; simp [a,b] at this⟩
    · exact ⟨a,ha⟩
  obtain ⟨j,hj⟩ := hj
  exact ⟨i,hp,j,Or.inl (by simp [dec,hj,Nat.eq_zero_of_le_zero (h j hj)])⟩

def axis (hd : 2 ≤ d) (u : Index d k) : Fin d :=
  if h : boundary u ∧ u ≠ 0 then (exists_dec hd h.1 h.2).choose else ⟨0,by omega⟩

def parent (hd : 2 ≤ d) (u : Index d k) := dec u (axis hd u)

def depth (u : Index d k) : ℕ := ∑ i, (u i).val

theorem axis_spec (hd : 2 ≤ d) {u : Index d k} (hu : u ∈ vertices d k) (hz : u ≠ 0) :
    0 < (u (axis hd u)).val ∧ parent hd u ∈ vertices d k := by
  have h : boundary u ∧ u ≠ 0 := ⟨(vertex_iff u).mp hu,hz⟩
  rw [vertex_iff,parent,axis,dif_pos h]
  exact (exists_dec hd h.1 h.2).choose_spec

theorem depth_lt (hd : 2 ≤ d) {u : Index d k} (hu : u ∈ vertices d k) (hz : u ≠ 0) :
    depth (parent hd u) < depth u := by
  apply sum_lt_sum
  · intro i _
    simp only [parent,dec]
    split <;> omega
  · refine ⟨axis hd u,mem_univ _,?_⟩
    have := (axis_spec hd hu hz).1
    simp only [parent,dec,if_true]
    omega

theorem child_unique (hd : 2 ≤ d) {u v : Index d k} (hu : u ∈ vertices d k) (hz : u ≠ 0)
    (hv : v ∈ vertices d k) (hw : v ≠ 0) (hp : parent hd u = parent hd v)
    (he : axis hd u = axis hd v) : u = v := by
  funext i
  apply Fin.ext
  have ht := congrArg (fun t : Index d k => (t i).val) hp
  simp only [parent,dec,he] at ht
  by_cases hi : i = axis hd v
  · have h1 := (axis_spec hd hu hz).1
    have h2 := (axis_spec hd hv hw).1
    rw [he] at h1
    subst i
    simp at ht
    omega
  · simpa [hi] using ht

/-- A point is assigned to the q-cube of its nearest projection onto the
central box. Coordinates outside the box are clamped to an extreme index. -/
def project (q k : ℕ) (x : Grid d) : Index d k := fun i =>
  ⟨min ((x i).toNat / q) (k+1),by omega⟩

def site (q : ℕ) (u : Index d k) (j : Fin d) (a : Fin (q-1)) : Grid d :=
  fun i => ((u i).val:ℤ)*q + if i = j then (a.val:ℤ)+1 else 0

theorem site_range (u : Index d k) (j i : Fin d) (a : Fin (q-1)) :
    ((u i).val:ℤ)*q ≤ site q u j a i ∧ site q u j a i < ((u i).val:ℤ)*q+q := by
  have ha := a.isLt
  unfold site
  split <;> omega

theorem site_project (hq : 0 < q) (u : Index d k) (j : Fin d) (a : Fin (q-1)) :
    project q k (site q u j a) = u := by
  funext i
  apply Fin.ext
  have hr := site_range u j i a
  have h1 : (u i).val * q ≤ (site q u j a i).toNat := by omega
  have h2 : (site q u j a i).toNat < ((u i).val+1)*q := by rw [add_mul,one_mul]; omega
  have h3 := (Nat.le_div_iff_mul_le hq).mpr h1
  have h4 := (Nat.div_lt_iff_lt_mul hq).mpr h2
  simp only [project]
  omega

def reserve (q : ℕ) (hd : 2 ≤ d) (u : Index d k) : Finset (Grid d) :=
  univ.image (site q (parent hd u) (axis hd u))

theorem reserve_card (q : ℕ) (hd : 2 ≤ d) (u : Index d k) : (reserve q hd u).card = q-1 := by
  unfold reserve
  rw [card_image_of_injective,card_univ,Fintype.card_fin]
  intro a b he
  have h := congrFun he (axis hd u)
  apply Fin.ext
  simpa [site] using h

theorem reserve_disjoint (hq : 0 < q) (hd : 2 ≤ d) (u : Index d k) (hu : u ∈ vertices d k)
    (hz : u ≠ 0) (v : Index d k) (hv : v ∈ vertices d k) (hw : v ≠ 0) (hne : u ≠ v) :
    Disjoint (reserve q hd u) (reserve q hd v) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨a,_,rfl⟩ := mem_image.mp hx
  obtain ⟨b,_,he⟩ := mem_image.mp hy
  have hp := congrArg (project q k) he
  rw [site_project hq,site_project hq] at hp
  apply hne
  apply child_unique hd hu hz hv hw hp.symm
  by_contra h
  have hs := congrFun he (axis hd u)
  rw [hp] at hs
  simp only [site,if_neg h,if_true] at hs
  omega

def central (q k : ℕ) (x : Grid d) := ∀ i, 0 ≤ x i ∧ x i < ((k:ℤ)+2)*q

def external (q k : ℕ) (x : Grid d) := ∃ i, x i < (q:ℤ) ∨ ((k:ℤ)+1)*q ≤ x i

def enlarged (q k D : ℕ) (x : Grid d) :=
  ∀ i, -(D:ℤ) ≤ x i ∧ x i < ((k:ℤ)+2)*q+D

theorem on_boundary (hq : 0 < q) {x : Grid d} (hx : external q k x) :
    project q k x ∈ vertices d k := by
  rw [vertex_iff]
  obtain ⟨i,hi⟩ := hx
  refine ⟨i,?_⟩
  simp only [project]
  rcases hi with hi | hi
  · have hz : (x i).toNat < q := by omega
    rw [Nat.div_eq_of_lt hz]
    simp
  · have hz : (k+1)*q ≤ (x i).toNat := by
      have hh : (((k+1)*q : ℕ) : ℤ) ≤ x i := by push_cast; exact hi
      omega
    exact Or.inr (min_eq_right ((Nat.le_div_iff_mul_le hq).mpr hz))

theorem site_shell {u : Index d k} (hu : u ∈ vertices d k) (j : Fin d) (a : Fin (q-1)) :
    central q k (site q u j a) ∧ external q k (site q u j a) := by
  constructor
  · intro i
    have hr := site_range u j i a
    have hle : ((u i).val:ℤ)+1 ≤ (k:ℤ)+2 := by omega
    have hz := mul_le_mul_of_nonneg_right hle (Int.natCast_nonneg q)
    rw [add_mul,one_mul] at hz
    have hn : 0 ≤ ((u i).val:ℤ)*q := by positivity
    omega
  · obtain ⟨i,hi⟩ := (vertex_iff _).mp hu
    have hr := site_range u j i a
    refine ⟨i,?_⟩
    rcases hi with hi | hi
    · rw [hi] at hr
      left
      simpa using hr.2
    · rw [hi] at hr
      right
      simpa using hr.1

theorem project_bounds (hq : 0 < q) {x : Grid d} (hx : enlarged q k D x) (i : Fin d) :
    (((project q k x i).val):ℤ)*q - D ≤ x i ∧
      x i < (((project q k x i).val):ℤ)*q + q + D := by
  have hi := hx i
  simp only [project]
  by_cases hn : x i < 0
  · rw [Int.toNat_of_nonpos hn.le]
    simp only [Nat.zero_div, Nat.zero_min, Nat.cast_zero,zero_mul]
    omega
  have hxi : ((x i).toNat : ℤ) = x i := Int.toNat_of_nonneg (by omega)
  by_cases ht : (x i).toNat / q ≤ k+1
  · rw [min_eq_left ht]
    have h1 := Nat.div_mul_le_self (x i).toNat q
    have h2 : (x i).toNat < ((x i).toNat/q+1)*q := (Nat.div_lt_iff_lt_mul hq).mp (Nat.lt_succ_self _)
    have h3 : (((x i).toNat / q : ℕ):ℤ)*q ≤ ((x i).toNat:ℤ) := by exact_mod_cast h1
    have h4 : ((x i).toNat:ℤ) < ((((x i).toNat/q : ℕ):ℤ)+1)*q := by exact_mod_cast h2
    rw [add_mul,one_mul] at h4
    omega
  · rw [min_eq_right (le_of_not_ge ht)]
    have h1 := (Nat.le_div_iff_mul_le hq).mp (le_of_not_ge ht)
    have h3 : ((k:ℤ)+1)*q ≤ ((x i).toNat:ℤ) := by exact_mod_cast h1
    push_cast
    rw [add_mul,one_mul] at h3 ⊢
    rw [add_mul] at hi
    omega

theorem near_child (hq : 0 < q) (hd : 2 ≤ d) (u : Index d k) {x : Grid d}
    (hx : enlarged q k D x) (ho : project q k x = u ∨ x ∈ reserve q hd u) (i : Fin d) :
    ((u i).val:ℤ)*q - q - D ≤ x i ∧ x i < ((u i).val:ℤ)*q + q + D := by
  have hb := project_bounds hq hx i
  rcases ho with ho | ho
  · rw [ho] at hb
    omega
  · obtain ⟨a,_,rfl⟩ := mem_image.mp ho
    rw [site_project hq] at hb
    have hstep : ((parent hd u i).val:ℤ) ≤ ((u i).val:ℤ) ∧
        ((u i).val:ℤ) ≤ ((parent hd u i).val:ℤ)+1 := by
      simp only [parent,dec]
      split <;> omega
    have h1 := mul_le_mul_of_nonneg_right hstep.1 (Int.natCast_nonneg q)
    have h2 := mul_le_mul_of_nonneg_right hstep.2 (Int.natCast_nonneg q)
    rw [add_mul,one_mul] at h2
    omega

/-- No grouping or connectivity hypothesis. The outside part contains the full
shell, lies in its D-enlargement, and has cardinality divisible by q. -/
theorem shell_partition (hd : 2 ≤ d) (hq : 0 < q) (A : Finset (Grid d))
    (hs : ∀ x, central q k x → external q k x → x ∈ A)
    (ho : ∀ x ∈ A, enlarged q k D x ∧ external q k x) (hn : q ∣ A.card) :
    Grouped q (fun x y => y-x ∈ box d (2*q-1+2*D)) A := by
  apply grouped_tree hq (project q k) depth 0 (parent hd) (reserve q hd) (vertices d k)
  · rw [vertex_iff]
    exact ⟨⟨0,by omega⟩,Or.inl rfl⟩
  · exact fun _ hu hz => ⟨(axis_spec hd hu hz).2,depth_lt hd hu hz⟩
  · intro u hu hz
    refine ⟨(reserve_card q hd u).ge,?_⟩
    intro x hx
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    have hs' := site_shell (axis_spec hd hu hz).2 (axis hd u) a
    exact ⟨hs _ hs'.1 hs'.2,site_project hq _ _ _⟩
  · exact reserve_disjoint hq hd
  · exact fun x hx => on_boundary hq (ho x hx).2
  · exact hn
  · intro u _ x hx hxu y hy hyu
    rw [box_mem]
    intro i
    have h1 := near_child hq hd u (ho x hx).1 hxu i
    have h2 := near_child hq hd u (ho y hy).1 hyu i
    simp only [Pi.sub_apply]
    omega

#print axioms Index
#print axioms boundary
#print axioms vertices
#print axioms vertex_iff
#print axioms dec
#print axioms exists_dec
#print axioms axis
#print axioms parent
#print axioms depth
#print axioms axis_spec
#print axioms depth_lt
#print axioms child_unique
#print axioms project
#print axioms site
#print axioms site_range
#print axioms site_project
#print axioms reserve
#print axioms reserve_card
#print axioms reserve_disjoint
#print axioms central
#print axioms external
#print axioms enlarged
#print axioms on_boundary
#print axioms site_shell
#print axioms project_bounds
#print axioms near_child
#print axioms shell_partition
end Paper1.Boxes.ShellGroups
end
