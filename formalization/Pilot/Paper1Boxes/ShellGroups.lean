import Pilot.Paper1Boxes.CoreLabels

/-! Paper 1, Proposition on boxes. Partition a finite set into actual classes of
q elements. A leaf may borrow from a private subset of its parent's sites.
The geometric construction below allocates those subsets by coordinate axis. -/
open Finset Paper1Full.Resampling Paper1Full.Conservation
open scoped Classical
noncomputable section
namespace Paper1.Boxes.ShellGroups
set_option maxHeartbeats 1000000
variable {X T : Type} {q : ℕ} {R : X → X → Prop} {A : Finset X}

def Grouped (q : ℕ) (R : X → X → Prop) (A : Finset X) : Prop :=
  ∃ g : X → Finset X, ∀ x ∈ A, x ∈ g x ∧ g x ⊆ A ∧ (g x).card = q ∧
    ∀ y ∈ g x, g y = g x ∧ R x y

theorem grouped_empty (q : ℕ) (R : X → X → Prop) : Grouped q R ∅ :=
  ⟨fun _ => ∅, by simp⟩

theorem grouped_single (ha : A.card = q) (hr : ∀ x ∈ A, ∀ y ∈ A, R x y) :
    Grouped q R A := ⟨fun _ => A,fun x hx => ⟨hx,Subset.rfl,ha,fun y hy => ⟨rfl,hr x hx y hy⟩⟩⟩

theorem grouped_split {B : Finset X} (hb : B ⊆ A) (hg : Grouped q R B)
    (hc : Grouped q R (A \ B)) : Grouped q R A := by
  obtain ⟨g,hg⟩ := hg
  obtain ⟨f,hf⟩ := hc
  refine ⟨fun x => if x ∈ B then g x else f x,?_⟩
  intro x hx
  dsimp only
  by_cases h : x ∈ B
  · rw [if_pos h]
    obtain ⟨h0,hs,he,hc⟩ := hg x h
    refine ⟨h0,Subset.trans hs hb,he,?_⟩
    intro y hy
    rw [if_pos (hs hy)]
    exact hc y hy
  · rw [if_neg h]
    obtain ⟨h0,hs,he,hc⟩ := hf x (mem_sdiff.mpr ⟨hx,h⟩)
    refine ⟨h0,Subset.trans hs sdiff_subset,he,?_⟩
    intro y hy
    rw [if_neg (mem_sdiff.mp (hs hy)).2]
    exact hc y hy

theorem grouped_of_dvd (hq : 0 < q) (hd : q ∣ A.card)
    (hr : ∀ x ∈ A, ∀ y ∈ A, R x y) : Grouped q R A := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases he : A = ∅
    · subst A
      exact grouped_empty q R
    have hle := Nat.le_of_dvd (card_pos.mpr (nonempty_iff_ne_empty.mpr he)) hd
    obtain ⟨B,hb,hc⟩ := Finset.exists_subset_card_eq hle
    refine grouped_split hb (grouped_single hc (fun x hx y hy => hr x (hb hx) y (hb hy))) ?_
    have hlt : A \ B ⊂ A := by
      apply ssubset_iff_of_subset sdiff_subset |>.mpr
      obtain ⟨x,hx⟩ := card_pos.mp (hc.symm ▸ hq : 0 < B.card)
      exact ⟨x,hb hx,fun h => (mem_sdiff.mp h).2 hx⟩
    apply ih _ hlt
    · rw [Finset.card_sdiff hb,hc]
      exact Nat.dvd_sub hd (dvd_refl _)
    · exact fun x hx y hy => hr x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1

theorem reserve_size (hq : 0 < q) (n : ℕ) : ∃ t : ℕ, t ≤ q-1 ∧ q ∣ n+t := by
  by_cases h : n%q = 0
  · exact ⟨0,Nat.zero_le _,by simpa using Nat.dvd_of_mod_eq_zero h⟩
  have ht := Nat.mod_lt n hq
  refine ⟨q-n%q,by omega, n/q+1,?_⟩
  rw [mul_add,mul_one]
  have he := Nat.mod_add_div n q
  omega

/-- With a ranked parent map, each non-root cell has a private reserve in its
parent. Process a maximum-rank cell and preserve all other reserves. -/
theorem grouped_tree (hq : 0 < q) (owner : X → T) (rank : T → ℕ) (root : T)
    (parent : T → T) (reserve : T → Finset X) (V : Finset T)
    (hz : root ∈ V)
    (ht : ∀ i ∈ V, i ≠ root → parent i ∈ V ∧ rank (parent i) < rank i)
    (hb : ∀ i ∈ V, i ≠ root → q-1 ≤ (reserve i).card ∧
      ∀ x ∈ reserve i, x ∈ A ∧ owner x = parent i)
    (hd : ∀ i ∈ V, i ≠ root → ∀ j ∈ V, j ≠ root → i ≠ j → Disjoint (reserve i) (reserve j))
    (ha : ∀ x ∈ A, owner x ∈ V) (hn : q ∣ A.card)
    (hr : ∀ i ∈ V, ∀ x ∈ A, owner x = i ∨ x ∈ reserve i →
      ∀ y ∈ A, owner y = i ∨ y ∈ reserve i → R x y) : Grouped q R A := by
  induction V using Finset.strongInductionOn generalizing A with
  | _ V ih =>
    by_cases h : (V.erase root).Nonempty
    · obtain ⟨i,hi,hmax⟩ := exists_max_image (V.erase root) rank h
      obtain ⟨hi0,hiv⟩ := mem_erase.mp hi
      obtain ⟨hpi,hl⟩ := ht i hiv hi0
      have hpne (j : T) (hj : j ∈ V) (hj0 : j ≠ root) : parent j ≠ i := by
        intro he
        have hjl := (ht j hj hj0).2
        rw [he] at hjl
        exact (not_le_of_gt hjl) (hmax j (mem_erase.mpr ⟨hj0,hj⟩))
      let C := A.filter fun x => owner x = i
      obtain ⟨m,hm,hqC⟩ := reserve_size hq C.card
      obtain ⟨B,hB,hc⟩ := Finset.exists_subset_card_eq (hm.trans (hb i hiv hi0).1)
      have hsub : C ∪ B ⊆ A := by
        intro x hx
        rcases mem_union.mp hx with hx | hx
        · exact (mem_filter.mp hx).1
        · exact ((hb i hiv hi0).2 x (hB hx)).1
      have hdis : Disjoint C B := by
        apply disjoint_left.mpr
        intro x hx hy
        exact hpne i hiv hi0 (((hb i hiv hi0).2 x (hB hy)).2.symm.trans (mem_filter.mp hx).2)
      have hqB : q ∣ (C ∪ B).card := by rw [card_union_of_disjoint hdis,hc]; exact hqC
      have hor {x : X} (hx : x ∈ C ∪ B) : owner x = i ∨ x ∈ reserve i := by
        rcases mem_union.mp hx with hx | hx
        · exact Or.inl (mem_filter.mp hx).2
        · exact Or.inr (hB hx)
      refine grouped_split hsub (grouped_of_dvd hq hqB (fun x hx y hy =>
        hr i hiv x (hsub hx) (hor hx) y (hsub hy) (hor hy))) ?_
      apply ih (V.erase i) (erase_ssubset hiv)
      · exact mem_erase.mpr ⟨Ne.symm hi0,hz⟩
      · intro j hj hj0
        have hv := (mem_erase.mp hj).2
        exact ⟨mem_erase.mpr ⟨hpne j hv hj0,(ht j hv hj0).1⟩,(ht j hv hj0).2⟩
      · intro j hj hj0
        obtain ⟨hji,hjv⟩ := mem_erase.mp hj
        obtain ⟨hcj,hxj⟩ := hb j hjv hj0
        refine ⟨hcj,?_⟩
        intro x hx
        obtain ⟨hxA,hxo⟩ := hxj x hx
        refine ⟨mem_sdiff.mpr ⟨hxA,?_⟩,hxo⟩
        intro hu
        rcases mem_union.mp hu with hu | hu
        · exact hpne j hjv hj0 (hxo.symm.trans (mem_filter.mp hu).2)
        · exact disjoint_left.mp (hd j hjv hj0 i hiv hi0 hji) hx (hB hu)
      · exact fun j hj hj0 k hk => hd j (mem_erase.mp hj).2 hj0 k (mem_erase.mp hk).2
      · intro x hx
        obtain ⟨hxa,hxb⟩ := mem_sdiff.mp hx
        exact mem_erase.mpr ⟨fun e => hxb (mem_union.mpr (Or.inl (mem_filter.mpr ⟨hxa,e⟩))),ha x hxa⟩
      · rw [Finset.card_sdiff hsub]
        exact Nat.dvd_sub hn hqB
      · exact fun j hj x hx hox y hy hoy => hr j (mem_erase.mp hj).2 x
          (mem_sdiff.mp hx).1 hox y (mem_sdiff.mp hy).1 hoy
    · apply grouped_of_dvd hq hn
      have hroot (x : X) (hx : x ∈ A) : owner x = root := by
        by_contra hxr
        exact h ⟨owner x,mem_erase.mpr ⟨hxr,ha x hx⟩⟩
      exact fun x hx y hy => hr root hz x hx (Or.inl (hroot x hx)) y hy (Or.inl (hroot y hy))

#print axioms Grouped
#print axioms grouped_empty
#print axioms grouped_single
#print axioms grouped_split
#print axioms grouped_of_dvd
#print axioms reserve_size
#print axioms grouped_tree
end Paper1.Boxes.ShellGroups
end
