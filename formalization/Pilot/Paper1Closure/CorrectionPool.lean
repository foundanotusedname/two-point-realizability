import Pilot.Paper1Boxes.Filling

/-! Conditional correction at an arbitrary integer target, by sampling a subset
of the available zeros or ones. The input and output are genuine binary sets. -/
open Paper1.Boxes Finset
noncomputable section
namespace Paper1.Closure
variable {S : Type} [Fintype S] [DecidableEq S]

def pool (X : Finset S) (k : ℕ) : Finset S := if k ≤ X.card then X else Xᶜ

def edits (X : Finset S) (k : ℕ) : ℕ := if k ≤ X.card then X.card - k else k - X.card

def direction (X : Finset S) (k : ℕ) : ℝ := if k ≤ X.card then -1 else 1

def selected (A : Finset S) (U : Finset ↥A) : Finset S := U.map (Function.Embedding.subtype _)

def correct (X : Finset S) (k : ℕ) (U : Finset ↥(pool X k)) : Finset S :=
  if k ≤ X.card then X \ selected (pool X k) U else X ∪ selected (pool X k) U

variable {X : Finset S} {k : ℕ}

theorem pool_available (X : Finset S) (hk : k ≤ Fintype.card S) :
    edits X k ≤ Fintype.card ↥(pool X k) := by
  rw [Fintype.card_coe]
  by_cases h : k ≤ X.card
  · simp [edits,pool,h]
  · rw [edits,pool,if_neg h,if_neg h,card_compl]
    omega

omit [Fintype S] [DecidableEq S] in
theorem edits_abs (X : Finset S) (k : ℕ) : (edits X k:ℝ) = |(X.card:ℝ)-k| := by
  by_cases h : k ≤ X.card
  · have he : (k:ℝ) ≤ X.card := by exact_mod_cast h
    rw [edits,if_pos h,Nat.cast_sub h,abs_of_nonneg (sub_nonneg.mpr he)]
  · have he : (X.card:ℝ) < k := by exact_mod_cast (lt_of_not_ge h)
    rw [edits,if_neg h,Nat.cast_sub (lt_of_not_ge h).le,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr he.le)]

omit [Fintype S] [DecidableEq S] in
theorem selected_sub (A : Finset S) (U : Finset ↥A) : selected A U ⊆ A := by
  intro i hi
  obtain ⟨j,_,rfl⟩ := mem_map.mp hi
  exact j.property

omit [Fintype S] in
theorem selected_occ (A : Finset S) (U : Finset ↥A) (i : S) :
    occ i (selected A U) = if h : i ∈ A then occ (⟨i,h⟩ : ↥A) U else 0 := by
  by_cases h : i ∈ A
  · have he : i ∈ selected A U ↔ (⟨i,h⟩ : ↥A) ∈ U := by
      constructor
      · intro hi
        obtain ⟨j,hj,e⟩ := mem_map.mp hi
        have ee : j = (⟨i,h⟩ : ↥A) := Subtype.ext e
        exact ee ▸ hj
      · intro hi
        exact mem_map.mpr ⟨⟨i,h⟩,hi,rfl⟩
    simp [occ,he,h]
  · simp [occ,h,show i ∉ selected A U from fun hi => h (selected_sub A U hi)]

theorem correction_count (U : Finset ↥(pool X k)) (hu : U.card = edits X k) :
    (correct X k U).card = k := by
  let B := selected (pool X k) U
  have hc : B.card = edits X k := (card_map _).trans hu
  have hb : B ⊆ pool X k := selected_sub _ _
  by_cases h : k ≤ X.card
  · rw [pool,if_pos h] at hb
    rw [edits,if_pos h] at hc
    rw [correct,if_pos h,card_sdiff hb,hc]
    omega
  · rw [pool,if_neg h] at hb
    rw [edits,if_neg h] at hc
    have hd : Disjoint X B := disjoint_left.mpr fun _ hi hj => mem_compl.mp (hb hj) hi
    rw [correct,if_neg h,card_union_of_disjoint hd,hc]
    omega

theorem correction_change (U : Finset ↥(pool X k)) (i : S) :
    occ i (correct X k U) - occ i X = direction X k * occ i (selected (pool X k) U) := by
  let B := selected (pool X k) U
  have hb : B ⊆ pool X k := selected_sub _ _
  change occ i (if k ≤ X.card then X \ B else X ∪ B) - occ i X = direction X k * occ i B
  by_cases h : k ≤ X.card
  · rw [pool,if_pos h] at hb
    by_cases hi : i ∈ B
    · simp [direction,h,occ,hi,hb hi]
    · simp [direction,h,occ,hi]
  · rw [pool,if_neg h] at hb
    by_cases hi : i ∈ B
    · simp [direction,h,occ,hi,mem_compl.mp (hb hi)]
    · simp [direction,h,occ,hi]

#print axioms pool
#print axioms edits
#print axioms direction
#print axioms selected
#print axioms correct
#print axioms pool_available
#print axioms edits_abs
#print axioms selected_sub
#print axioms selected_occ
#print axioms correction_count
#print axioms correction_change
end Paper1.Closure
end
