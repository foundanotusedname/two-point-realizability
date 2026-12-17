import Pilot.Paper1Boxes.Correction

/-! One coordinate for each unordered displacement, with explicit witnesses
inside the actual integer box. -/
open Finset
noncomputable section
namespace Paper1.Boxes
variable {d n : ℕ}

def offsets (d n : ℕ) : Finset (Disp d) :=
  (univ : Finset (Site d n × Site d n)).image (fun p => diff p.1 p.2)

theorem mem_offsets (z : Disp d) : z ∈ offsets d n ↔ ∃ x y : Site d n, diff x y = z := by
  simp [offsets]

theorem offsets_iff (z : Disp d) : z ∈ offsets d n ↔
    ∀ i, -(n : ℤ) < z i ∧ z i < (n : ℤ) := by
  rw [mem_offsets]
  constructor
  · rintro ⟨x,y,rfl⟩ i
    have h := (x i).isLt
    have g := (y i).isLt
    unfold diff
    omega
  · intro h
    let x : Site d n := fun i => ⟨(-z i).toNat, by have := h i; omega⟩
    let y : Site d n := fun i => ⟨(z i).toNat, by have := h i; omega⟩
    refine ⟨x,y,?_⟩
    funext i
    simp only [diff,x,y]
    omega

def indexCode (d : ℕ) : Disp d → ℕ := (Countable.exists_injective_nat (Disp d)).choose

theorem code_injective (d : ℕ) : Function.Injective (indexCode d) :=
  (Countable.exists_injective_nat (Disp d)).choose_spec

def chosen (d n : ℕ) : Finset (Disp d) :=
  (offsets d n).filter (fun z => indexCode d z < indexCode d (-z))

abbrev Axis (d n : ℕ) := ↥(chosen d n)

def representative (d n : ℕ) (j : Axis d n) : Disp d := j.val

theorem rep_injective (d n : ℕ) : Function.Injective (representative d n) :=
  fun _ _ h => Subtype.ext h

theorem rep_lt (i : Axis d n) :
    indexCode d (representative d n i) < indexCode d (-representative d n i) :=
  (mem_filter.mp i.property).2

theorem rep_opposite (i j : Axis d n) : -representative d n i ≠ representative d n j := by
  intro e
  have h := rep_lt j
  rw [← e, neg_neg] at h
  exact (lt_asymm (rep_lt i) h)

theorem rep_pair (j : Axis d n) : ∃ x y : Site d n, x ≠ y ∧ diff x y = representative d n j := by
  obtain ⟨x,y,h⟩ := (mem_offsets j.val).mp (mem_filter.mp j.property).1
  refine ⟨x,y,?_,h⟩
  intro e
  have he : representative d n j = 0 := h.symm.trans ((diff_zero_iff x y).mpr e)
  exact rep_opposite j j (by rw [he,neg_zero])

theorem rep_cover (x y : Site d n) (h : x ≠ y) :
    ∃ j : Axis d n, diff x y = representative d n j ∨ diff x y = -representative d n j := by
  have he : indexCode d (diff x y) ≠ indexCode d (-diff x y) := by
    intro hcode
    have heq := code_injective d hcode
    apply h
    apply (diff_zero_iff x y).mp
    funext i
    have e := congrFun heq i
    change diff x y i = -diff x y i at e
    change diff x y i = 0
    omega
  rcases lt_or_gt_of_ne he with hl | hg
  · have hm := (mem_offsets (diff x y)).mpr ⟨x,y,rfl⟩
    exact ⟨⟨diff x y,mem_filter.mpr ⟨hm,hl⟩⟩,Or.inl rfl⟩
  · have hm := (mem_offsets (d := d) (n := n) (-diff x y)).mpr ⟨y,x,diff_symm x y⟩
    have hl : indexCode d (-diff x y) < indexCode d (- -diff x y) := by rwa [neg_neg]
    exact ⟨⟨-diff x y,mem_filter.mpr ⟨hm,hl⟩⟩,Or.inr (neg_neg _).symm⟩

theorem displacement_hull {k : ℕ} (hd : 1 ≤ d) (hn : 4 ≤ n) (hk : 2 ≤ k) (hs : k+2 ≤ n^d)
    (y : Axis d n → ℝ) :
    let φ := (k:ℝ)/(n:ℝ)^d
    y ∈ affineSpan ℝ (boxMap d n φ (representative d n) '' {p | Legal k φ p}) ↔
      2 * ∑ j, y j = -(φ*(1-φ)) :=
  box_affine_hull hd hn hk hs _ (rep_injective d n) rep_opposite rep_pair rep_cover y

theorem correct_displacements {k : ℕ} (hd : 1 ≤ d) (hn : 4 ≤ n) (hk : 2 ≤ k) (hs : k+2 ≤ n^d)
    (y : Axis d n → ℝ) :
    let φ := (k:ℝ)/(n:ℝ)^d
    y ∈ intrinsicInterior ℝ (boxMap d n φ (representative d n) '' {p | Legal k φ p}) →
      ∃ δ : ℝ, 0 < δ ∧ ∀ c : ℝ, 1-δ < c → c ≤ 1 →
      ∀ z : Axis d n → ℝ, 2 * ∑ j, z j = -(φ*(1-φ)) → ‖z‖ ≤ φ*(1-φ) →
      ∃ q, Legal k φ q ∧ c • boxMap d n φ (representative d n) q + (1-c) • z = y :=
  prescribed_covariance hd hn hk hs _ (rep_injective d n) rep_opposite rep_pair rep_cover y

theorem uniform_interior {k : ℕ} (hk : 2 ≤ k) (hs : k+2 ≤ n^d) :
    let φ := (k:ℝ)/(n:ℝ)^d
    boxMap d n φ (representative d n) (uniform k) ∈
      intrinsicInterior ℝ (boxMap d n φ (representative d n) '' {p | Legal k φ p}) := by
  intro φ
  have hc : Fintype.card (Site d n) = n^d := by simp [Site,Fintype.card_fun]
  have hu := uniform_legal (S := Site d n) (k := k) (by omega) (by omega)
  rw [hc,Nat.cast_pow] at hu
  exact (box_interior hk hs (representative d n) _).mpr
    ⟨uniform k,hu,uniform_positive (by omega),rfl⟩

#print axioms uniform_interior
#print axioms mem_offsets
#print axioms offsets_iff
#print axioms code_injective
#print axioms rep_injective
#print axioms rep_lt
#print axioms rep_opposite
#print axioms rep_pair
#print axioms rep_cover
#print axioms displacement_hull
#print axioms correct_displacements
end Paper1.Boxes
end
