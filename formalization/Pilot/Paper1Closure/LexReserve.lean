import Pilot.Paper1Closure.Spill
import Mathlib.Data.Finset.Sort

/-! Select the first complete tiles by the lexicographic order of their
lower corners relative to the center. -/
open Finset Paper1Full.Resampling Paper1.Boxes.Greedy Paper1.Boxes.OldGroups
open Paper1.Closure.Flow Paper1.Closure.Voronoi
noncomputable section
namespace Paper1.Closure.Tiling
variable {d n a r : ℕ} {w : Tape d} {A D : Finset (Grid d)} {c : Grid d} {α η : ℝ}

def sortedCorners (c : Grid d) (D : Finset (Grid d)) :=
  (D.image (fun b => toLex (b-c))).sort (· ≤ ·)

def lexFirst (c : Grid d) (D : Finset (Grid d)) (k : ℕ) :=
  ((sortedCorners c D).take k).toFinset.image (fun t => ofLex t + c)

theorem lex_sub (c : Grid d) (D : Finset (Grid d)) (k : ℕ) : lexFirst c D k ⊆ D := by
  intro x hx
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
  have hm : z ∈ sortedCorners c D := List.mem_of_mem_take (List.mem_toFinset.mp hz)
  obtain ⟨b,hb,rfl⟩ := mem_image.mp ((mem_sort (· ≤ ·)).mp hm)
  simpa using hb

theorem lex_card (c : Grid d) {D : Finset (Grid d)} {k : ℕ} (hk : k ≤ D.card) :
    (lexFirst c D k).card = k := by
  have hin : Function.Injective (fun b => toLex (b-c)) := by
    intro b e h
    exact sub_left_inj.mp (congrArg ofLex h)
  have hout : Function.Injective (fun t : Lex (Grid d) => ofLex t + c) := by
    intro b e h
    exact congrArg toLex (add_right_cancel h)
  have hn : (sortedCorners c D).Nodup := sort_nodup _ _
  rw [lexFirst,card_image_of_injective _ hout,List.toFinset_card_of_nodup (hn.sublist (List.take_sublist _ _)),
    List.length_take,sortedCorners,length_sort,card_image_of_injective _ hin,min_eq_left hk]

theorem lex_shift (u c : Grid d) (D : Finset (Grid d)) (k : ℕ) :
    lexFirst (u+c) (D.image (fun b => u+b)) k = (lexFirst c D k).image (fun b => u+b) := by
  have he : sortedCorners (u+c) (D.image (fun b => u+b)) = sortedCorners c D := by
    simp only [sortedCorners,image_image,Function.comp_def,add_sub_add_left_eq_sub]
  rw [lexFirst,he,lexFirst,image_image]
  apply image_congr
  intro t _
  simp only [Function.comp_apply]
  abel

def moved (α : ℝ) (n : ℕ) (c : Grid d) (A : Finset (Grid d)) :=
  lexFirst c (full n c A) (reserve α (n^d) (rest n c A).card)

def leftover (α : ℝ) (n : ℕ) (c : Grid d) (A : Finset (Grid d)) :=
  spill n c A (moved α n c A)

theorem leftover_control (hd : 2 ≤ d) (hα : 0 < α) (hη : 0 < η) (hn : 8/α ≤ (n:ℝ))
    (hw : ∀ q, (available r w q).Nonempty) (hc : centers (ball d r) w c)
    (ha : 4*(d:ℤ)*(a:ℤ)^2 ≤ (r:ℤ)^2)
    (hb : (1+8/α)*(2*d*((n^d:ℕ):ℝ)*(2*(r:ℝ)+1)^(d-1)) + ((n^d:ℕ):ℝ) ≤
      min η (1/2)*(2*(a:ℝ)+1)^d) :
    let G := region r w c
    let R := leftover α n c G
    (R.card:ℝ) ≤ η*G.card ∧ (boundarySize (axis d 0) (axis d 1) R:ℝ) ≤ α*R.card := by
  intro G R
  have hn' : 0 < n := by exact_mod_cast (lt_of_lt_of_le (by positivity : (0:ℝ) < 8/α) hn)
  obtain ⟨hl,hu⟩ := scale_reserve hn' hα hη hw hc ha hb
  have hD : moved α n c G ⊆ full n c G := lex_sub _ _ _
  exact ⟨hu _ hD (lex_card c hl),spill_feasible hd hα hn hD (lex_card c hl)⟩

#print axioms sortedCorners
#print axioms lexFirst
#print axioms lex_sub
#print axioms lex_card
#print axioms lex_shift
#print axioms moved
#print axioms leftover
#print axioms leftover_control
end Paper1.Closure.Tiling
end
