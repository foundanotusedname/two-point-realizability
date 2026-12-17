import Pilot.Paper1Tail.PlanarFill

/-! Transferring a finite row of count covariances to the lattice. The
number of cells is unrestricted. Only the row at the observed site is used. -/
open Finset Paper1Full.Resampling
noncomputable section
namespace Paper1Tail.PlanarFill
set_option maxHeartbeats 1600000
variable {d : ℕ} {owner : Grid d → Grid d} {cell : Grid d → Finset (Grid d)}
  {H : Grid d → Grid d → ℝ} {φ : ℝ} {x y a c : Grid d}

def entry (φ : ℝ) (owner : Grid d → Grid d) (cell : Grid d → Finset (Grid d))
    (H : Grid d → Grid d → ℝ) (x y : Grid d) : ℝ :=
  let a := owner x
  let c := owner y
  let n : ℝ := (cell a).card
  if x = y then φ*(1-φ) else if a = c then
    (H a a - n*(φ*(1-φ))) / (n*(n-1)) else H a c / (n*(cell c).card)

theorem inside_row (φ : ℝ) (H : Grid d → Grid d → ℝ)
    (hc : ∀ u b, u ∈ cell b ↔ owner u = b) (hx : owner x = a) (hn : 2 ≤ (cell a).card) :
    (∑ y ∈ cell a, entry φ owner cell H x y) = H a a / (cell a).card := by
  have hm := (hc x a).mpr hx
  let n := ((cell a).card:ℝ)
  let r := (H a a - n*(φ*(1-φ))) / (n*(n-1))
  have h0 : (1:ℝ) < n := by unfold n; exact_mod_cast (show 1 < (cell a).card from hn)
  have h1 := (zero_lt_one.trans h0).ne'
  have h2 := (sub_pos.mpr h0).ne'
  calc
    _ = ∑ y ∈ cell a, (r + if x = y then φ*(1-φ)-r else 0) := by
      apply sum_congr rfl
      intro y hy
      by_cases he : x = y
      · simp [entry,he]
      · simp only [entry,hx,(hc y a).mp hy,if_neg he,if_true,add_zero]
        rfl
    _ = n*r + (φ*(1-φ)-r) := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul]
      simp [hm,n]
    _ = H a a / n := by
      unfold r
      field_simp
      ring

theorem outside_row (φ : ℝ) (H : Grid d → Grid d → ℝ)
    (hc : ∀ u b, u ∈ cell b ↔ owner u = b) (hx : owner x = a)
    (hne : a ≠ c) (hn : (cell c).Nonempty) :
    (∑ y ∈ cell c, entry φ owner cell H x y) = H a c / (cell a).card := by
  have h1 : (0:ℝ) < (cell c).card := by exact_mod_cast card_pos.mpr hn
  calc
    _ = ∑ _y ∈ cell c, H a c / (((cell a).card:ℝ)*(cell c).card) := by
      apply sum_congr rfl
      intro y hy
      have he : x ≠ y := by intro h; subst y; exact hne (hx.symm.trans ((hc x c).mp hy))
      simp only [entry,hx,(hc y c).mp hy,if_neg he,if_neg hne]
    _ = _ := by rw [sum_const,nsmul_eq_mul,← div_div, mul_div_cancel₀ _ h1.ne']

theorem entry_supported (φ : ℝ) (cell : Grid d → Finset (Grid d))
    {D : Finset (Grid d)} (hx : owner x ∈ D) (ht : ∀ b, b ∉ D → H (owner x) b = 0)
    (hy : owner y ∉ D) : entry φ owner cell H x y = 0 := by
  have hn : owner x ≠ owner y := by intro h; exact hy (h ▸ hx)
  have he : x ≠ y := fun h => hn (congrArg owner h)
  simp [entry,he,hn,ht _ hy]

theorem entry_row (φ : ℝ) (hc : ∀ u b, u ∈ cell b ↔ owner u = b)
    (D : Finset (Grid d)) (hx : owner x ∈ D) (hn : 2 ≤ (cell (owner x)).card)
    (hh : ∀ b ∈ D, (cell b).Nonempty) (ht : ∀ b, b ∉ D → H (owner x) b = 0)
    (hz : ∑ b ∈ D, H (owner x) b = 0) : HasSum (entry φ owner cell H x) 0 := by
  have dis : Set.PairwiseDisjoint (↑D : Set (Grid d)) cell := by
    intro b _ c _ h
    exact Finset.disjoint_left.mpr fun y hb hc' => h (((hc y b).mp hb).symm.trans ((hc y c).mp hc'))
  have hsum : ∑ y ∈ D.biUnion cell, entry φ owner cell H x y = 0 := by
    rw [sum_biUnion dis]
    calc
      _ = ∑ b ∈ D, H (owner x) b / (cell (owner x)).card := by
        apply sum_congr rfl
        intro b hb
        by_cases he : owner x = b
        · subst b
          exact inside_row φ H hc rfl hn
        · exact outside_row φ H hc rfl he (hh _ hb)
      _ = 0 := by rw [← sum_div,hz,zero_div]
  rw [← hsum]
  apply hasSum_sum_of_ne_finset_zero
  intro y hy
  exact entry_supported φ cell hx ht (fun hb => hy (mem_biUnion.mpr ⟨owner y,hb,(hc y _).mpr rfl⟩))

theorem entry_range (φ : ℝ) (cell : Grid d → Finset (Grid d))
    {r : ℝ} (hd : ∀ x y, r < dist x y → owner x ≠ owner y)
    (hh : ∀ x y, r < dist x y → H (owner x) (owner y) = 0) (hxy : r < dist x y) :
    entry φ owner cell H x y = 0 := by
  have he : x ≠ y := fun he => (hd x y hxy) (congrArg owner he)
  simp [entry,he,hd x y hxy,hh x y hxy]

#print axioms inside_row
#print axioms outside_row
#print axioms entry_supported
#print axioms entry_row
#print axioms entry_range
end Paper1Tail.PlanarFill
end
