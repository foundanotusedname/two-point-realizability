import Pilot.Paper1Closure.InsideRow

/-! Absolute row sum of a uniformly filled remainder, and the full-box
cross-piece estimate under a general partition. -/
open Paper1Full.Resampling Finset
noncomputable section
namespace Paper1.Closure.Flow
variable {d : ℕ} {u v : Grid d} {P : Grid d → Finset (Grid d)} {φ : ℝ}

theorem row_abs (hp : 0 < φ) (hq : φ < 1) (hP : ∀ x, x ∈ P x)
    (hs : ∀ x y, y ∈ P x → P y = P x) (x : Grid d) (hn : 2 ≤ (P x).card)
    (hb : (boundarySize u v (P x):ℝ) ≤ min φ (1-φ) * (P x).card) :
    (∑' y, |uniformRow u v φ P x y|) = 2*(φ*(1-φ)) := by
  let F := uniformRow u v φ P x
  let D := P x ∪ interSites u v P x
  have hx : x ∈ D := mem_union_left _ (hP x)
  have hz (y) (hy : y ∉ D) : F y = 0 := by
    have h1 : y ∉ P x := fun h => hy (mem_union_left _ h)
    have h2 : y ∉ interSites u v P x := fun h => hy (mem_union_right _ h)
    simp only [F,uniformRow,inside,if_neg h1,outside_support hP hs x y h2,add_zero]
  have hsum : (∑ y ∈ D,F y) = 0 := (tsum_eq_sum hz).symm.trans (uniformRow_sum u v φ hP hs x hn)
  have hx' : F x = φ*(1-φ) := by simp [F,uniformRow,outside,inside,hP]
  have hne (y) (hy : y ∈ D.erase x) : |F y| = -F y :=
    abs_of_nonpos (uniformRow_sign hp hq (mem_erase.mp hy).1 hn hb).1
  change (∑' y, |F y|) = _
  rw [tsum_eq_sum (s:=D) (fun y hy => by rw [hz y hy,abs_zero]),← sum_erase_add _ _ hx,
    sum_congr rfl hne,sum_neg_distrib,hx',abs_of_nonneg (mul_nonneg hp.le (sub_nonneg.mpr hq.le))]
  rw [← sum_erase_add _ _ hx,hx'] at hsum
  linarith

theorem full_cross_abs (hP : ∀ x, x ∈ P x) (hs : ∀ x y, y ∈ P x → P y = P x) (x : Grid d)
    (n : ℕ) (hb : (boundarySize u v (P x):ℝ) = 4*(P x).card/n) :
    (∑' y, |outside u v P x y|) = 1/(3*(n:ℝ)) := by
  have hc : (0:ℝ) < (P x).card := by exact_mod_cast (card_pos.mpr ⟨x,hP x⟩)
  rw [outside_norm u v hP hs x,hb]
  by_cases hh : n = 0
  · simp [hh]
  · have hn : (n:ℝ) ≠ 0 := by exact_mod_cast hh
    field_simp
    ring

#print axioms row_abs
#print axioms full_cross_abs
end Paper1.Closure.Flow
end
