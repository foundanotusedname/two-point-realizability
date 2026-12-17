import Pilot.Paper2Full.PeriodTuple

/-!
# Growth of compactly supported factorial observations

Only tuples of locations in the given finite observation window can
contribute. In particular, second order tests grow at most quadratically
with the number of visible points.
-/

open Set
noncomputable section
namespace Paper2.Period

set_option maxHeartbeats 1400000

variable {d k : Type} [Fintype d] [Fintype k]

theorem observable_bound {X S : Set (d → ℝ)} (hfin : (X ∩ S).Finite)
    {f : (k → d → ℝ) → ℝ} (hs : ∀ y, f y ≠ 0 → ∀ i, y i ∈ S)
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ y, |f y| ≤ C) :
    |observable f X| ≤ ((hfin.toFinset.card : ℝ) ^ Fintype.card k) * C := by
  classical
  let W := hfin.toFinset
  let B := Finset.univ.image (fun y : k → ↥W => fun i => (y i).val)
  let G (y : k → d → ℝ) := if Function.Injective y ∧ (∀ i, y i ∈ X) then f y else 0
  have hz (y : k → d → ℝ) (hy : y ∉ B) : G y = 0 := by
    unfold G
    split_ifs with h
    · by_contra hn
      have hm (i : k) : y i ∈ W := hfin.mem_toFinset.mpr ⟨h.2 i, hs y hn i⟩
      exact hy (Finset.mem_image.mpr ⟨fun i => ⟨y i, hm i⟩, Finset.mem_univ _, rfl⟩)
    · rfl
  have hg (y : k → d → ℝ) : |G y| ≤ C := by
    unfold G
    split_ifs
    · exact hf y
    · simpa using hC
  have hcard : B.card ≤ W.card ^ Fintype.card k := by
    refine Finset.card_image_le.trans ?_
    simp [Fintype.card_fun]
  change |∑' y, G y| ≤ _
  rw [tsum_eq_sum hz]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (s := B) (fun y _ => hg y)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ hC
  exact_mod_cast hcard

theorem second_observable_bound {X S : Set (d → ℝ)} (hfin : (X ∩ S).Finite)
    {f : (Fin 2 → d → ℝ) → ℝ} (hs : ∀ y, f y ≠ 0 → ∀ i, y i ∈ S)
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ y, |f y| ≤ C) :
    |observable f X| ≤ C * (hfin.toFinset.card : ℝ) ^ 2 := by
  simpa only [Fintype.card_fin, mul_comm C] using observable_bound hfin hs hC hf

#print axioms observable_bound
#print axioms second_observable_bound

end Paper2.Period
