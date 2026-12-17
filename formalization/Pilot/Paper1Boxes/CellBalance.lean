import Pilot.Paper1Boxes.CellPacking
import Pilot.Paper1Boxes.CellTransfer

/-! Summing the site divergence inside the actual greedy cells counts only
ordered transfers across their boundaries. The residue of each ordered flow
specifies a disjoint transfer table. -/
open Finset Paper1Full.Resampling Paper1.Boxes.Greedy Paper1.Boxes.Transfer
open scoped Classical
noncomputable section
namespace Paper1.Boxes.Balance
set_option maxHeartbeats 1500000
variable {d q r s : ℕ} {w : Tape d}

abbrev Flow (d q : ℕ) := Grid d → Grid d → ZMod q

def between (r : ℕ) (w : Tape d) (f : Flow d q) (b c : Grid d) : ZMod q :=
  ∑ x ∈ cell r w b, ∑ y ∈ cell r w c, f x y

def unitDivergence (f : Flow d q) :=
  (∀ x y, y-x ∉ square d 1 → f x y = 0) ∧
  ∀ x, ∑ y ∈ ball x (square d 1), (f x y - f y x) = 1

theorem cell_disjoint (h : ∀ x, (options r w x).Nonempty) {b c : Grid d} (hne : b ≠ c) :
    Disjoint (cell r w b) (cell r w c) := by
  apply disjoint_left.mpr
  intro x hb hc
  exact hne (((cell_iff h b x).mp hb).symm.trans ((cell_iff h c x).mp hc))

theorem site_balance (h : ∀ x, (options r w x).Nonempty) {f : Flow d q} (hf : unitDivergence f)
    {b x : Grid d} (hx : x ∈ cell r w b) :
    ∑ c ∈ nearby r w b, ∑ y ∈ cell r w c, (f x y - f y x) = 1 := by
  have hd : Set.PairwiseDisjoint (↑(nearby r w b) : Set (Grid d)) (cell r w) :=
    fun _ _ _ _ hne => cell_disjoint h hne
  rw [← sum_biUnion hd,← hf.2 x]
  symm
  apply sum_subset
  · intro y hy
    have hxy := adjacent h ((ball_iff _ _ _).mp hy)
    rw [(cell_iff h b x).mp hx] at hxy
    exact mem_biUnion.mpr ⟨_,hxy,(cell_iff h _ _).mpr rfl⟩
  · intro y _ hy
    rw [ball_iff] at hy
    have hn : x-y ∉ square d 1 := fun h' => hy (by simpa using square_neg h')
    rw [hf.1 x y hy,hf.1 y x hn,sub_zero]

theorem cell_balance (h : ∀ x, (options r w x).Nonempty) {f : Flow d q} (hf : unitDivergence f)
    (b : Grid d) :
    ((cell r w b).card : ZMod q) = ∑ c ∈ (nearby r w b).erase b,
      (between r w f b c - between r w f c b) := by
  let z (c : Grid d) := between r w f b c - between r w f c b
  have he : ∑ c ∈ (nearby r w b).erase b, z c = ∑ c ∈ nearby r w b, z c := by
    by_cases hb : b ∈ nearby r w b
    · have hz : z b = 0 := sub_self _
      simpa only [hz,add_zero] using sum_erase_add _ z hb
    · rw [erase_eq_of_not_mem hb]
  change _ = ∑ c ∈ (nearby r w b).erase b, z c
  rw [he]
  have hz (c : Grid d) : z c = ∑ x ∈ cell r w b, ∑ y ∈ cell r w c, (f x y - f y x) := by
    unfold z between
    simp_rw [sum_sub_distrib]
    congr 1
    exact sum_comm
  simp_rw [hz]
  rw [sum_comm]
  calc
    _ = ∑ _x ∈ cell r w b, (1:ZMod q) := by simp
    _ = _ := sum_congr rfl (fun _ hx => (site_balance h hf hx).symm)

def amount (r : ℕ) (w : Tape d) (f : Flow d q) (b c : Grid d) := (between r w f b c).val

theorem amount_balance [NeZero q] (h : ∀ x, (options r w x).Nonempty)
    {f : Flow d q} (hf : unitDivergence f) (b : Grid d) :
    ((cell r w b).card : ZMod q) = ∑ c ∈ (nearby r w b).erase b,
      ((amount r w f b c : ZMod q) - (amount r w f c b : ZMod q)) := by
  simpa only [amount,ZMod.natCast_zmod_val] using cell_balance h hf b

#print axioms Flow
#print axioms between
#print axioms unitDivergence
#print axioms cell_disjoint
#print axioms site_balance
#print axioms cell_balance
#print axioms amount
#print axioms amount_balance
end Paper1.Boxes.Balance
end
