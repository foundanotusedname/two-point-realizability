import Pilot.Paper1Closure.Regularize

/-! Strict negativity holds at every nonzero displacement of a uniform box. -/
open Paper1.Boxes Finset
noncomputable section
namespace Paper1.Closure
variable {d n k : ℕ}

theorem negative_pair (hk : 2 ≤ k) (hs : k+2 ≤ n^d) (x y : Site d n) (h : x ≠ y) :
    avg (uniform k) (fun X => occ x X * occ y X) - ((k:ℝ)/(n:ℝ)^d)^2 < 0 := by
  have hc : Fintype.card (Site d n) = n^d := by simp [Site,Fintype.card_fun]
  have hh := uniform_pair_cov (k:=k) (by omega) (by omega) h
  rw [hc,Nat.cast_pow] at hh
  rw [hh]
  have h1 : (1:ℝ) < (n:ℝ)^d := by exact_mod_cast (show 1 < n^d by omega)
  have hk' : (k:ℝ) < (n:ℝ)^d := by exact_mod_cast (show k < n^d by omega)
  have h0 : (0:ℝ) < (n:ℝ)^d := by linarith
  have hp : 0 < (k:ℝ)/(n:ℝ)^d := div_pos (by exact_mod_cast (show 0 < k by omega)) h0
  have hq : (k:ℝ)/(n:ℝ)^d < 1 := (div_lt_one h0).mpr hk'
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hp (sub_pos.mpr hq))) (by linarith)

theorem negative_rep (hk : 2 ≤ k) (hs : k+2 ≤ n^d) (j : Axis d n) :
    boxMap d n ((k:ℝ)/(n:ℝ)^d) (representative d n) (uniform k) j < 0 := by
  obtain ⟨x,y,hxy,he⟩ := rep_pair j
  have hn : representative d n j ≠ 0 := fun z => hxy ((diff_zero_iff x y).mp (he.trans z))
  rw [coordinate_formula _ (box_uniform hk hs)]
  have hpo : (0:ℝ) < (n:ℝ)^d := by exact_mod_cast (show 0 < n^d by omega)
  apply div_neg_of_neg_of_pos _ hpo
  let f := fun i l : Site d n => if diff i l = representative d n j then
    avg (uniform k) (fun X => occ i X * occ l X) - ((k:ℝ)/(n:ℝ)^d)^2 else 0
  have hle (i l : Site d n) : f i l ≤ 0 := by
    unfold f
    split
    next e => exact (negative_pair hk hs i l (fun h => hn (e.symm.trans ((diff_zero_iff i l).mpr h)))).le
    next => exact le_rfl
  refine sum_neg' (fun i _ => sum_nonpos (fun l _ => hle i l)) ⟨x,mem_univ x,?_⟩
  refine sum_neg' (fun l _ => hle x l) ⟨y,mem_univ y,?_⟩
  rw [if_pos he]
  exact negative_pair hk hs x y hxy

theorem step_offset (hn : 2 ≤ n) (i : Fin d) :
    step i 1 ≠ 0 ∧ step i 1 ∈ offsets d n := by
  constructor
  · intro h
    have he := congrFun h i
    simp [step] at he
  · rw [offsets_iff]
    intro j
    unfold step
    split <;> omega

#print axioms negative_pair
#print axioms negative_rep
#print axioms step_offset
end Paper1.Closure
end
