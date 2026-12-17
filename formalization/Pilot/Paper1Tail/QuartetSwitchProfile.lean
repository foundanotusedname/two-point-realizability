import Pilot.Paper1Tail.QuartetSwitchOpen

/-! Criteria for the covariance profile on a given symmetric enlargement.
The full off-diagonal support and zero sum follow from the simplex law. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1Full.AnchorDensity
open Paper1Full.Conservation Paper1Tail.Reserve Paper1Tail.Pairing
noncomputable section
namespace Paper1Tail.QuartetSwitch
variable {d : ℕ} {H : Type} [Fintype H]
set_option maxHeartbeats 1900000

def profile (S : Finset (Grid d)) (K : Grid d → ℝ) : Prop :=
  K 0 = 1/4 ∧ (∀ u, K (-u) = K u) ∧ (Function.support K).Finite ∧
    (∑' u, K u) = 0 ∧ (∀ u, u ≠ 0 → K u ≤ 0) ∧ (∀ a, K (unitVec a) < 0) ∧
    (∀ u, u ∈ S ↔ u ≠ 0 ∧ K u ≠ 0) ∧ (∀ u ∈ S, K u < 0)

theorem kernel_even [Nonempty H] [MeasurableSpace H] [MeasurableSingletonClass H]
    (D : Finset (Grid d)) (i : Fin d) (m : ℕ) (h : H → Grid d) (t : H → ℝ)
    (C : Grid d → ℝ) (he : ∀ u, C (-u) = C u) (u : Grid d) :
    kernel D i m h t C (-u) = kernel D i m h t C u := by
  have hb := baseRate_even D u
  unfold baseRate at hb
  rw [kernel,kernel,he,rewired_even]
  linarith

theorem profile_of_weights (K : Grid d → ℝ) (S : Finset (Grid d)) (f : H → Grid d)
    (hn : ∀ j, f j ≠ 0) (hd : ∀ j k, sameDir (f j) (f k) → j = k)
    (hS : ∀ u, u ∈ S ↔ ∃ j, sameDir u (f j)) (ha : ∀ a, unitVec a ∈ S)
    (hc : K 0 = 1/4) (he : ∀ u, K (-u) = K u) (hs : ∀ u, u ≠ 0 → u ∉ S → K u = 0)
    (q : stdSimplex ℝ H) (hp : ∀ j, 0 < q.val j) (hq : ∀ j, q.val j = -8 * K (f j)) :
    profile S K := by
  have h₀ : (0 : Grid d) ∉ S := by
    intro h
    obtain ⟨j,hj⟩ := (hS 0).mp h
    exact hn j ((dir_symm hj).elim id (by simp))
  have hx : S = univ.image (signed f) := by
    ext u
    rw [hS,mem_image]
    constructor
    · rintro ⟨j,hj|hj⟩
      · exact ⟨(j,true),mem_univ _,hj.symm⟩
      · exact ⟨(j,false),mem_univ _,hj.symm⟩
    · rintro ⟨⟨j,b⟩,_,rfl⟩
      cases b
      · exact ⟨j,Or.inr rfl⟩
      · exact ⟨j,Or.inl rfl⟩
  have hneg (u) (hu : u ∈ S) : K u < 0 := by
    obtain ⟨j,hj⟩ := (hS u).mp hu
    have hj' : K (f j) < 0 := by linarith [hp j,hq j]
    rcases hj with rfl|hj
    · exact hj'
    · rwa [hj,he]
  have hzero (u : Grid d) (hu : u ∉ insert 0 S) : K u = 0 :=
    hs u (fun e => hu (by rw [e]; simp)) (fun h => hu (mem_insert_of_mem h))
  refine ⟨hc,he,?_,?_,?_,fun a => hneg _ (ha a),?_,hneg⟩
  · exact (insert 0 S).finite_toSet.subset (fun u hu => Classical.byContradiction fun hh => hu (hzero u hh))
  · rw [tsum_eq_sum hzero,sum_insert h₀,hc,hx,sum_image (signed_injective f hn hd).injOn,
      Fintype.sum_prod_type]
    simp only [Fintype.sum_bool,signed,Bool.false_eq_true,if_true,if_false,he,Finset.sum_add_distrib]
    have hsum := q.property.2
    simp_rw [hq] at hsum
    rw [← Finset.mul_sum] at hsum
    linarith
  · intro u hu
    by_cases hu' : u ∈ S
    · exact (hneg u hu').le
    · exact (hs u hu hu').le
  · intro u
    exact ⟨fun hu => ⟨fun e => h₀ (e ▸ hu),(hneg u hu).ne⟩,
      fun ⟨hu,hv⟩ => Classical.byContradiction fun hh => hv (hs u hu hh)⟩

#print axioms profile
#print axioms kernel_even
#print axioms profile_of_weights
end Paper1Tail.QuartetSwitch
end
