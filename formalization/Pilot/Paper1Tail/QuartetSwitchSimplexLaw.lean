import Pilot.Paper1Tail.QuartetSwitchRepresentatives

/-! A normalized finite signed kernel at density one-half gives the
probability simplex on any finite symmetric enlargement of its support. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1Full.AnchorDensity
open Paper1Full.Conservation Paper1Tail.Reserve Paper1Tail.Pairing
open scoped Classical
noncomputable section
namespace Paper1Tail.QuartetSwitch
variable {d : ℕ} {H : Type} [Fintype H]
set_option maxHeartbeats 1800000

def disp (i : Fin d) (h : H → Grid d) : Option H → Grid d
  | none => unitVec i
  | some j => h j

def signed (f : H → Grid d) (p : H × Bool) := if p.2 then f p.1 else -f p.1

omit [Fintype H] in
theorem signed_injective (f : H → Grid d) (hn : ∀ j, f j ≠ 0)
    (hd : ∀ j k, sameDir (f j) (f k) → j = k) : Function.Injective (signed f) := by
  have he (j) : f j ≠ -f j := by
    intro e
    apply hn j
    ext k
    have hk := congrFun e k
    simp only [Pi.neg_apply,Pi.zero_apply] at hk ⊢
    omega
  rintro ⟨j,b⟩ ⟨k,c⟩ h
  cases b <;> cases c <;> simp only [signed,Bool.false_eq_true,if_false,if_true,neg_inj] at h
  · rw [hd j k (Or.inl h)]
  · have h' : j = k := hd j k (Or.inr (by rw [← h,neg_neg]))
    subst k
    exact (he j h.symm).elim
  · have h' := hd j k (Or.inr h)
    subst k
    exact (he j h).elim
  · rw [hd j k (Or.inl h)]

theorem simplex_law (C : Grid d → ℝ) (S : Finset (Grid d)) (f : H → Grid d)
    (hn : ∀ j, f j ≠ 0) (hd : ∀ j k, sameDir (f j) (f k) → j = k)
    (hS : ∀ u, u ∈ S ↔ ∃ j, sameDir u (f j)) (hc : C 0 = 1/4)
    (he : ∀ u, C (-u) = C u) (hle : ∀ u, u ≠ 0 → C u ≤ 0)
    (hs : ∀ u, u ≠ 0 → u ∉ S → C u = 0) (hm : ∑' u, C u = 0) :
    (fun j => -8 * C (f j)) ∈ stdSimplex ℝ H := by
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
  have hz : ∑' u, C u = ∑ u ∈ insert 0 S, C u :=
    tsum_eq_sum fun u hu => hs u (fun e => hu (by rw [e]; simp)) (fun h => hu (mem_insert_of_mem h))
  rw [hz,sum_insert h₀,hc,hx,sum_image (signed_injective f hn hd).injOn,
    Fintype.sum_prod_type] at hm
  simp only [Fintype.sum_bool,signed,Bool.false_eq_true,if_true,if_false,he,Finset.sum_add_distrib] at hm
  refine ⟨fun j => mul_nonneg_of_nonpos_of_nonpos (by norm_num) (hle _ (hn j)),?_⟩
  rw [← Finset.mul_sum]
  linarith

#print axioms disp
#print axioms signed
#print axioms signed_injective
#print axioms simplex_law
end Paper1Tail.QuartetSwitch
end
