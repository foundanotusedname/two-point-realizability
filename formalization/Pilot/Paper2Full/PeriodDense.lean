import Mathlib

/-!
# Countable determining families for compactly supported kernels

Work in the range of restriction from the actual test class. This avoids
extending arbitrary functions at the boundary of a compact set. The result
applies to both signed kernels and the nonnegative kernels of Laplace tests.
-/

open Set TopologicalSpace Metric
noncomputable section
namespace Paper2.Period

set_option maxHeartbeats 1800000
variable {E : Type} [NormedAddCommGroup E] [SecondCountableTopology E] [ProperSpace E]

theorem dense_on_window {K : Set E} (hK : IsCompact K) (P : (E → ℝ) → Prop) (hP : P 0) :
    ∃ G : ℕ → E → ℝ,
      (∀ j, Continuous (G j) ∧ HasCompactSupport (G j) ∧ P (G j)) ∧
      ∀ f : E → ℝ, Continuous f → P f → (∀ x, x ∉ K → f x = 0) →
        ∀ ε : ℝ, 0 < ε → ∃ j, (∀ x ∈ K, |f x - G j x| ≤ ε) ∧ (∀ x, x ∉ K → G j x = 0) := by
  classical
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let A := {f : E → ℝ // Continuous f ∧ P f ∧ ∀ x, x ∉ K → f x = 0}
  let r (a : A) : C(↥K,ℝ) := ⟨fun x => a.val x.val, a.property.1.comp continuous_subtype_val⟩
  let a0 : A := ⟨0,continuous_zero,hP,fun _ _ => rfl⟩
  haveI : Nonempty (Set.range r) := ⟨⟨r a0,Set.mem_range_self a0⟩⟩
  obtain ⟨u,hu⟩ := TopologicalSpace.exists_dense_seq (Set.range r)
  have hs (j : ℕ) : ∃ a : A, r a = (u j).val := (u j).property
  choose g hg using hs
  refine ⟨fun j => (g j).val,?_,?_⟩
  · intro j
    refine ⟨(g j).property.1,?_,(g j).property.2.1⟩
    apply hK.of_isClosed_subset (isClosed_tsupport _)
    exact closure_minimal (fun x hx => Classical.byContradiction fun hn =>
      hx ((g j).property.2.2 x hn)) hK.isClosed
  · intro f hf hp hz ε hε
    let a : A := ⟨f,hf,hp,hz⟩
    obtain ⟨j,hj⟩ := Metric.denseRange_iff.mp hu ⟨r a,Set.mem_range_self a⟩ ε hε
    change dist (r a) (u j).val < ε at hj
    rw [← hg j] at hj
    refine ⟨j,?_,(g j).property.2.2⟩
    intro x hx
    rw [← Real.dist_eq]
    exact (ContinuousMap.dist_apply_le_dist (f := r a) (g := r (g j)) ⟨x,hx⟩).trans hj.le

theorem covering_family (P : (E → ℝ) → Prop) (hP : P 0) :
    ∃ (G : ℕ → ℕ → E → ℝ) (H : ℕ → E → ℝ),
      (∀ n j, Continuous (G n j) ∧ HasCompactSupport (G n j) ∧ P (G n j)) ∧
      (∀ n, Continuous (H n) ∧ HasCompactSupport (H n) ∧ (∀ x, 0 ≤ H n x)) ∧
      ∀ f : E → ℝ, Continuous f → HasCompactSupport f → P f →
        ∃ n, ∀ ε : ℝ, 0 < ε → ∃ j, ∀ x, |f x - G n j x| ≤ H n x * ε := by
  classical
  let K (n : ℕ) := Metric.closedBall (0 : E) (n : ℝ)
  have hk (n : ℕ) : IsCompact (K n) := isCompact_closedBall _ _
  choose G hG happrox using fun n => dense_on_window (hk n) P hP
  have hmaj (n : ℕ) : ∃ H : E → ℝ, Continuous H ∧ HasCompactSupport H ∧
      (∀ x, 0 ≤ H x) ∧ (∀ x ∈ K n, H x = 1) := by
    obtain ⟨H,hH,_,hs,h0⟩ := exists_continuous_one_zero_of_isCompact (hk n) isClosed_empty
      (disjoint_empty _)
    exact ⟨H,H.continuous,hs,fun x => (h0 x).1,fun _ hx => hH hx⟩
  choose H hH hs h0 h1 using hmaj
  refine ⟨G,H,hG,fun n => ⟨hH n,hs n,h0 n⟩,?_⟩
  intro f hf hfc hp
  obtain ⟨R,hR⟩ := hfc.isBounded.subset_closedBall 0
  obtain ⟨n,hn⟩ := exists_nat_gt R
  have hsupp : tsupport f ⊆ K n := hR.trans (Metric.closedBall_subset_closedBall hn.le)
  have hz (x : E) (hx : x ∉ K n) : f x = 0 :=
    Classical.byContradiction fun h => hx (hsupp (subset_tsupport f h))
  refine ⟨n,fun ε hε => ?_⟩
  obtain ⟨j,hj,hj0⟩ := happrox n f hf hp hz ε hε
  refine ⟨j,fun x => ?_⟩
  by_cases h : x ∈ K n
  · rw [h1 n x h,one_mul]
    exact hj x h
  · rw [hz x h,hj0 x h,sub_self,abs_zero]
    exact mul_nonneg (h0 n x) hε.le

#print axioms dense_on_window
#print axioms covering_family

end Paper2.Period
