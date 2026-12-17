import Pilot.Paper1Closure.L1Topology
import Pilot.Paper1Closure.RealClosure

/-! Paper 1, theorem on real densities and closure, in the norm topology. -/
open MeasureTheory Paper1Full.Resampling Paper1.Boxes Paper1.Boxes.OldGroups
noncomputable section
namespace Paper1.Closure
variable {d : ℕ} {φ : ℝ}

theorem l1_closure (hd : 2 ≤ d) (hp : 0 < φ) (hq : φ < 1) :
    hyperuniformSet d φ = closure (finitarySet d φ) := by
  refine Set.Subset.antisymm ?_ (closure_subset_hyperuniform d φ)
  intro C hC
  exact (mem_closure_finitary C).mpr (real_forward hd hp hq hC)

theorem real_nonempty (hd : 2 ≤ d) (hp : 0 < φ) (hq : φ < 1) :
    ∃ (D : SequenceSpace d) (ν : Measure (Field d)), D ∈ finitarySet d φ ∧
      D ∈ hyperuniformSet d φ ∧ BinaryLaw φ D ν ∧
      (∀ z, z ≠ 0 → D z ≤ 0) ∧ (∀ i : Fin d, D (axis d i.val) < 0) := by
  obtain ⟨D,hD,hn,hs⟩ := JoinedInput.real_signs hd hp hq
  have h := finitary_hyperuniform hD
  obtain ⟨ν,hν⟩ := h.2.2
  exact ⟨⟨D,sequence_mem h.1⟩,ν,hD,h,hν,hn,hs⟩

theorem l1_quantitative (hd : 2 ≤ d) (hp : 0 < φ) (hq : φ < 1)
    (C : SequenceSpace d) (hc : C ∈ hyperuniformSet d φ) {n : ℕ}
    (hn : 8/min φ (1-φ) ≤ (n:ℝ)) {η : ℝ} (hη : 0 < η) :
    ∃ D ∈ finitarySet d φ, dist C D ≤ error φ C n η := by
  obtain ⟨D,hD,hbound⟩ := Refined.real_estimate hd hp hq (C:=C) hc hn hη
  let E : SequenceSpace d := ⟨D,sequence_mem hD.2.1⟩
  refine ⟨E,hD,?_⟩
  rw [sequence_distance]
  exact hbound

theorem l1_first_moment (hd : 2 ≤ d) (hp : 0 < φ) (hq : φ < 1)
    (C : SequenceSpace d) (hc : C ∈ hyperuniformSet d φ)
    (hm : Summable (fun h => radius h * |C h|)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 8/min φ (1-φ) ≤ (n:ℝ) →
      ∃ D ∈ finitarySet d φ, dist C D ≤ K / Real.sqrt n := by
  obtain ⟨K,hK,he⟩ := approximation_rate hd hp hq (C:=C) hc hm
  refine ⟨K,hK,fun n hn => ?_⟩
  obtain ⟨D,hD,hbound⟩ := he n hn
  let E : SequenceSpace d := ⟨D,sequence_mem hD.2.1⟩
  refine ⟨E,hD,?_⟩
  rw [sequence_distance]
  exact hbound

theorem sequence_norm (C : SequenceSpace d) : ‖C‖ = ∑' z, |C z| := by
  rw [← dist_zero_right,dist_comm,sequence_distance]
  simp

/-- Theorem on real densities and closure, with the constants in the
published estimate displayed in the statement. The membership in the
finitary set supplies an iid input and a locally readable binary output. -/
theorem real_density_and_closure (hd : 2 ≤ d) (hp : 0 < φ) (hq : φ < 1) :
    (∃ (D : SequenceSpace d) (ν : Measure (Field d)), D ∈ finitarySet d φ ∧
      D ∈ hyperuniformSet d φ ∧ BinaryLaw φ D ν ∧
      (∀ z, z ≠ 0 → D z ≤ 0) ∧ (∀ i : Fin d, D (axis d i.val) < 0)) ∧
    hyperuniformSet d φ = closure (finitarySet d φ) ∧
    (∀ C ∈ hyperuniformSet d φ, ∀ n : ℕ, 8/min φ (1-φ) ≤ (n:ℝ) → ∀ η : ℝ, 0 < η →
      let b := ∑' z, (1-window n z)*|C z|
      let t := b + 1/(3*(n:ℝ))
      ∃ D ∈ finitarySet d φ, ‖D - C‖ ≤
        3*b + 4/min φ (1-φ) * Real.sqrt (‖C‖*t) + t + 2*Real.sqrt (t/(n:ℝ)^d) +
        1/(3*(n:ℝ)) + η*(2*(φ*(1-φ))+‖C‖)) ∧
    (∀ C ∈ hyperuniformSet d φ, Summable (fun h => radius h * |C h|) →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 8/min φ (1-φ) ≤ (n:ℝ) →
        ∃ D ∈ finitarySet d φ, ‖D - C‖ ≤ K / Real.sqrt n) := by
  refine ⟨real_nonempty hd hp hq,l1_closure hd hp hq,?_,?_⟩
  · intro C hc n hn η hη b t
    obtain ⟨D,hD,he⟩ := l1_quantitative hd hp hq C hc hn hη
    refine ⟨D,hD,?_⟩
    rw [← dist_eq_norm,dist_comm,sequence_norm C]
    exact he
  · intro C hc hm
    obtain ⟨K,hK,h⟩ := l1_first_moment hd hp hq C hc hm
    refine ⟨K,hK,fun n hn => ?_⟩
    obtain ⟨D,hD,he⟩ := h n hn
    refine ⟨D,hD,?_⟩
    rw [← dist_eq_norm,dist_comm]
    exact he

#print axioms sequence_norm
#print axioms real_density_and_closure
#print axioms l1_quantitative
#print axioms l1_first_moment
#print axioms l1_closure
#print axioms real_nonempty
end Paper1.Closure
end
