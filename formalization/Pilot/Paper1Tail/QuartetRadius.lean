import Pilot.Paper1Tail.QuartetEdges
import Pilot.Paper1Tail.QuartetLocal
import Pilot.Paper1Tail.PivotalThreshold

/-! Stop at the first non-active stage, using stage zero for reserved sites.
The radius has a bound at all real thresholds and is certified on every completion. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1Full.Conservation
open Paper1Full.AnchorDensity Paper1Full.RiskSummability Paper1Tail.Reserve
open Paper1Tail.Pivotal (scale scale_pos)
open scoped Classical
noncomputable section
namespace Paper1Tail.Pairing
variable {d : ℕ} (D : Finset (Grid d))

def leftPool (k : ℕ) (ω : Sample d) := active D ω k 0 ≠ true

theorem leftPool_measurable (k : ℕ) : MeasurableSet {ω : Sample d | leftPool D k ω} :=
  (survives_meas D k 0).compl

def stopRound (ω : Sample d) := if h : ∃ k, leftPool D k ω then Nat.find h else 0

def readRadius (ω : Sample d) : ℕ := 4 * 2 ^ stopRound D ω

theorem stopRound_le {ω : Sample d} {k : ℕ} (h : leftPool D k ω) : stopRound D ω ≤ k := by
  have hh : ∃ j, leftPool D j ω := ⟨k,h⟩
  rw [stopRound,dif_pos hh]
  exact Nat.find_min' hh h

theorem stopRound_left {ω : Sample d} (h : ∃ k, leftPool D k ω) : leftPool D (stopRound D ω) ω := by
  rw [stopRound,dif_pos h]
  exact Nat.find_spec h

theorem stopRound_measurable : Measurable (stopRound D) := by
  have hm : MeasurableSet {ω : Sample d | ∃ j, leftPool D j ω} := by
    rw [Set.setOf_exists]
    exact MeasurableSet.iUnion (leftPool_measurable D)
  apply measurable_to_countable'
  intro n
  have he : {ω : Sample d | stopRound D ω = n} =
      ({ω | leftPool D n ω} ∩ ⋂ j : ℕ, ⋂ _ : j < n, {ω | leftPool D j ω}ᶜ) ∪
      ({ω | ∃ j, leftPool D j ω}ᶜ ∩ {ω | 0 = n}) := by
    ext ω
    simp only [Set.mem_union,Set.mem_inter_iff,Set.mem_setOf_eq,Set.mem_iInter,Set.mem_compl_iff]
    by_cases h : ∃ j, leftPool D j ω
    · simp only [stopRound,dif_pos h,h,not_true_eq_false,false_and,or_false]
      exact Nat.find_eq_iff h
    · have hh : ¬leftPool D n ω := fun hf => h ⟨n,hf⟩
      simp [stopRound,h,hh]
  change MeasurableSet {ω : Sample d | stopRound D ω = n}
  rw [he]
  exact ((leftPool_measurable D n).inter (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    (leftPool_measurable D j).compl)).union (hm.compl.inter (by by_cases h : 0 = n <;> simp [h]))

theorem readRadius_measurable : Measurable (readRadius D) :=
  (measurable_of_countable (fun k : ℕ => (4:ℕ)*2^k)).comp (stopRound_measurable D)

theorem readRadius_tail {t : ℝ} (ht : 0 ≤ t) :
    (law d).real {ω | t < (readRadius D ω:ℝ)} ≤ (36:ℝ)^d/(1+t)^d := by
  refine Pivotal.dyadic_to_real d (fun r => (law d).real {ω | r < (readRadius D ω:ℝ)}) ?_ ?_ ?_ ht
  · intro a b hab
    exact measureReal_mono (fun _ h => lt_of_le_of_lt hab h)
  · intro a _
    exact (measureReal_mono (Set.subset_univ _)).trans_eq measureReal_univ_eq_one
  · intro k
    refine (measureReal_mono ?_).trans (survival_bound D k 0)
    intro ω h
    change 4 * (scale k : ℝ) < (readRadius D ω : ℝ) at h
    have hh : 4 * scale k < readRadius D ω := by exact_mod_cast h
    change active D ω (k+1) 0 = true
    by_contra hne
    exact not_le_of_gt hh (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by decide)
      (stopRound_le D (ω:=ω) (k:=k+1) hne)))

theorem stop_certifies (hD : D ⊆ box d 1) {ω : Sample d} (hh : ∃ k, leftPool D k ω)
    (ω' : Sample d) (he : ∀ i ∈ box d (readRadius D ω), ω i = ω' i) :
    stopRound D ω = stopRound D ω' := by
  have hs := stopRound_left D hh
  have hm (j) (hj : j ≤ stopRound D ω) : leftPool D j ω ↔ leftPool D j ω' := by
    have hle : 4*2^j ≤ readRadius D ω := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by decide) hj)
    unfold leftPool
    rw [active_local hD ω ω' j 0 (fun u hu => by simpa using he _ (box_mono hle hu))]
  have hb := (hm _ le_rfl).mp hs
  have h1 := stopRound_le D hb
  have h2 := stopRound_le D ((hm _ h1).mpr (stopRound_left D ⟨_,hb⟩))
  exact le_antisymm h2 h1

#print axioms leftPool_measurable
#print axioms stopRound_le
#print axioms stopRound_left
#print axioms stopRound_measurable
#print axioms readRadius_measurable
#print axioms readRadius_tail
#print axioms stop_certifies
end Paper1Tail.Pairing
end
