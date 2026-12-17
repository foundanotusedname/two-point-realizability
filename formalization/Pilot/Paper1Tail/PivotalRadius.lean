import Pilot.Paper1Tail.PivotalFreeze

/-! The first frozen value determines both the output and the stopping
radius on all completions of the observed box. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1Full.RiskSummability
open scoped Classical
noncomputable section
namespace Paper1Tail.Pivotal
variable {d : ℕ} {φ : ℝ}

def finished (φ : ℝ) (k : ℕ) (ω : Field d) := binary (loads φ ω k 0)

theorem finished_measurable (φ : ℝ) (k : ℕ) : MeasurableSet {ω : Field d | finished φ k ω} := by
  have hh := (measurable_pi_apply (0 : Grid d)).comp (loads_measurable φ k)
  exact (hh (measurableSet_singleton 0)).union (hh (measurableSet_singleton 1))

def stop (φ : ℝ) (ω : Field d) := if h : ∃ k, finished φ k ω then Nat.find h else 0

def radius (φ : ℝ) (ω : Field d) : ℕ := 4 * 2 ^ stop φ ω

theorem stop_le {ω : Field d} {k : ℕ} (h : finished φ k ω) : stop φ ω ≤ k := by
  have hh : ∃ j, finished φ j ω := ⟨k,h⟩
  rw [stop,dif_pos hh]
  exact Nat.find_min' hh h

theorem stop_finished {ω : Field d} (h : ∃ k, finished φ k ω) : finished φ (stop φ ω) ω := by
  rw [stop,dif_pos h]
  exact Nat.find_spec h

theorem stop_measurable (φ : ℝ) : Measurable (stop (d:=d) φ) := by
  have hm : MeasurableSet {ω : Field d | ∃ j, finished φ j ω} := by
    rw [Set.setOf_exists]
    exact MeasurableSet.iUnion (finished_measurable φ)
  apply measurable_to_countable'
  intro n
  have he : {ω : Field d | stop φ ω = n} =
      ({ω | finished φ n ω} ∩ ⋂ j : ℕ, ⋂ _ : j < n, {ω | finished φ j ω}ᶜ) ∪
      ({ω | ∃ j, finished φ j ω}ᶜ ∩ {ω | 0 = n}) := by
    ext ω
    simp only [Set.mem_union,Set.mem_inter_iff,Set.mem_setOf_eq,Set.mem_iInter,Set.mem_compl_iff]
    by_cases h : ∃ j, finished φ j ω
    · simp only [stop,dif_pos h,h,not_true_eq_false,false_and,or_false]
      exact Nat.find_eq_iff h
    · have hh : ¬finished φ n ω := fun hf => h ⟨n,hf⟩
      simp [stop,h,hh]
  change MeasurableSet {ω : Field d | stop φ ω = n}
  rw [he]
  exact ((finished_measurable φ n).inter (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    (finished_measurable φ j).compl)).union (hm.compl.inter (by by_cases h : 0 = n <;> simp [h]))

theorem radius_measurable (φ : ℝ) : Measurable (radius (d:=d) φ) :=
  (measurable_of_countable (fun k : ℕ => (4:ℕ)*2^k)).comp (stop_measurable φ)

theorem radius_certifies (hd : 0 < d) (hφ : 0 ≤ φ ∧ φ ≤ 1) :
    ∀ᵐ ω ∂source d, ∀ ω', (∀ i ∈ box d (radius φ ω), ω i = ω' i) →
      output φ 0 ω = output φ 0 ω' ∧ radius φ ω = radius φ ω' := by
  filter_upwards [terminates hd hφ 0] with ω hh
  intro ω' he
  have hs := stop_finished (φ:=φ) (ω:=ω) hh
  have hm (j) (hj : j ≤ stop φ ω) : finished φ j ω ↔ finished φ j ω' := by
    have hle : 4*2^j ≤ radius φ ω := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by decide) hj)
    unfold finished
    rw [loads_local φ ω ω' j 0 (fun u hu => by simpa using he _ (box_mono hle hu))]
  have hb := (hm _ le_rfl).mp hs
  have h1 := stop_le hb
  have h2 := stop_le ((hm _ h1).mpr (stop_finished ⟨_,hb⟩))
  exact ⟨output_local hφ hs ω' he,congrArg (fun k => (4:ℕ)*2^k) (le_antisymm h2 h1)⟩

theorem radius_dyadic (d : ℕ) (hφ : 0 ≤ φ ∧ φ ≤ 1) (k : ℕ) :
    (source d).real {ω | 4*scale k < radius φ ω} ≤ (4:ℝ)^d / (scale k:ℝ)^d := by
  refine (measureReal_mono ?_).trans (pending_bound hφ k (0 : Grid d))
  intro ω hω
  refine (binary_or_pending hφ ω (k+1) 0).resolve_left fun hf => ?_
  exact not_le_of_gt hω (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by decide)
    (stop_le (φ:=φ) (ω:=ω) (k:=k+1) hf)))

#print axioms finished_measurable
#print axioms stop_le
#print axioms stop_finished
#print axioms stop_measurable
#print axioms radius_measurable
#print axioms radius_certifies
#print axioms radius_dyadic
end Paper1Tail.Pivotal
end
