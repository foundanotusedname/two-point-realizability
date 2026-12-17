import Pilot.Paper1Tail.PlanarPromotion

/-! The first failed promotion is a measurable stopping level. Every
completion agreeing up through the first failure gives the same answer. -/
open MeasureTheory Finset Filter Paper1Phase.FluxReal Paper1Full.Resampling
open scoped Classical
noncomputable section
namespace Paper1Tail.Planar
attribute [local instance] Paper1Phase.FluxReal.uniform_prob
variable {I : Type} (i : ℕ → I) (s : ℕ → Finset I) (w : ℕ → I → ℝ)

def fails (n : ℕ) (ω : ℕ → ℝ) := ω n ∉ promoted (i n) (s n) (w n)

def firstExit (ω : ℕ → ℝ) := if h : ∃ n, fails i s w n ω then Nat.find h else 0

theorem firstExit_le {ω : ℕ → ℝ} {n : ℕ} (h : fails i s w n ω) : firstExit i s w ω ≤ n := by
  have hx : ∃ k, fails i s w k ω := ⟨n,h⟩
  rw [firstExit,dif_pos hx]
  exact Nat.find_min' hx h

theorem firstExit_spec {ω : ℕ → ℝ} (h : ∃ n, fails i s w n ω) :
    fails i s w (firstExit i s w ω) ω := by
  rw [firstExit,dif_pos h]
  exact Nat.find_spec h

theorem firstExit_local {ω ω' : ℕ → ℝ} (h : ∃ n, fails i s w n ω)
    (he : ∀ k ≤ firstExit i s w ω, ω k = ω' k) : firstExit i s w ω' = firstExit i s w ω := by
  have h₁ := firstExit_spec i s w h
  unfold fails at h₁
  rw [he _ le_rfl] at h₁
  have h₂ := firstExit_le i s w (ω:=ω') (n:=firstExit i s w ω) h₁
  have h₃ := firstExit_spec i s w (ω:=ω') ⟨_,h₁⟩
  unfold fails at h₃
  rw [← he _ h₂] at h₃
  exact le_antisymm h₂ (firstExit_le i s w h₃)

theorem exit_subset (j : ℕ) : {ω | j ≤ firstExit i s w ω} ⊆ survives i s w j := by
  intro ω hω k hk
  exact Classical.byContradiction fun h => (not_lt.mpr ((show j ≤ firstExit i s w ω from hω).trans
    (firstExit_le i s w (n:=k) h))) (mem_range.mp hk)

variable [MeasurableSpace I] [MeasurableSingletonClass I]

theorem firstExit_meas : Measurable (firstExit i s w) := by
  have hf (j) : MeasurableSet {ω | fails i s w j ω} :=
    (show Measurable (fun ω : ℕ → ℝ => ω j) from measurable_pi_apply j) (promoted_meas (i j) (s j) (w j)).compl
  have hm : MeasurableSet {ω | ∃ j, fails i s w j ω} := by
    rw [Set.setOf_exists]
    exact MeasurableSet.iUnion hf
  apply measurable_to_countable'
  intro n
  have he : {ω | firstExit i s w ω = n} =
      ({ω | fails i s w n ω} ∩ ⋂ j : ℕ, ⋂ _ : j < n, {ω | fails i s w j ω}ᶜ) ∪
      ({ω | ∃ j, fails i s w j ω}ᶜ ∩ {ω | 0 = n}) := by
    ext ω
    simp only [Set.mem_union,Set.mem_inter_iff,Set.mem_setOf_eq,Set.mem_iInter,Set.mem_compl_iff]
    by_cases h : ∃ j, fails i s w j ω
    · simp only [firstExit,dif_pos h,h,not_true_eq_false,false_and,or_false]
      exact Nat.find_eq_iff h
    · have hh : ¬fails i s w n ω := fun hn => h ⟨n,hn⟩
      simp [firstExit,h,hh]
  change MeasurableSet {ω | firstExit i s w ω = n}
  rw [he]
  exact ((hf n).inter (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    (hf j).compl)).union (hm.compl.inter (by by_cases h : 0 = n <;> simp [h]))

variable [DecidableEq I] (a : ℕ → ℝ) (ha : ∀ k, 0 < a k) (hi : ∀ k, i k ∈ s k)
  (hw : ∀ k, ∀ j ∈ s k, 0 ≤ w k j) (hx : ∀ k, w k (i k) = a k)
  (ht : ∀ k, ∑ j ∈ s k, w k j = a (k+1)) {c B : ℝ} (hc : 0 < c) (hB : 0 < B)
  (hu : a 0 ≤ 64*c*B^2) (hl : ∀ j, c*(B*100^j)^2 ≤ a j)
include ha hi hw hx ht hc hB hu hl

theorem exit_bound (j : ℕ) : (iid uniform ℕ).real {ω | j ≤ firstExit i s w ω} ≤ 64 * penalty j := by
  refine (measureReal_mono (exit_subset i s w j)).trans ?_
  rw [survives_law i s w a ha hi hw hx ht]
  exact area_decay hc hB j hu (hl j)

theorem exits_ae : ∀ᵐ ω ∂iid uniform ℕ, ∃ n, fails i s w n ω := by
  rw [ae_iff,← measureReal_eq_zero_iff (measure_ne_top _ _)]
  have hd := (penalty_sum.summable.mul_left (64:ℝ)).tendsto_atTop_zero
  refine le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds hd ?_) measureReal_nonneg
  refine Eventually.of_forall fun j => le_trans (b:=(iid uniform ℕ).real (survives i s w j)) (measureReal_mono ?_) ?_
  · intro ω hω k _
    exact Classical.byContradiction fun h => hω ⟨k,h⟩
  · rw [survives_law i s w a ha hi hw hx ht]
    exact area_decay hc hB j hu (hl j)

#print axioms firstExit_le
#print axioms firstExit_spec
#print axioms firstExit_local
#print axioms exit_subset
#print axioms firstExit_meas
#print axioms exit_bound
#print axioms exits_ae
end Paper1Tail.Planar
end
