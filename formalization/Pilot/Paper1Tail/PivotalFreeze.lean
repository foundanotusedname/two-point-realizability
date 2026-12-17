import Pilot.Paper1Tail.PivotalTransport
import Pilot.Paper1Boxes.FiniteRead

/-! Almost sure termination at each site. The event that the final output is
one has a countable, measurable description, even on exceptional inputs. -/
open MeasureTheory Finset Filter Paper1Full.Resampling Paper1Full.Conservation Paper1.Boxes
open scoped Classical Topology
noncomputable section
namespace Paper1Tail.Pivotal
variable {d : ℕ} {φ : ℝ}

theorem scale_decay (hd : 0 < d) :
    Tendsto (fun k => (4:ℝ)^d / (scale k:ℝ)^d) atTop (𝓝 0) := by
  have hh : Tendsto (fun k => (scale k:ℝ)) atTop atTop := by
    have h := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).comp
      (tendsto_add_atTop_nat 1)
    simpa [scale,Function.comp_def] using h
  exact tendsto_const_nhds.div_atTop ((tendsto_pow_atTop hd.ne').comp hh)

theorem binary_or_pending (hφ : 0 ≤ φ ∧ φ ≤ 1) (ω : Field d) (k : ℕ) (x : Grid d) :
    binary (loads φ ω k x) ∨ ω ∈ pending φ k x := by
  have h := loads_range hφ ω k x
  rcases h.1.eq_or_lt with he|he
  · exact Or.inl (Or.inl he.symm)
  rcases h.2.eq_or_lt with hf|hf
  · exact Or.inl (Or.inr hf)
  exact Or.inr ⟨he,hf⟩

theorem terminates (hd : 0 < d) (hφ : 0 ≤ φ ∧ φ ≤ 1) (x : Grid d) :
    ∀ᵐ ω ∂source d, ∃ k, binary (loads φ ω k x) := by
  rw [ae_iff,← measureReal_eq_zero_iff (measure_ne_top _ _)]
  refine le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds (scale_decay hd) ?_) measureReal_nonneg
  refine Eventually.of_forall fun k => le_trans (measureReal_mono ?_) (pending_bound hφ k x)
  intro ω hω
  exact (binary_or_pending hφ ω (k+1) x).resolve_left (fun h => hω ⟨k+1,h⟩)

def output (φ : ℝ) (x : Grid d) (ω : Field d) : Bool := decide (∃ k, loads φ ω k x = 1)

theorem output_measurable (φ : ℝ) (x : Grid d) : Measurable (output φ x) := by
  have hm : MeasurableSet {ω : Field d | ∃ k, loads φ ω k x = 1} := by
    rw [Set.setOf_exists]
    exact MeasurableSet.iUnion fun k =>
      ((measurable_pi_apply x).comp (loads_measurable φ k)) (measurableSet_singleton 1)
  apply measurable_to_countable'
  rintro (_|_)
  · simpa [output,Set.preimage,Set.compl_setOf] using hm.compl
  · simpa [output,Set.preimage] using hm

theorem output_shift (φ : ℝ) (ω : Field d) (x b : Grid d) :
    output φ (b+x) ω = output φ x (shift b ω) := by simp only [output,loads_shift]

theorem output_frozen (hφ : 0 ≤ φ ∧ φ ≤ 1) (ω : Field d) (x : Grid d) {k : ℕ}
    (hk : binary (loads φ ω k x)) : (bit (output φ x ω) : ℝ) = loads φ ω k x := by
  rcases hk with h|h
  · have hn : ¬ ∃ j, loads φ ω j x = 1 := by
      rintro ⟨j,hj⟩
      rcases le_total j k with hjk|hkj
      · exact zero_ne_one (h.symm.trans ((loads_frozen hφ ω hjk x (Or.inr hj)).trans hj))
      · exact one_ne_zero (hj.symm.trans ((loads_frozen hφ ω hkj x (Or.inl h)).trans h))
    simp [output,hn,bit,h]
  · have he : ∃ j, loads φ ω j x = 1 := ⟨k,h⟩
    simp [output,he,bit,h]

theorem output_local (hφ : 0 ≤ φ ∧ φ ≤ 1) {ω : Field d} {k : ℕ}
    (hk : binary (loads φ ω k 0)) (ω' : Field d) (hh : ∀ u ∈ box d (4*2^k), ω u = ω' u) :
    output φ 0 ω = output φ 0 ω' := by
  have he := loads_local φ ω ω' k 0 (fun u hu => by simpa using hh u hu)
  have hb : binary (loads φ ω' k 0) := he ▸ hk
  have ht := (output_frozen hφ ω 0 hk).trans (he.trans (output_frozen hφ ω' 0 hb).symm)
  cases ha : output φ 0 ω <;> cases hc : output φ 0 ω' <;> simp [ha,hc,bit] at ht ⊢

theorem output_finitary (hd : 0 < d) (hφ : 0 ≤ φ ∧ φ ≤ 1) :
    Readable (source d) (output φ 0) := by
  refine ⟨fun b => output_measurable φ 0 (measurableSet_singleton b),?_⟩
  filter_upwards [terminates hd hφ 0] with ω hω
  obtain ⟨k,hk⟩ := hω
  exact ⟨box d (4*2^k),output_local hφ hk⟩

#print axioms scale_decay
#print axioms binary_or_pending
#print axioms terminates
#print axioms output_measurable
#print axioms output_shift
#print axioms output_frozen
#print axioms output_local
#print axioms output_finitary
end Paper1Tail.Pivotal
end
