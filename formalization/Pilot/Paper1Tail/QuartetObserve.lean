import Pilot.Paper1Tail.QuartetBudget
import Pilot.Paper1Tail.QuartetRequest

/-! A uniform polynomial tail with no loss from summing over all possible
partners. The site mark alone bounds the observation radius. -/
open MeasureTheory Paper1Full.Resampling Paper1Full.AnchorDensity Paper1Tail.Pairing
noncomputable section
namespace Paper1Tail.Request
set_option synthInstance.maxHeartbeats 140000
set_option maxHeartbeats 1200000
variable {d K : ℕ} {r : ℝ}

theorem mark_law (x : Grid d) :
    MeasurePreserving (fun ω : Fields d => ω.1.2 x) (source d) uniformMark := by
  haveI : IsProbabilityMeasure (law d) := by infer_instance
  haveI : IsProbabilityMeasure (inputs d) := by infer_instance
  have h₁ : MeasurePreserving Prod.fst (source d) (inputs d) :=
    ⟨measurable_fst,by rw [source,Measure.map_fst_prod,measure_univ,one_smul]⟩
  have h₂ : MeasurePreserving Prod.snd (inputs d) (iid uniformMark (Grid d)) :=
    ⟨measurable_snd,by rw [inputs,Measure.map_snd_prod,measure_univ,one_smul]⟩
  have h₃ : MeasurePreserving (fun f : Marks d => f x) (iid uniformMark (Grid d)) uniformMark :=
    ⟨measurable_pi_apply _,eval_law _ _⟩
  exact h₃.comp (h₂.comp h₁)

theorem mark_small (x : Grid d) {b : ℝ} (hb : 0 ≤ b) :
    (source d).real {ω | ω.1.2 x ∈ Set.Ico 0 b} ≤ b := by
  change (source d).real ((fun ω : Fields d => ω.1.2 x) ⁻¹' Set.Ico 0 b) ≤ b
  rw [(mark_law x).measureReal_preimage measurableSet_Ico.nullMeasurableSet]
  by_cases h : b ≤ 1
  · have hi : Set.Ico (0:ℝ) (0+b) ⊆ Set.Ico (0:ℝ) 1 := Set.Ico_subset_Ico le_rfl (by simpa using h)
    simpa using (interval_prob hb hi).le
  · exact (measureReal_mono (Set.subset_univ _)).trans (measureReal_univ_eq_one.le.trans (le_of_not_ge h))

theorem reach_tail (hd : 0 < d) (K : ℕ) (x : Grid d) (hr : 0 ≤ r) :
    (source d).real {ω | r < (reach hd K (ω.1.2 x):ℝ)} ≤ ((K:ℝ)+1)*20^d / (1+r)^d := by
  haveI : IsProbabilityMeasure (inputs d) := by infer_instance
  haveI : IsProbabilityMeasure (source d) := by infer_instance
  by_cases h : 11 ≤ r
  · have hs : {ω : Fields d | r < (reach hd K (ω.1.2 x):ℝ)} ⊆
        {ω | ω.1.2 x ∈ Set.Ico 0 ((K:ℝ)*20^d / (1+r)^d)} :=
      fun ω hw => reach_large hd (K:=K) (t:=ω.1.2 x) h hw
    refine (measureReal_mono hs).trans ?_
    exact (mark_small x (by positivity)).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith : (K:ℝ) ≤ K+1) (by positivity)) (by positivity))
  · refine (measureReal_mono (Set.subset_univ _)).trans (measureReal_univ_eq_one.le.trans ?_)
    rw [le_div_iff₀ (by positivity),one_mul]
    exact (pow_le_pow_left₀ (by positivity) (show 1+r ≤ 20 by linarith) d).trans
      (le_mul_of_one_le_left (by positivity) (by simp))

#print axioms mark_law
#print axioms mark_small
#print axioms reach_tail
end Paper1Tail.Request
end
