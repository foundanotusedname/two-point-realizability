import Pilot.Paper1Tail.QuartetMergePair

/-! Integration under the two measure-preserving projections. -/
open MeasureTheory Paper1Full.Resampling Paper1Full.Conservation Paper1Tail.Request Paper1Tail.Pairing
open Paper1Tail.QuartetSpin Paper1Tail.QuartetSwitch Paper1Tail.Square
noncomputable section
namespace Paper1Tail.Merge
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 270000
variable {d K m : ℕ} {i j : Fin d} {A L : ℝ} {P : Grid d → ℝ} {H : Type} {h : H → Grid d}
variable [Fintype H] [Nonempty H] [MeasurableSpace H] [MeasurableSingletonClass H]

theorem merged_integral (hd : 0 < d) (hij : i ≠ j) (hl : 200000 ≤ L)
    (hp : ∀ u, P u ≠ 0 → L ≤ ‖u‖) (hm : ∀ k, h k ∈ box d m) (h₀ : ∀ k, h k ≠ 0)
    (h₁ : ∀ k, h k ≠ unitVec i) (h₂ : ∀ k, h k ≠ -unitVec i)
    (K : ℕ) (A : ℝ) (t : H → ℝ) {u : Grid d} (hu : u ≠ 0) :
    (∫ w, mergedPair i j K A L P m h t u w ∂jointLaw (indexLaw H) d) =
      (∫ w in active i j, reservedPair i j K A L P u w ∂source d) +
      ∫ w, signedPair (key (tiles i j) i m h t) (sign (tiles i j) i m h t) 0 u (switchView w)
        ∂jointLaw (indexLaw H) d := by
  haveI : IsProbabilityMeasure (switchLaw d H) := by infer_instance
  have hr : MeasurePreserving requestView (jointLaw (indexLaw H) d) (source d) := request_preserving _ _
  have hs : MeasurePreserving switchView (jointLaw (indexLaw H) d) (switchLaw d H) := switch_preserving _ _
  have ha := (reserved_integrable hd hij hl hp K A u).indicator (active_meas hij)
  have hb := signedPair_integrable (switchLaw d H) (key_meas hm h₀ h₁ h₂ (D:=tiles i j) (t:=t))
    (sign_meas hm h₀ h₁ h₂ (D:=tiles i j) (t:=t)) (sign_values (tiles i j) i m h t) 0 u
  have ha' := (hr.integrable_comp ha.aestronglyMeasurable).mpr ha
  have hb' := (hs.integrable_comp hb.aestronglyMeasurable).mpr hb
  have he := ha.aestronglyMeasurable
  rw [← hr.map_eq] at he
  have hi := integral_map hr.measurable.aemeasurable he
  rw [hr.map_eq,integral_indicator (active_meas hij)] at hi
  simp_rw [merged_split hd hij hl hp hm h₀ h₁ h₂ K A t hu]
  exact (integral_add ha' hb').trans (congrArg (· + _) hi.symm)

#print axioms merged_integral
end Paper1Tail.Merge
end
