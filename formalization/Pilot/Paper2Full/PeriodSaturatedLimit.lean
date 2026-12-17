import Pilot.Paper2Full.PeriodOrbitTests
import Pilot.Paper2Full.PeriodClusterRange
import Pilot.Paper2Full.SaturationExpectation

/-!
# Expectations of saturated stationary limits and selection intervals

At a fixed template it suffices to identify subsequential limits of the
expectations by stationary laws at the maximal packing intensity. The
interval estimate then follows from saturation on the full compact orbit.
-/

open Set Matrix MeasureTheory Filter Topology Paper2.Saturation
noncomputable section
namespace Paper2.Period

set_option maxHeartbeats 2200000
variable {d m : ℕ} {k : Type} [Fintype k] [Nonempty (Fin d)] [Nonempty (Fin m)]
  {V : Matrix (Fin d) (Fin d ⊕ Fin m) ℝ}
  {Ω : Type} [MeasurableSpace Ω]

theorem saturated_test_interval (hv : generic V) {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Set (Fin d → ℝ)} (hZ : Measurable (fun z => Measure.count.restrict (X z)))
    (hp : ∀ v : Fin d → ℝ, P.map (fun z => (Measure.count.restrict (X z)).map (v + ·)) =
      P.map (fun z => Measure.count.restrict (X z)))
    (hsupp : ∀ᵐ z ∂P, supported V (X z))
    (he : intensity P (fun z => Measure.count.restrict (X z)) = density V)
    {f : (k → Fin d → ℝ) → ℝ} (hf : Continuous f) (hs : HasCompactSupport f)
    {G : ℝ → ℝ} (hG : Continuous G) :
    Integrable (fun z => G (observable f (X z))) P ∧
      ∀ a b, (∀ Q : Orientation (Fin d), average (rotated f Q) G V ∈ Icc a b) →
        (∫ z, G (observable f (X z)) ∂P) ∈ Icc a b := by
  obtain ⟨hi,A,hA,B,hB,_,ht⟩ := saturation_expectation hv hZ hp hsupp he
    (fun S => G (observable f S)) (hG.comp_continuousOn (continuous_orbit_factorial hv hf hs))
  refine ⟨hi,?_⟩
  intro a b h
  have hm := phaseMean_interval hv f G h
  exact ⟨(hm A hA).1.trans ht.1,ht.2.trans (hm B hB).2⟩

theorem nearRange_saturated (hv : generic V)
    {f : (k → Fin d → ℝ) → ℝ} (hf : Continuous f) (hs : HasCompactSupport f)
    {G : ℝ → ℝ} (hG : Continuous G) {b : ℕ → ℝ}
    (hc : ∀ i : ℕ → ℕ, StrictMono i →
      ∃ (j : ℕ → ℕ) (P : ProbabilityMeasure Ω) (X : Ω → Set (Fin d → ℝ)),
        StrictMono j ∧ Measurable (fun z => Measure.count.restrict (X z)) ∧
        (∀ v : Fin d → ℝ, (P : Measure Ω).map (fun z => (Measure.count.restrict (X z)).map (v + ·)) =
          (P : Measure Ω).map (fun z => Measure.count.restrict (X z))) ∧
        (∀ᵐ z ∂(P : Measure Ω), supported V (X z)) ∧
        intensity (P : Measure Ω) (fun z => Measure.count.restrict (X z)) = density V ∧
        Tendsto (fun n => b (i (j n))) atTop
          (𝓝 (∫ z, G (observable f (X z)) ∂(P : Measure Ω)))) :
    nearRange (fun Q => average (rotated f Q) G V) b := by
  obtain ⟨A,B,hAB⟩ := test_phase_extrema hv hf hs hG
  apply nearRange_of_clusters ⟨_,_,hAB⟩
  intro i hi
  obtain ⟨j,P,X,_,hZ,hp,hsupp,he,ht⟩ := hc i hi
  exact ⟨j,_,ht,(saturated_test_interval hv hZ hp hsupp he hf hs hG).2⟩

#print axioms saturated_test_interval
#print axioms nearRange_saturated

end Paper2.Period
