import Pilot.Paper2Full.RadialCompactMoment
import Pilot.Paper2Full.RadialCountCutoffs
import Pilot.Paper2Full.RadialConsequences

/-! Simultaneous count cutoffs for randomly translated finite repulsive
Gibbs samples. The cutoffs can be chosen before the interaction index,
box size and potential. The family is realized by the explicit pressure construction. -/
open Set Metric Filter MeasureTheory Paper3.PoissonMarked Paper2.FiniteGNZ Paper2.Period
open scoped ENNReal Topology ContDiff Classical
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 2500000
variable {d m : ℕ}

def countWindow (d n : ℕ) : Set (Space d) := closedBall 0 ((n:ℝ)+1)

theorem uniform_local_bounds {r : ℝ} (hr : 0 < r) {C : ℝ≥0∞} (hc : C ≠ ∞)
    {ε : ℝ≥0∞} (he : ε ≠ 0) :
    ∃ L : ℕ → ℕ, (∀ n, 0 < L n) ∧
      MeasurableSet {ξ : Measure (Space d) | ∀ n, ξ (countWindow d n) < (L n:ℝ≥0∞)} ∧
      ∀ (A : Matrix (Fin d) (Fin d) ℝ), IsUnit A.det → ∀ M : ℕ, 0 < M →
        ∀ (P : Measure (Box (Space d))) [IsProbabilityMeasure P],
        (∀ a : Space d, (∫⁻ x, (localN (ball a r) x.2 : ℝ≥0∞)^4 ∂P) ≤ C) →
        observedLaw A M P {ξ | ∀ n, ξ (countWindow d n) < (L n:ℝ≥0∞)}ᶜ < ε := by
  let I := {Q : Measure (Measure (Space d)) // ∃ (A : Matrix (Fin d) (Fin d) ℝ) (M : ℕ)
    (P : Measure (Box (Space d))), IsUnit A.det ∧ 0 < M ∧ IsProbabilityMeasure P ∧
    (∀ a : Space d, (∫⁻ x, (localN (ball a r) x.2 : ℝ≥0∞)^4 ∂P) ≤ C) ∧ Q = observedLaw A M P}
  have hb (n : ℕ) : ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ i : I, (∫⁻ ξ, (ξ (countWindow d n))^4 ∂i.val) ≤ B := by
    have hk : IsCompact (countWindow d n) := isCompact_closedBall _ _
    obtain ⟨B,hB,hbound⟩ := uniform_compact_fourth hk hr hc
    refine ⟨B,hB,?_⟩
    rintro ⟨Q,A,M,P,ha,hm,hp,hp',rfl⟩
    haveI : IsProbabilityMeasure P := hp
    exact hbound A ha M hm P hp'
  obtain ⟨L,hl,hmeas,hbound⟩ := count_cutoffs (fun i : I => i.val) (countWindow d)
    (fun _ => measurableSet_closedBall) hb he
  refine ⟨L,hl,hmeas,?_⟩
  intro A ha M hm P hp h
  exact hbound ⟨_,A,M,P,ha,hm,hp,h,rfl⟩

theorem gibbs_local_bounds [Nonempty (Fin d)] [Nonempty (Fin m)]
    {V : Matrix (Fin d) (Fin d ⊕ Fin m) ℝ} (hv : generic V)
    {ε : ℝ≥0∞} (he : ε ≠ 0) :
    ∃ L : ℕ → ℕ, (∀ n, 0 < L n) ∧
      MeasurableSet {ξ : Measure (Space d) | ∀ n, ξ (countWindow d n) < (L n:ℝ≥0∞)} ∧
      ∀ η : ℝ, 0 < η → ∀ᶠ j : ℕ in atTop, ∃ v : Space d → ℝ,
        ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ (∀ x, v x ∈ Icc 0 (10*(j:ℝ)^2)) ∧
        (∀ x y, ‖x‖ = ‖y‖ → v x = v y) ∧
        (∀ x, ‖x‖ ≤ j → (j:ℝ)⁻¹ ≤ infDist ‖x‖ (DistSet V) → v x = 10*(j:ℝ)^2) ∧
        ∀ M : ℕ, 0 < M →
          let s := latticeBox (basis V) M
          let P := law (volume.restrict s) (ENNReal.ofReal (Real.exp ((j:ℝ)^2))) (fun _ => 1) (repulsion v)
          let Q := observedLaw (basis V) M P
          IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
          (m:ℝ) / |(basis V).det| - η < (∫⁻ x, (x.1:ℝ≥0∞) ∂P).toReal / (volume s).toReal ∧
          Q {ξ | ∀ n, ξ (countWindow d n) < (L n:ℝ≥0∞)}ᶜ < ε := by
  obtain ⟨b,hb,_,hj⟩ := simultaneous_estimates hv
  let c := volume (ball (0 : Space d) (b/6))
  have hf : c ≠ (⊤ : ℝ≥0∞) := measure_ball_lt_top.ne
  have hc : 1 + 8*c^2 + 6*c^3 + c^4 ≠ (⊤ : ℝ≥0∞) := by
    refine ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
      ⟨ENNReal.one_ne_top, ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top hf)⟩,
        ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top hf)⟩, ENNReal.pow_ne_top hf⟩
  obtain ⟨L,hl,hmeas,hbound⟩ := uniform_local_bounds (d:=d) (show 0 < b/6 by positivity) hc he
  have ha : IsUnit (basis V).det := prefix_invertible V hv
  refine ⟨L,hl,hmeas,?_⟩
  intro η hη
  filter_upwards [hj η hη] with j h
  obtain ⟨_,v,hv',hs,hh,hr,hbad,_,_,hbox⟩ := h
  refine ⟨v,hv',hs,hh,hr,hbad,?_⟩
  intro M hm
  obtain ⟨hp,_,hd,hmom⟩ := hbox M hm
  let P := law (volume.restrict (latticeBox (basis V) M))
    (ENNReal.ofReal (Real.exp ((j:ℝ)^2))) (fun _ => 1) (repulsion v)
  haveI : IsProbabilityMeasure P := hp
  exact ⟨hp,observed_probability _ ha hm P,hd,hbound _ ha M hm P hmom⟩

#print axioms uniform_local_bounds
#print axioms gibbs_local_bounds
end Paper2.Selection
end
