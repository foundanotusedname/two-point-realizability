import Pilot.Paper2Full.RadialShift
import Pilot.Paper2Full.RadialCollision

/-! Fix the interaction before taking the volume limit. Realizing the
moment assumptions by the explicit repulsive law keeps the density bound
and the translation tests on the same sequence of finite boxes. -/
open Set Metric Filter MeasureTheory Paper3.PoissonMarked Paper2.WindowGNZ Paper2.FiniteGNZ Paper2.Period
open scoped Classical ENNReal Topology ContDiff
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 2600000
variable {d m : ℕ} [Nonempty (Fin d)] [Nonempty (Fin m)]

theorem gibbs_observation_limit {V : Matrix (Fin d) (Fin d ⊕ Fin m) ℝ} (hv : generic V)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ j : ℕ in atTop, ∃ v : Space d → ℝ,
      ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ (∀ x, v x ∈ Icc 0 (10*(j:ℝ)^2)) ∧
      (∀ x y, ‖x‖ = ‖y‖ → v x = v y) ∧
      (∀ x, ‖x‖ ≤ j → (j:ℝ)⁻¹ ≤ infDist ‖x‖ (DistSet V) → v x = 10*(j:ℝ)^2) ∧
      (∀ x, (j:ℝ)+1 ≤ ‖x‖ ∨ infDist ‖x‖ (DistSet V) ≤ (j:ℝ)⁻¹/3 → v x = 0) ∧
      let A := basis V
      let s := fun n : ℕ => latticeBox A (n+1)
      let P := fun n => law (volume.restrict (s n)) (ENNReal.ofReal (Real.exp ((j:ℝ)^2)))
        (fun _ => 1) (repulsion v)
      (∀ n, IsProbabilityMeasure (P n) ∧ (m:ℝ)/|A.det| - η <
        (∫⁻ x, (x.1:ℝ≥0∞) ∂P n).toReal/(volume (s n)).toReal) ∧
      (∃ (a : ℝ) (C : ℝ≥0∞), 0 < a ∧ C ≠ (⊤ : ℝ≥0∞) ∧ ∀ n, ∀ y : Space d,
        (∫⁻ x, (localN (ball y a) x.2:ℝ≥0∞)^4 ∂P n) ≤ C) ∧
      ∃ (Q : Measure (Listings d)) (ψ : ℕ → ℕ), IsProbabilityMeasure Q ∧ StrictMono ψ ∧
        (∀ᵐ u ∂Q, ∃ S : Set (Space d), S.Countable ∧ readListing u = Measure.count.restrict S) ∧
        (∀ᵐ u ∂Q, IsLocallyFiniteMeasure (readListing u)) ∧ IsProbabilityMeasure (Q.map readListing) ∧
        ∀ F : Measure (Space d) → ℝ, Measurable F →
          Continuous (fun ξ : LocalConfig d => F ξ.val) → (∃ B, ∀ ξ, |F ξ| ≤ B) →
          Tendsto (fun n => ∫ ξ, F ξ ∂observedLaw A (ψ n+1) (P (ψ n))) atTop
            (𝓝 (∫ ξ, F ξ ∂Q.map readListing)) ∧
          ∀ w : Space d, (∫ ξ, F (ξ.map (fun z => w+z)) ∂Q.map readListing) =
            ∫ ξ, F ξ ∂Q.map readListing := by
  obtain ⟨b,hb,_,hj⟩ := simultaneous_estimates hv
  let c := volume (ball (0 : Space d) (b/6))
  have hf : c ≠ (⊤ : ℝ≥0∞) := measure_ball_lt_top.ne
  have hc : 1 + 8*c^2 + 6*c^3 + c^4 ≠ (⊤ : ℝ≥0∞) := by
    refine ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
      ⟨ENNReal.one_ne_top, ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top hf)⟩,
        ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top hf)⟩, ENNReal.pow_ne_top hf⟩
  have ha : IsUnit (basis V).det := prefix_invertible V hv
  filter_upwards [hj η hη] with j h
  obtain ⟨_,v,hv',hs,hh,hr,hbad,hzero,_,hbox⟩ := h
  refine ⟨v,hv',hs,hh,hr,hbad,hzero,?_⟩
  let A := basis V
  let s := fun n : ℕ => latticeBox A (n+1)
  let P := fun n => law (volume.restrict (s n)) (ENNReal.ofReal (Real.exp ((j:ℝ)^2)))
    (fun _ => 1) (repulsion v)
  haveI hp : ∀ n, IsProbabilityMeasure (P n) := fun n => (hbox _ (Nat.succ_pos n)).1
  refine ⟨fun n => ⟨hp n,(hbox _ (Nat.succ_pos n)).2.2.1⟩,
    ⟨b/6,_,by positivity,hc,fun n => (hbox _ (Nat.succ_pos n)).2.2.2⟩,?_⟩
  obtain ⟨Q,ψ,hQ,hψ,hlaw,hl,hp',hw⟩ := invariant_observations A ha P
    (show 0 < b/6 by positivity) hc (fun n => (hbox _ (Nat.succ_pos n)).2.2.2)
  refine ⟨Q,ψ,hQ,hψ,?_,hl,hp',hw⟩
  let R (n : ℕ) := listedObservation A (ψ n+1) (P (ψ n))
  haveI : IsProbabilityMeasure Q := hQ
  haveI : ∀ n, IsProbabilityMeasure (R n) := fun n =>
    listed_observation_probability A ha (Nat.succ_pos _) _
  let z := ENNReal.ofReal (Real.exp ((j:ℝ)^2))
  have hz : z ≠ (⊤ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  refine limit_simple_ae R Q hlaw (c:=z^2) (ENNReal.pow_ne_top hz) ?_
  intro n i k hik B hB
  let μ : Measure (Space d) := volume.restrict (s (ψ n))
  haveI : IsFiniteMeasure μ := by
    constructor
    rw [show μ = volume.restrict (latticeBox A (ψ n+1)) from rfl,Measure.restrict_apply_univ,
      latticeBox_volume A ha]
    exact ENNReal.ofReal_lt_top
  haveI : IsProbabilityMeasure (law μ z (fun _ => 1) (repulsion v)) := hp (ψ n)
  exact pairEvent_probability A ha (Nat.succ_pos (ψ n)) μ Measure.restrict_le_self hz
    hv'.continuous hr hik hB

#print axioms gibbs_observation_limit
end Paper2.Selection
end
