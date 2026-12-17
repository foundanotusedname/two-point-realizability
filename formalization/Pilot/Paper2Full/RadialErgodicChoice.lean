import Pilot.Paper2Full.RadialFamilyCompact
import Pilot.Paper2Full.RadialRateLimit
import Pilot.Paper2Full.RadialVagueSelection

/-! Select an ergodic Gibbs state for the same activity and interaction.
Its first moment dominates that of the initial stationary Gibbs state
on every nonnegative continuous compactly supported spatial test. -/
open Set Metric MeasureTheory Filter Paper2.WindowGNZ Paper3.PoissonMarked
open scoped ENNReal Classical Topology
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 5000000
variable {d : ℕ} [Nonempty (Fin d)]

theorem choose_ergodic_state {v : Space d → ℝ} (hv : Continuous v)
    (hr : ∀ x y, ‖x‖ = ‖y‖ → v x = v y) (hc : HasCompactSupport v) (hn : ∀ y, 0 ≤ v y)
    {H : ℝ} (hh : 0 ≤ H) {r : ℝ} (hpos : 0 < r)
    (hsmall : ∀ a : Space d, ∀ x ∈ ball a r, ∀ y ∈ ball a r, v (x-y) = 10*H)
    {P : Measure (Measure (Space d))} (hp : P ∈ stationaryFamily (ENNReal.ofReal (Real.exp H)) v) :
    ∃ Q ∈ stationaryFamily (ENNReal.ofReal (Real.exp H)) v,
      (∀ A : Set (Measure (Space d)), MeasurableSet A →
        (∀ w : Space d, (fun ξ : Measure (Space d) => ξ.map (fun y => w+y)) ⁻¹' A =ᵐ[Q] A) →
        Q A = 0 ∨ Q Aᶜ = 0) ∧
      ∀ f : Space d → ℝ, Continuous f → HasCompactSupport f → (∀ y, 0 ≤ f y) →
        (∫⁻ ξ, ∫⁻ y, ENNReal.ofReal (f y) ∂ξ ∂P) ≤ ∫⁻ ξ, ∫⁻ y, ENNReal.ofReal (f y) ∂ξ ∂Q := by
  let z := ENNReal.ofReal (Real.exp H)
  let C := stationaryFamily z v
  have hz : z ≠ ∞ := ENNReal.ofReal_ne_top
  have hf (R) (hR : R ∈ C) : (∫⁻ ξ, originRate z v ξ ∂ R) ≠ ∞ := by
    haveI : IsProbabilityMeasure R := hR.1
    exact origin_mean_finite R hz v
  have hsel := ergodic_vague_selector C (fun _ h => h.1) (fun _ h => h.2.1) ⟨P,hp⟩
    (fun _ h _ ha hA hi => family_condition h ha hA hi) (originRate z v) hf
  have hn' : ∃ Q ∈ C, (∀ R ∈ C, (∫⁻ ξ, originRate z v ξ ∂ R) ≤ ∫⁻ ξ, originRate z v ξ ∂Q) ∧
      ∀ A : Set (Measure (Space d)), MeasurableSet A →
        (∀ w : Space d, (fun ξ : Measure (Space d) => ξ.map (fun y => w+y)) ⁻¹' A =ᵐ[Q] A) →
        Q A = 0 ∨ Q Aᶜ = 0 := by
    apply hsel
    intro R hR
    obtain ⟨Q,hQ,ψ,hψ,hw⟩ := stationary_family_compact hv hr hc hn hh hpos hsmall R hR
    haveI : IsProbabilityMeasure Q := hQ.1
    haveI : ∀ n, IsProbabilityMeasure (R (ψ n)) := fun n => (hR (ψ n)).1
    exact ⟨Q,hQ,ψ,hψ,origin_mean_limit (fun n => R (ψ n)) Q hw hz hv hc hn,hw⟩
  obtain ⟨Q,hQ,hmax,he⟩ := hn'
  haveI : IsProbabilityMeasure P := hp.1
  haveI : IsProbabilityMeasure Q := hQ.1
  refine ⟨Q,hQ,he,?_⟩
  intro f hF hs h0
  rw [intensity_from_rate hp.2.1 hp.2.2.1 hv hr hp.2.2.2 hF hs h0,
    intensity_from_rate hQ.2.1 hQ.2.2.1 hv hr hQ.2.2.2 hF hs h0]
  exact mul_le_mul' (hmax P hp) le_rfl

#print axioms choose_ergodic_state
end Paper2.Selection
end
