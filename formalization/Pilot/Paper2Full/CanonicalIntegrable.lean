import Pilot.Paper2Full.CanonicalWeightedFinite
import Pilot.Paper2Full.CanonicalFiniteReference
import Pilot.Paper2Full.RealPotential

/-! No a priori integrability of the repulsion is required for a canonical
candidate with the target factorial density. -/
open MeasureTheory Set Filter Paper3.PoissonMarked Paper2.PairProcess Paper2.WindowGNZ Paper2.Rare Real
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Canonical
set_option maxHeartbeats 2300000
variable {d : ℕ} [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : Ω → Measure (Space d)} {ρ α : ℝ} {k : Space d → ℝ} {p q : Space d → ℝ≥0∞}

theorem canonical_integrable (hr : 0 < ρ) (ha : 0 < α) (hs : Continuous k) (hc : HasCompactSupport k)
    (hn : ∀ u, 0 ≤ k u) (hk : (∫ u, k u) = 1)
    (h : IsPair P Z ρ (fun u => 1+α*targetKernel k u))
    (hp : Measurable p) (hq : Measurable q) (hsym : ∀ a, p (-a) = p a)
    (hsymq : ∀ a, q (-a) = q a) (hneg : (∫⁻ u, q u) ≠ ∞)
    (hu : ∀ R : ℝ, 0 < R → ∃ M, Specification P Z p q (cube d R) M) :
    (∫⁻ u, p u) ≠ ∞ ∧ Integrable (signedPotential p q) volume := by
  obtain ⟨σ,V,hσ,hv,ev,_,hi⟩ := finite_reference hr ha.le hs hc hn hk h hp hq hsym hsymq hneg hu
  haveI : IsFiniteMeasure σ := hσ
  have hupdate : ∀ R : ℝ, 0 < R → ∃ N, CanonicalUpdate P Z p q (cube d R) N := by
    intro R hR
    obtain ⟨N,hN⟩ := hu R hR
    exact ⟨N,hN.update⟩
  obtain ⟨_,_,hf⟩ := canonical_finite hr ha.le hs hc hn hk h hp hq hsym hneg hupdate
  obtain ⟨c,C,hc',hC,hg⟩ := near_target_bounds (g:=fun u => 1+α*targetKernel k u)
    hr ha hs hc hn (δ:=0) (by norm_num) (ae_of_all _ fun _ => by simp)
  have hh := (weighted_finite h hv hi ev hp hq hf hneg hc' hC hg).2
  exact ⟨hh,(spatial_mean hp hq hh hneg).1⟩

#print axioms canonical_integrable
end Paper2.Canonical
end
