import Pilot.Paper2Full.CanonicalNull

/-! The two finiteness arguments use only the count resampling condition
on bounded cubes. No activity is assumed for the canonical specification. -/
open MeasureTheory Set Paper2.FiniteGNZ Paper2.WindowGNZ Paper3.PoissonMarked Paper2.PairProcess Paper2.Rare
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Canonical
set_option maxHeartbeats 1900000
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : Ω → Measure (Space d)} {ρ α : ℝ} {k : Space d → ℝ} {p q : Space d → ℝ≥0∞}

theorem canonical_finite (hr : 0 < ρ) (ha : 0 ≤ α) (hs : Continuous k) (hc : HasCompactSupport k)
    (hn : ∀ u, 0 ≤ k u) (hk : (∫ u, k u) = 1)
    (h : IsPair P Z ρ (fun u => 1+α*targetKernel k u))
    (hp : Measurable p) (hq : Measurable q) (hsym : ∀ a, p (-a) = p a)
    (hneg : (∫⁻ u, q u) ≠ ∞)
    (hu : ∀ R : ℝ, 0 < R → ∃ N, CanonicalUpdate P Z p q (cube d R) N) :
    (∀ᵐ u ∂volume, p u ≠ ∞) ∧ (∫⁻ u, min (p u) 1) ≠ ∞ ∧
    ∀ a : Space d, ∀ᵐ ω ∂P, (∫⁻ y, p (a-y) ∂Z ω) ≠ ∞ ∧ (∫⁻ y, q (a-y) ∂Z ω) ≠ ∞ := by
  have hg (u : Space d) : 0 < 1+α*targetKernel k u :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ha (targetKernel_nonneg hn u))
  have hf := potential_finite_ae h hr hg hp hq hsym (fun n => hu (2*((n:ℝ)+1)) (by positivity))
  obtain ⟨N,hN⟩ := hu 1 zero_lt_one
  obtain ⟨hv0,hv⟩ := cube_volume (d:=d) zero_lt_one
  have hi := clipped_of_update hr ha hs hc hn hk h hp (cube_open 1).measurableSet hv hv0 hN
  have hf' : ∀ᵐ u ∂volume, q u ≠ ∞ := (ae_lt_top hq hneg).mono fun _ h' => h'.ne
  have hi' : (∫⁻ u, min (q u) 1) ≠ ∞ :=
    ne_top_of_le_ne_top hneg (lintegral_mono fun u => min_le_left (q u) 1)
  exact ⟨hf,hi,fun a => (site_energy_finite h hp hf hi a).and (site_energy_finite h hq hf' hi' a)⟩

#print axioms canonical_finite
end Paper2.Canonical
end
