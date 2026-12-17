import Pilot.Paper2Full.RadialRead
import Pilot.Paper2Full.RadialLimitControl

/-! A weak limit on the compact list space is concentrated on configurations
with finite counts on every compact set. This uses uniform control in the
sample index, with no independence between nested counting windows. -/
open Set Metric MeasureTheory Paper3.PoissonMarked Paper2.FiniteGNZ Paper2.WindowGNZ Filter
open scoped ENNReal Topology Classical
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 2100000
variable {d : ℕ}

theorem safe_almost_sure (Q : Measure (Listings d))
    (h : ∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ L, Q (safeListings d L)ᶜ < ε) :
    ∀ᵐ u ∂Q, ∃ L, u ∈ safeListings d L := by
  rw [ae_iff]
  by_contra he
  obtain ⟨L,hL⟩ := h _ he
  apply (not_lt_of_ge (measure_mono _)) hL
  intro u hu hmem
  exact hu ⟨L,hmem⟩

theorem listed_law_limit (P : ℕ → Measure (Listings d)) [∀ n, IsProbabilityMeasure (P n)]
    (h : ∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ L, ∀ n, P n (safeListings d L)ᶜ < ε) :
    ∃ (Q : Measure (Listings d)) (ψ : ℕ → ℕ), IsProbabilityMeasure Q ∧ StrictMono ψ ∧
      (∀ f : Listings d → ℝ, Continuous f → Tendsto (fun n => ∫ u, f u ∂P (ψ n)) atTop
        (𝓝 (∫ u, f u ∂Q))) ∧
      (∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ L, Q (safeListings d L)ᶜ < ε ∧ ∀ n, P n (safeListings d L)ᶜ < ε) ∧
      (∀ᵐ u ∂Q, IsLocallyFiniteMeasure (readListing u)) := by
  obtain ⟨Q,ψ,hQ,hψ,hw,hlim⟩ := law_closed_control P
  have good (ε : ℝ≥0∞) (he : ε ≠ 0) :
      ∃ L, Q (safeListings d L)ᶜ < ε ∧ ∀ n, P n (safeListings d L)ᶜ < ε := by
    obtain ⟨δ,hδ,hd⟩ := exists_between (pos_iff_ne_zero.mpr he)
    obtain ⟨L,hl⟩ := h δ hδ.ne'
    exact ⟨L,lt_of_le_of_lt (hlim _ δ (safe_closed d L) (fun n => (hl n).le)) hd,
      fun n => (hl n).trans hd⟩
  refine ⟨Q,ψ,hQ,hψ,hw,good,?_⟩
  have hs : ∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ L, Q (safeListings d L)ᶜ < ε := by
    intro ε he
    obtain ⟨L,hL,_⟩ := good ε he
    exact ⟨L,hL⟩
  filter_upwards [safe_almost_sure Q hs] with u hu
  obtain ⟨L,hL⟩ := hu
  exact read_locally_finite hL

theorem list_pushforward {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (x : Ω → Box (Space d)) (hx : Measurable (fun ω => slots (x ω))) :
    (P.map (fun ω => slots (x ω))).map readListing = P.map (fun ω => fill 0 (x ω).2) := by
  rw [Measure.map_map (readListing_measurable d) hx]
  simp only [Function.comp_def,read_slots]

#print axioms safe_almost_sure
#print axioms listed_law_limit
#print axioms list_pushforward
end Paper2.Selection
end
