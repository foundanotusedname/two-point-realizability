import Pilot.Paper2Full.CanonicalInsertion
import Pilot.Paper2Full.CanonicalMassBound

/-! The reference measure, energy and all window averages are obtained
simultaneously from the pair moments and the fixed-count resampling laws. -/
open MeasureTheory Set Filter Paper2.FiniteGNZ Paper2.WindowGNZ Paper3.PoissonMarked Paper2.PairProcess Paper2.Rare
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Canonical
set_option maxHeartbeats 2000000
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : Ω → Measure (Space d)} {ρ α : ℝ} {k : Space d → ℝ} {p q : Space d → ℝ≥0∞}

theorem reference_measure (hr : 0 < ρ) (ha : 0 ≤ α) (hs : Continuous k) (hc : HasCompactSupport k)
    (hn : ∀ u, 0 ≤ k u) (hk : (∫ u, k u) = 1)
    (h : IsPair P Z ρ (fun u => 1+α*targetKernel k u))
    (hp : Measurable p) (hq : Measurable q) (hsym : ∀ a, p (-a) = p a)
    (hsymq : ∀ a, q (-a) = q a) (hneg : (∫⁻ u, q u) ≠ ∞)
    (hu : ∀ R : ℝ, 0 < R → ∃ M, Specification P Z p q (cube d R) M)
    : ∃ (σ : Measure (Measure (Space d))) (V : Space d × Measure (Space d) → ℝ),
      SigmaFinite σ ∧ Measurable V ∧ (∀ a ξ, IsLocallyFiniteMeasure ξ → V (a,ξ) =
        deleteEnergy (fun x y => p (x-y)) (fun x y => q (x-y)) a ξ) ∧
      (∀ s : Set (Space d), MeasurableSet s → 0 < volume s → volume s ≠ ∞ →
        (∫⁻ ξ, meanInsertion V s ξ ∂σ) = ENNReal.ofReal ρ) ∧
      ∀ G : Space d × Measure (Space d) → ℝ≥0∞, Measurable G →
        (∫⁻ ω, ∫⁻ a, G (a,Z ω) ∂Z ω ∂P) =
          ∫⁻ a, ∫⁻ ξ, ENNReal.ofReal (Real.exp (-V (a,ξ))) * G (a,ξ + Measure.dirac a) ∂σ := by
  obtain ⟨σ,V,hv,ev,hi⟩ := factor_insertion hr ha hs hc hn hk h hp hq hsym hsymq hneg hu
  exact ⟨σ,V,insertion_sigma_finite h hv hi,hv,ev,
    fun _ hS h0 ht => meanInsertion_integral h hv hi hS h0 ht,hi⟩

theorem mass_of_lower_limit {σ : Measure (Measure (Space d))}
    {V : Space d × Measure (Space d) → ℝ} (hv : Measurable V)
    (hm : ∀ s : Set (Space d), MeasurableSet s → 0 < volume s → volume s ≠ ∞ →
        (∫⁻ ξ, meanInsertion V s ξ ∂σ) = ENNReal.ofReal ρ)
    {c : ℝ≥0∞} (hc : 0 < c)
    (hl : ∀ᵐ ξ ∂σ, c ≤ liminf (fun n : ℕ => meanInsertion V (cube d ((n:ℝ)+1)) ξ) atTop) :
    c * σ univ ≤ ENNReal.ofReal ρ ∧ IsFiniteMeasure σ := by
  let W := fun n : ℕ => cube d ((n:ℝ)+1)
  have hw (n : ℕ) : 0 < volume (W n) ∧ volume (W n) < ∞ := cube_volume (by positivity)
  have hb : c * σ univ ≤ ENNReal.ofReal ρ := fatou_mass
    (X:=fun n => meanInsertion V (W n)) (fun n => meanInsertion_meas hv (W n))
    (fun n => hm (W n) (cube_open _).measurableSet (hw n).1 (hw n).2.ne) hl
  refine ⟨hb,⟨?_⟩⟩
  by_contra! hx
  rw [top_unique hx,ENNReal.mul_top hc.ne'] at hb
  exact ENNReal.ofReal_ne_top (top_unique hb)

#print axioms reference_measure
#print axioms mass_of_lower_limit
end Paper2.Canonical
end
