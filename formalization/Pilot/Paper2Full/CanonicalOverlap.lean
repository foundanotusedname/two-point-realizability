import Pilot.Paper2Full.CanonicalRectangles

/-! The mass determined by a fixed-count update is intrinsic. It agrees on
two windows as soon as they overlap in a set of positive finite volume. -/
open MeasureTheory Set Paper2.FiniteGNZ Paper2.WindowGNZ Paper3.PoissonMarked Paper2.PairProcess Paper2.Rare
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Canonical
set_option maxHeartbeats 2000000
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : Ω → Measure (Space d)} {ρ α : ℝ} {k : Space d → ℝ} {p q : Space d → ℝ≥0∞}
  {s t u : Set (Space d)} {N M : Ω → ℕ}

theorem overlap_independent (hr : 0 < ρ) (ha : 0 ≤ α) (hs : Continuous k) (hc : HasCompactSupport k)
    (hn : ∀ u, 0 ≤ k u) (hk : (∫ u, k u) = 1)
    (h : IsPair P Z ρ (fun u => 1+α*targetKernel k u))
    (hp : Measurable p) (hq : Measurable q) (hsym : ∀ a, p (-a) = p a)
    (hsymq : ∀ a, q (-a) = q a) (hneg : (∫⁻ u, q u) ≠ ∞)
    (hu : ∀ R : ℝ, 0 < R → ∃ M, Specification P Z p q (cube d R) M)
    (hS : MeasurableSet s) (hN : Specification P Z p q s N)
    (hT : MeasurableSet t) (hM : Specification P Z p q t M)
    (hU : MeasurableSet u) (hus : u ⊆ s) (hut : u ⊆ t) (hv : 0 < volume u) (hf : volume u ≠ ∞)
    {f : Measure (Space d) → ℝ≥0∞} (hm : Measurable f) :
    massTest P Z p q s N f = massTest P Z p q t M f := by
  obtain ⟨G,hG,eG⟩ := compensated_test hp hq (F:=fun z => f z.2) (hm.comp measurable_snd)
  have h₁ := rectangle_factor hr ha hs hc hn hk h hp hq hsym hsymq hneg hu hS hN hU hus hf hm hG eG
  have h₂ := rectangle_factor hr ha hs hc hn hk h hp hq hsym hsymq hneg hu hT hM hU hut hf hm hG eG
  exact (ENNReal.mul_right_inj hv.ne' hf).mp (h₁.symm.trans h₂)

#print axioms overlap_independent
end Paper2.Canonical
end
