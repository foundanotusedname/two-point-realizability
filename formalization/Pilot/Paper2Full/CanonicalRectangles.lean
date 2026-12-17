import Pilot.Paper2Full.CanonicalDisintegration

/-! Rectangle tests separate the spatial coordinate without any finiteness
assumption on the mass of the deleted configuration measure. -/
open MeasureTheory Set Paper2.FiniteGNZ Paper2.WindowGNZ Paper3.PoissonMarked Paper2.PairProcess Paper2.Rare
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Canonical
set_option maxHeartbeats 2400000
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : Ω → Measure (Space d)} {ρ α : ℝ} {k : Space d → ℝ} {p q : Space d → ℝ≥0∞}
  {s t : Set (Space d)} {N : Ω → ℕ}

def massTest (P : Measure Ω) (Z : Ω → Measure (Space d)) (p q : Space d → ℝ≥0∞)
    (s : Set (Space d)) (N : Ω → ℕ) (f : Measure (Space d) → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ ω, ∫⁻ ξ, f ξ ∂slice s p q ((Z ω).restrict sᶜ) (N ω) ∂P

theorem rectangle_factor (hr : 0 < ρ) (ha : 0 ≤ α) (hs : Continuous k) (hc : HasCompactSupport k)
    (hn : ∀ u, 0 ≤ k u) (hk : (∫ u, k u) = 1)
    (h : IsPair P Z ρ (fun u => 1+α*targetKernel k u))
    (hp : Measurable p) (hq : Measurable q) (hsym : ∀ a, p (-a) = p a)
    (hsymq : ∀ a, q (-a) = q a) (hneg : (∫⁻ u, q u) ≠ ∞)
    (hu : ∀ R : ℝ, 0 < R → ∃ M, Specification P Z p q (cube d R) M)
    (hS : MeasurableSet s) (hN : Specification P Z p q s N)
    (ht : MeasurableSet t) (hts : t ⊆ s) (hvt : volume t ≠ ∞)
    {f : Measure (Space d) → ℝ≥0∞} {G : Space d × Measure (Space d) → ℝ≥0∞}
    (hf : Measurable f) (hG : Measurable G)
    (eG : ∀ a ξ, IsLocallyFiniteMeasure ξ → G (a,ξ + Measure.dirac a) =
      ENNReal.ofReal (Real.exp (deleteEnergy (fun x y => p (x-y)) (fun x y => q (x-y)) a ξ)) * f ξ) :
    (∫⁻ ω, ∫⁻ a in t, G (a,Z ω) ∂Z ω ∂P) = volume t * massTest P Z p q s N f := by
  let A : Set (Space d × Measure (Space d)) := Prod.fst ⁻¹' t
  have hA : MeasurableSet A := ht.preimage measurable_fst
  let J := A.indicator G
  let F := A.indicator (fun z => f z.2)
  have hJ : Measurable J := hG.indicator hA
  have hF : Measurable F := (hf.comp measurable_snd).indicator hA
  have eJ : ∀ a ξ, IsLocallyFiniteMeasure ξ → J (a,ξ + Measure.dirac a) =
      ENNReal.ofReal (Real.exp (deleteEnergy (fun x y => p (x-y)) (fun x y => q (x-y)) a ξ)) * F (a,ξ) := by
    intro a ξ hξ
    by_cases ha' : a ∈ t <;> simp [F,J,A,ha',eG a ξ hξ]
  have hh := disintegrate_marks hr ha hs hc hn hk h hp hq hsym hsymq hneg hu hS hN hF hJ eJ
  refine Eq.trans ?_ (hh.trans ?_)
  · apply lintegral_congr
    intro ω
    have he : (fun a => J (a,Z ω)) = t.indicator (fun a => G (a,Z ω)) := by
      funext a
      by_cases hx : a ∈ t <;> simp [J,A,hx]
    rw [he,lintegral_indicator ht,Measure.restrict_restrict ht,inter_eq_left.mpr hts]
  unfold massTest
  rw [← lintegral_const_mul' _ _ hvt]
  apply lintegral_congr
  intro ω
  let ν := slice s p q ((Z ω).restrict sᶜ) (N ω)
  have he : (fun a => ∫⁻ ξ, F (a,ξ) ∂ν) = t.indicator (fun _ => ∫⁻ ξ, f ξ ∂ν) := by
    funext a
    by_cases hx : a ∈ t <;> simp [F,A,hx]
  change (∫⁻ a in s, ∫⁻ ξ, F (a,ξ) ∂ν) = _
  rw [he,lintegral_indicator ht,Measure.restrict_restrict ht,inter_eq_left.mpr hts,
    setLIntegral_const,mul_comm]

#print axioms rectangle_factor
end Paper2.Canonical
end
