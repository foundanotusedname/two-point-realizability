import Pilot.Paper2Full.CanonicalWeighted
import Pilot.Paper2Full.CanonicalSigmaFinite
import Pilot.Paper2Full.CanonicalDelete
import Pilot.Paper2Full.PositiveEnergy

/-! The finite mass of the common reference measure controls the positive
energy even though it need not be a probability measure. All energy sums
are nonnegative extended integrals until their finiteness is proved. -/
open MeasureTheory Set Filter Paper3.PoissonMarked Paper2.PairProcess Paper2.WindowGNZ Real
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Canonical
set_option maxHeartbeats 2000000
variable {E : Type} [MeasurableSpace E] {τ : Measure E} [IsFiniteMeasure τ]

theorem exp_total_finite {A B : E → ℝ≥0∞} {U : E → ℝ}
    (hu : Measurable U) (hb : Measurable B)
    (he : ∀ᵐ ξ ∂τ, U ξ = (A ξ).toReal - (B ξ).toReal)
    (ha : ∀ᵐ ξ ∂τ, A ξ ≠ ∞) (ht : ∀ᵐ ξ ∂τ, B ξ ≠ ∞)
    (hi : (∫⁻ ξ, ENNReal.ofReal (exp (-U ξ)) * B ξ ∂τ) ≠ ∞) :
    (∫⁻ ξ, ENNReal.ofReal (exp (-U ξ)) * A ξ ∂τ) ≠ ∞ := by
  have hle : (fun ξ => ENNReal.ofReal (exp (-U ξ)) * A ξ) ≤ᵐ[τ]
      fun ξ => ENNReal.ofReal (exp (-U ξ)) * B ξ + 1 := by
    filter_upwards [ha,ht,he] with ξ ha' ht' he'
    have h := ENNReal.ofReal_le_ofReal (real_suppression (A ξ).toReal (B ξ).toReal)
    rw [ENNReal.ofReal_add (mul_nonneg (exp_pos _).le ENNReal.toReal_nonneg) zero_le_one,
      ENNReal.ofReal_mul (exp_pos _).le,ENNReal.ofReal_mul (exp_pos _).le,
      ENNReal.ofReal_toReal ha',ENNReal.ofReal_toReal ht',ENNReal.ofReal_one] at h
    rw [he',neg_sub]
    exact h
  refine ne_top_of_le_ne_top ?_ (lintegral_mono_ae hle)
  rw [lintegral_add_left (hu.neg.exp.ennreal_ofReal.mul hb),lintegral_const,one_mul]
  exact ENNReal.add_ne_top.mpr ⟨hi,measure_ne_top _ _⟩

variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {Z : Ω → Measure (Space d)} {σ : Measure (Measure (Space d))} [IsFiniteMeasure σ]
  {V : Space d × Measure (Space d) → ℝ} {ρ : ℝ} {g : Space d → ℝ}
  {p q : Space d → ℝ≥0∞}

theorem reference_normalized (h : IsPair P Z ρ g) (hv : Measurable V)
    (hi : ∀ G : Space d × Measure (Space d) → ℝ≥0∞, Measurable G →
        (∫⁻ ω, ∫⁻ a, G (a,Z ω) ∂Z ω ∂P) =
          ∫⁻ a, ∫⁻ ξ, ENNReal.ofReal (Real.exp (-V (a,ξ))) * G (a,ξ + Measure.dirac a) ∂σ)
    : ∀ᵐ a ∂volume, (∫⁻ ξ, ENNReal.ofReal (Real.exp (-V (a,ξ))) ∂σ) = ENNReal.ofReal ρ := by
  have hh : Measurable (fun z => ENNReal.ofReal (Real.exp (-V z))) := hv.neg.exp.ennreal_ofReal
  rw [← Measure.restrict_univ (μ:=(volume : Measure (Space d)))]
  exact density_on MeasurableSet.univ (hh.lintegral_prod_right' (ν:=σ))
    (fun _ hb _ => insertion_window_mass h hi hb)

omit [IsFiniteMeasure σ] in
theorem aefinite_from_weight {U : Measure (Space d) → ℝ} (hu : Measurable U)
    {A : Measure (Space d) → ℝ≥0∞} (ha : Measurable A)
    (hi : (∫⁻ ξ, ENNReal.ofReal (exp (-U ξ)) * A ξ ∂σ) ≠ ∞) : ∀ᵐ ξ ∂σ, A ξ ≠ ∞ := by
  filter_upwards [ae_lt_top (hu.neg.exp.ennreal_ofReal.mul ha) hi] with ξ hξ
  intro he
  rw [he,ENNReal.mul_top (ENNReal.ofReal_pos.mpr (exp_pos _)).ne'] at hξ
  exact lt_irrefl _ hξ

#print axioms exp_total_finite
#print axioms reference_normalized
#print axioms aefinite_from_weight
end Paper2.Canonical
end
