import Pilot.Paper2Full.EndpointLimit
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! The individual two-spin probabilities are determined by the two means
and the correlation. Uniformity over a fixed finite range follows from a
finite intersection of eventual events. -/
open Filter Topology MeasureTheory
noncomputable section
namespace Paper2.Lattice
variable {Ω : Type*} [MeasurableSpace Ω]

theorem spin_integrable (μ : Measure Ω) [IsFiniteMeasure μ] (X : Ω → Bool)
    (hX : Measurable X) : Integrable (fun ω => spin (X ω)) μ := by
  have hm : Measurable spin := measurable_of_finite _
  refine (integrable_const (μ := μ) (1:ℝ)).mono' (hm.comp hX).aestronglyMeasurable (ae_of_all μ fun ω => ?_)
  change ‖spin (X ω)‖ ≤ 1
  cases X ω <;> norm_num [spin]

theorem pair_probability (μ : Measure Ω) [IsProbabilityMeasure μ] (X Y : Ω → Bool)
    (hX : Measurable X) (hY : Measurable Y) (a b : Bool) :
    μ.real {ω | X ω = a ∧ Y ω = b} =
      (1 + spin a * (∫ ω, spin (X ω) ∂μ) + spin b * (∫ ω, spin (Y ω) ∂μ) +
       spin a * spin b * (∫ ω, spin (X ω) * spin (Y ω) ∂μ)) / 4 := by
  let E := {ω | X ω = a ∧ Y ω = b}
  have hm : MeasurableSet E := (hX (measurableSet_singleton a)).inter (hY (measurableSet_singleton b))
  have h1 := spin_integrable μ X hX
  have h2 := spin_integrable μ Y hY
  have h3 : Integrable (fun ω => spin (X ω) * spin (Y ω)) μ := by
    refine (integrable_const (μ := μ) (1:ℝ)).mono' (h1.aestronglyMeasurable.mul h2.aestronglyMeasurable)
      (ae_of_all μ fun ω => ?_)
    cases X ω <;> cases Y ω <;> norm_num [spin]
  have h4 : Integrable (fun ω => 1 + spin a * spin (X ω)) μ := (integrable_const (μ := μ) (1:ℝ)).add (h1.const_mul (spin a))
  have h5 : Integrable (fun ω => 1 + spin a * spin (X ω) + spin b * spin (Y ω)) μ := h4.add (h2.const_mul (spin b))
  have he : (fun ω => 4 * E.indicator (fun _ => (1:ℝ)) ω) =
      (fun ω => 1 + spin a * spin (X ω) + spin b * spin (Y ω) +
        spin a * spin b * (spin (X ω) * spin (Y ω))) := by
    funext ω
    simp only [Set.indicator,E,Set.mem_setOf_eq]
    cases a <;> cases b <;> cases X ω <;> cases Y ω <;> norm_num [spin]
  have hint := congrArg (fun f : Ω → ℝ => ∫ ω, f ω ∂μ) he
  dsimp only at hint
  rw [integral_const_mul,integral_indicator hm,setIntegral_const,smul_eq_mul,mul_one,
    integral_add h5 (h3.const_mul (spin a * spin b)),integral_add h4 (h2.const_mul (spin b)),
    integral_add (integrable_const _) (h1.const_mul (spin a)),
    integral_const_mul,integral_const_mul,integral_const_mul,integral_const,
    measureReal_univ_eq_one,one_smul] at hint
  change μ.real E = _
  linarith

theorem all_pairs_eventually {I : Type} [Fintype I] (μ : ℕ → Measure Ω)
    [∀ n, IsProbabilityMeasure (μ n)] (X : Ω → Bool) (Y : I → Ω → Bool)
    (hX : Measurable X) (hY : ∀ i, Measurable (Y i)) (k : I → ℝ)
    (hm : Tendsto (fun n => ∫ ω, spin (X ω) ∂μ n) atTop (𝓝 0))
    (hs : ∀ n i, (∫ ω, spin (Y i ω) ∂μ n) = ∫ ω, spin (X ω) ∂μ n)
    (hK : ∀ i, Tendsto (fun n => ∫ ω, spin (X ω) * spin (Y i ω) ∂μ n) atTop (𝓝 (k i)))
    (hk : ∀ i, |k i| ≤ 1/2) :
    ∀ᶠ n in atTop, ∀ i : I, ∀ a b : Bool, 0 < μ n {ω | X ω = a ∧ Y i ω = b} := by
  have he := pair_eventual_positive (fun n => ∫ ω, spin (X ω) ∂μ n)
    (fun n i => ∫ ω, spin (X ω) * spin (Y i ω) ∂μ n) k hm hK hk
  filter_upwards [he] with n hn
  intro i a b
  have hp : 0 < (μ n).real {ω | X ω = a ∧ Y i ω = b} := by
    rw [pair_probability (μ n) X (Y i) hX (hY i) a b,hs n i]
    specialize hn i a b
    rw [add_mul] at hn
    linarith
  exact ENNReal.toReal_pos_iff.mp hp |>.1

#print axioms spin_integrable
#print axioms pair_probability
#print axioms all_pairs_eventually
end Paper2.Lattice
end
