import Pilot.Paper3Full.PoissonLocal
import Pilot.Paper3Full.PoissonPairDensity

/-! Paper 3. The second factorial moment is tested on the spatial counting
measure itself. Spatial simplicity identifies the diagonal with equality of
slot keys on one full-measure set, independent of the test or thinning. -/
open MeasureTheory Paper3.PoissonSweep Paper3.PoissonSimple Paper3.PoissonPartition
open Paper3.PoissonExponent Set Filter
open scoped ENNReal Classical
noncomputable section
namespace Paper3.PoissonMarked
attribute [local instance] PoissonEdges.law_prob
variable {E X : Type} [MeasurableSpace X]

def factorialTwo (μ : Measure X) (w : X → X → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ y, if x = y then 0 else w x y ∂μ ∂μ

/-- Read the ordered off-diagonal sum directly from the projected measure. -/
theorem projected_factorial [MeasurableSingletonClass X] (π : E → X) (p : E → ℝ)
    (g : E → E → ℝ) (z : Sample E)
    (hinj : Function.Injective (fun s : Slot z.1 => π (point z.1 s)))
    (w : X → X → ℝ≥0∞) :
    factorialTwo (projected π p g z) w = sum_two p g (fun a c => w (π a) (π c)) z := by
  unfold factorialTwo projected sum_two
  rw [lintegral_sum_measure]
  apply tsum_congr
  intro s
  rw [lintegral_smul_measure,lintegral_dirac,smul_eq_mul,lintegral_sum_measure,
    ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro t
  rw [lintegral_smul_measure,lintegral_dirac,smul_eq_mul]
  by_cases h : s = t
  · subst t
    simp
  · have hk : key s ≠ key t := fun he => h (key_inj z.1 he)
    have hx : π (point z.1 s) ≠ π (point z.1 t) := fun he => h (hinj he)
    rw [if_neg hx,if_neg hk]
    exact (mul_assoc (kept p g z.1 s z.2) (kept p g z.1 t z.2)
      (w (π (point z.1 s)) (π (point z.1 t)))).symm.trans (mul_comm _ _)

variable {d : ℕ} {p : ℝ → ℝ} {b : Space d → ℝ} {w : Space d → Space d → ℝ≥0∞}

theorem ae_output_factorial (hd : 0 < d) :
    ∀ᵐ z ∂sampleLaw (intensity d), ∀ (p : ℝ → ℝ) (b : Space d → ℝ)
      (w : Space d → Space d → ℝ≥0∞),
      factorialTwo (output p b z) w =
        sum_two (fun a => p a.2) (escape b) (fun a c => w a.1 c.1) z := by
  have h : Measure.QuasiMeasurePreserving Prod.fst (sampleLaw (intensity d))
      (processLaw (intensity d)) := Measure.quasiMeasurePreserving_fst
  filter_upwards [h.ae (ae_simple d hd)] with z hz p b w
  exact projected_factorial Prod.fst (fun a => p a.2) (escape b) z hz.1 w

theorem output_factorial_aemeasurable (hd : 0 < d) (hp : Measurable p) (hm : Measurable b)
    (hw : Measurable (Function.uncurry w)) :
    AEMeasurable (fun z => factorialTwo (output p b z) w) (sampleLaw (intensity d)) := by
  have hw' : Measurable (fun z : SpaceTime d × SpaceTime d => w z.1.1 z.2.1) :=
    hw.comp ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))
  refine (sum_two_meas (p:=fun a : SpaceTime d => p a.2) (w:=fun a c => w a.1 c.1)
    (hp.comp measurable_snd) (escape_meas hm) hw').aemeasurable.congr ?_
  filter_upwards [ae_output_factorial hd] with z hz
  exact (hz p b w).symm

/-- Equation (two), tested on the output counting measure without slot indices. -/
theorem output_factorial_density (hd : 0 < d) (hp : Measurable p) (bp : ∀ t, p t ∈ Icc 0 1)
    (hm : Measurable b) (hi : Integrable b) (hb : ∀ x, b x ∈ Icc (0:ℝ) 1)
    (he : ∀ x, b (-x) = b x) (hw : Measurable (Function.uncurry w)) :
    (∫⁻ z, factorialTwo (output p b z) w ∂sampleLaw (intensity d)) =
      ∫⁻ x, ∫⁻ y, w x y * pairDensity p b (x-y) := by
  refine Eq.trans ?_ (spatial_pair_density hp bp hm hi hb he hw)
  apply lintegral_congr_ae
  filter_upwards [ae_output_factorial hd] with z hz
  exact hz p b w

#print axioms factorialTwo
#print axioms projected_factorial
#print axioms ae_output_factorial
#print axioms output_factorial_aemeasurable
#print axioms output_factorial_density
end Paper3.PoissonMarked
end
