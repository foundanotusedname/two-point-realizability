import Pilot.Paper2Full.WindowFill

/-! Interchanging an insertion integral and the Gibbs average, stratum by stratum. -/
open MeasureTheory Paper2.FiniteGNZ
open scoped ENNReal
noncomputable section
namespace Paper2.WindowGNZ
variable {E : Type} [MeasurableSpace E] (μ : Measure E) [SigmaFinite μ]
  {u : E → ℝ≥0∞} {K : E → E → ℝ≥0∞} {z : ℝ≥0∞}

theorem average_swap (hu : Measurable u) (hK : Measurable (Function.uncurry K))
    (F : ∀ n : ℕ, E × (Fin n → E) → ℝ≥0∞) (hF : ∀ n, Measurable (F n)) :
    (∫⁻ a, average μ z u K (fun n y => F n (a,y)) ∂μ) =
      average μ z u K (fun n y => ∫⁻ a, F n (a,y) ∂μ) := by
  let W (n : ℕ) (p : E × (Fin n → E)) := weight u K p.2 * F n p
  have hw (n : ℕ) : Measurable (W n) := ((weight_meas hu hK n).comp measurable_snd).mul (hF n)
  have hm (n : ℕ) : Measurable (fun a => ∫⁻ y, W n (a,y) ∂tuples μ n) :=
    (hw n).lintegral_prod_right' (ν:=tuples μ n)
  unfold Paper2.FiniteGNZ.average
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (partition_pos μ z u K).ne'),
    lintegral_tsum (fun n => (measurable_const.mul (hm n)).aemeasurable)]
  apply congrArg (fun t => (partition μ z u K)⁻¹ * t)
  apply tsum_congr
  intro n
  rw [lintegral_const_mul _ (hm n),lintegral_lintegral_swap (f:=fun a y => W n (a,y)) (hw n).aemeasurable]
  apply congrArg (fun t => coeff z n * t)
  apply lintegral_congr
  intro y
  change (∫⁻ a, weight u K y * F n (a,y) ∂μ) = weight u K y * ∫⁻ a, F n (a,y) ∂μ
  have hm : Measurable (fun a => F n (a,y)) := (hF n).comp (measurable_id.prodMk measurable_const)
  exact lintegral_const_mul (weight u K y) hm

theorem window_identity (η : Measure E) (hp : partition μ z u K ≠ ∞) (hu : Measurable u)
    (hK : Measurable (Function.uncurry K)) (hs : ∀ a b, K a b = K b a)
    {G : E → Measure E → ℝ≥0∞} (hg : Measurable (Function.uncurry G))
    (h0 : ∀ᵐ a ∂η, ∀ ξ, G a ξ = 0) :
    average μ z u K (fun _ x => ∫⁻ a, G a (fill η x) ∂fill η x) =
    average μ z u K (fun _ y => ∫⁻ a, z * insertion u K a y *
      G a (fill η y + Measure.dirac a) ∂μ) := by
  have he : (fun n (x : Fin n → E) => ∫⁻ a, G a (fill η x) ∂fill η x) =
      deleted (marked η G) := by
    funext n x
    exact full_sum η hg h0 x
  rw [he,gnz μ hp hu hK hs (marked_meas η hg)]
  exact average_swap μ hu hK (fun n p => z * insertion u K p.1 p.2 * marked η G n p)
    (fun n => (measurable_const.mul (insertion_meas hu hK n)).mul (marked_meas η hg n))

#print axioms average_swap
#print axioms window_identity
end Paper2.WindowGNZ
end
