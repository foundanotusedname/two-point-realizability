import Pilot.Paper2Full.CanonicalSigmaFinite

/-! Spatial means of the insertion density have total integral equal to
intensity. Fatou converts a lower bound on the means into a bound on mass. -/
open MeasureTheory Set Filter Paper3.PoissonMarked Paper2.PairProcess Paper2.Rare
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Canonical
set_option maxHeartbeats 1600000
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {Z : Ω → Measure (Space d)} {ρ : ℝ} {g : Space d → ℝ}

def meanInsertion (V : Space d × Measure (Space d) → ℝ) (s : Set (Space d))
    (ξ : Measure (Space d)) : ℝ≥0∞ :=
  (volume s)⁻¹ * ∫⁻ a in s, ENNReal.ofReal (Real.exp (-V (a,ξ)))

theorem meanInsertion_meas {V : Space d × Measure (Space d) → ℝ} (hv : Measurable V)
    (s : Set (Space d)) : Measurable (meanInsertion V s) := by
  have hm : Measurable (fun z : Measure (Space d) × Space d =>
      ENNReal.ofReal (Real.exp (-V (z.2,z.1)))) :=
    (hv.comp (measurable_snd.prodMk measurable_fst)).neg.exp.ennreal_ofReal
  exact measurable_const.mul (hm.lintegral_prod_right' (ν:=volume.restrict s))

theorem meanInsertion_integral (h : IsPair P Z ρ g) {σ : Measure (Measure (Space d))}
    {V : Space d × Measure (Space d) → ℝ} (hv : Measurable V)
    (hi : ∀ G : Space d × Measure (Space d) → ℝ≥0∞, Measurable G →
        (∫⁻ ω, ∫⁻ a, G (a,Z ω) ∂Z ω ∂P) =
          ∫⁻ a, ∫⁻ ξ, ENNReal.ofReal (Real.exp (-V (a,ξ))) * G (a,ξ + Measure.dirac a) ∂σ)
    {s : Set (Space d)} (hs : MeasurableSet s) (h0 : 0 < volume s) (ht : volume s ≠ ∞) :
    (∫⁻ ξ, meanInsertion V s ξ ∂σ) = ENNReal.ofReal ρ := by
  haveI := insertion_sigma_finite h hv hi
  have hm : Measurable (fun z : Space d × Measure (Space d) =>
      ENNReal.ofReal (Real.exp (-V z))) := hv.neg.exp.ennreal_ofReal
  have he := insertion_window_mass h hi hs
  rw [lintegral_lintegral_swap (f:=fun a ξ => ENNReal.ofReal (Real.exp (-V (a,ξ))))
    hm.aemeasurable] at he
  unfold meanInsertion
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr h0.ne'),he,← mul_assoc,
    ENNReal.inv_mul_cancel h0.ne' ht,one_mul]

theorem fatou_mass {E : Type} [MeasurableSpace E] {σ : Measure E}
    {X : ℕ → E → ℝ≥0∞} {c r : ℝ≥0∞} (hm : ∀ n, Measurable (X n))
    (he : ∀ n, (∫⁻ ξ, X n ξ ∂σ) = r)
    (hl : ∀ᵐ ξ ∂σ, c ≤ liminf (fun n => X n ξ) atTop) : c * σ univ ≤ r := by
  rw [← lintegral_const]
  refine (lintegral_mono_ae hl).trans ?_
  have hh := lintegral_liminf_le (μ:=σ) hm
  simpa only [he,liminf_const] using hh

#print axioms meanInsertion_meas
#print axioms meanInsertion_integral
#print axioms fatou_mass
end Paper2.Canonical
end
