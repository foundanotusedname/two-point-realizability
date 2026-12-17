import Pilot.Paper2Full.CanonicalSuppression
import Pilot.Paper2Full.CanonicalFinite
import Pilot.Paper2Full.RateReal
import Pilot.Paper2Full.DensityControl

/-! Finiteness of the positive part follows from the spatially weighted
moments. The potential need not be bounded, stable, or initially integrable. -/
open MeasureTheory Set Filter Paper3.PoissonMarked Paper2.PairProcess Paper2.WindowGNZ Real
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Canonical
set_option maxHeartbeats 2200000
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {Z : Ω → Measure (Space d)} {σ : Measure (Measure (Space d))} [IsFiniteMeasure σ]
  {V : Space d × Measure (Space d) → ℝ} {ρ : ℝ} {g : Space d → ℝ}
  {p q : Space d → ℝ≥0∞}

theorem reference_sites (hv : Measurable V)
    (hi : ∀ G : Space d × Measure (Space d) → ℝ≥0∞, Measurable G →
        (∫⁻ ω, ∫⁻ a, G (a,Z ω) ∂Z ω ∂P) =
          ∫⁻ a, ∫⁻ ξ, ENNReal.ofReal (Real.exp (-V (a,ξ))) * G (a,ξ + Measure.dirac a) ∂σ)
    (hp : Measurable p) (hf : ∀ a : Space d, ∀ᵐ ω ∂P, energySum p a (Z ω) ≠ ∞) (a : Space d) :
    ∀ᵐ ξ ∂σ, energySum p a ξ ≠ ∞ := by
  let A := {ξ | energySum p a ξ ≠ ∞}
  have hm : MeasurableSet A := ((energySum_meas hp a) (measurableSet_singleton ∞)).compl
  have hh := hf a
  refine deletion_ae hv hi hm hh ?_
  intro b ξ hξ
  change energySum p a (ξ + Measure.dirac b) ≠ ∞ at hξ
  change energySum p a ξ ≠ ∞
  exact ne_top_of_le_ne_top hξ (lintegral_mono' (Measure.le_add_right le_rfl) (le_refl (fun y => p (a-y))))

theorem weighted_finite (h : IsPair P Z ρ g) (hv : Measurable V)
    (hi : ∀ G : Space d × Measure (Space d) → ℝ≥0∞, Measurable G →
        (∫⁻ ω, ∫⁻ a, G (a,Z ω) ∂Z ω ∂P) =
          ∫⁻ a, ∫⁻ ξ, ENNReal.ofReal (Real.exp (-V (a,ξ))) * G (a,ξ + Measure.dirac a) ∂σ)
    (ev : ∀ a ξ, IsLocallyFiniteMeasure ξ → V (a,ξ) =
      deleteEnergy (fun x y => p (x-y)) (fun x y => q (x-y)) a ξ)
    (hp : Measurable p) (hq : Measurable q)
    (hf : ∀ a : Space d, ∀ᵐ ω ∂P, energySum p a (Z ω) ≠ ∞ ∧ energySum q a (Z ω) ≠ ∞)
    (hq' : (∫⁻ u, q u) ≠ ∞) {c C : ℝ≥0∞} (hc : c ≠ 0) (hC : C ≠ ∞)
    (hg : ∀ᵐ u ∂volume, c ≤ ENNReal.ofReal (ρ^2 * g u) ∧ ENNReal.ofReal (ρ^2 * g u) ≤ C) :
    (∫⁻ u, p u * ENNReal.ofReal (ρ^2 * g u)) ≠ ∞ ∧ (∫⁻ u, p u) ≠ ∞ := by
  have ht : (∫⁻ u, q u * ENNReal.ofReal (ρ^2 * g u)) ≠ ∞ := by
    have hh : (∫⁻ u, q u * C) ≠ ∞ := by
      rw [lintegral_mul_const _ hq]
      exact ENNReal.mul_ne_top hq' hC
    refine ne_top_of_le_ne_top hh (lintegral_mono_ae ?_)
    filter_upwards [hg] with u hu using mul_le_mul_left' hu.2 (q u)
  obtain ⟨a,h1,h2⟩ := ((reference_weighted h hv hi hp).and (reference_weighted h hv hi hq)).exists
  have ha := reference_sites hv hi hp (fun x => (hf x).mono fun _ hh => hh.1) a
  have hb := reference_sites hv hi hq (fun x => (hf x).mono fun _ hh => hh.2) a
  have he : ∀ᵐ ξ ∂σ, V (a,ξ) = (energySum p a ξ).toReal - (energySum q a ξ).toReal := by
    filter_upwards [local_reference hv hi h.locallyFinite] with ξ hξ
    exact ev a ξ hξ
  have hn : (∫⁻ u, p u * ENNReal.ofReal (ρ^2 * g u)) ≠ ∞ := by
    rw [← h1]
    exact exp_total_finite (U:=fun ξ => V (a,ξ)) (hv.comp measurable_prodMk_left)
      (energySum_meas hq a) he ha hb (fun e => ht (h2.symm.trans e))
  exact ⟨hn,remove_lower_density hp hc (hg.mono fun _ h' => h'.1) hn⟩

#print axioms reference_sites
#print axioms weighted_finite
end Paper2.Canonical
end
