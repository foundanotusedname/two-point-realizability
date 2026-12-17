import Pilot.Paper2Full.RateReal

/-! Pointwise real moments of the insertion rate for a Gibbs update on
one window. The activity is fixed independently of the configuration. -/
open MeasureTheory Set Paper3.PoissonMarked Paper2.PairProcess Real
open scoped ENNReal
noncomputable section
namespace Paper2.WindowGNZ
set_option maxHeartbeats 1500000
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : Ω → Measure (Space d)} {s : Set (Space d)} {z : ℝ}
  {p q : Space d → ℝ≥0∞} {ρ : ℝ} {g : Space d → ℝ}

def localEnergy (p q : Space d → ℝ≥0∞) (a : Space d) (ξ : Measure (Space d)) :=
  (energySum p a ξ).toReal - (energySum q a ξ).toReal

theorem local_insertion [NeZero d] (h : IsPair P Z ρ g) (hs : MeasurableSet s)
    [NeZero (volume.restrict s)] (hz : 0 < z) (hp : Measurable p) (hq : Measurable q)
    (hsp : ∀ x, p (-x) = p x) (hsq : ∀ x, q (-x) = q x)
    (hd : Resamples P Z s (volume.restrict s) (ENNReal.ofReal z)
      (field (diff p) (diff q)) (interaction (diff p) (diff q)))
    (hneg : (∫⁻ u, q u) ≠ ∞) {c C : ℝ≥0∞} (hc : c ≠ 0) (hC : C ≠ ∞)
    (hg : ∀ᵐ u ∂volume, c ≤ ENNReal.ofReal (ρ^2 * g u) ∧ ENNReal.ofReal (ρ^2 * g u) ≤ C) :
    ∀ᵐ a ∂volume.restrict s,
      let L := fun ω => (rate p q z a (Z ω)).toReal
      let H := fun ω => localEnergy p q a (Z ω)
      (∀ᵐ ω ∂P, L ω = z * exp (-H ω)) ∧ Integrable L P ∧ Integrable H P ∧
      Integrable (fun ω => L ω * H ω) P ∧ (∫ ω, L ω ∂P) = ρ ∧
      (∫ ω, H ω ∂P) = ρ * ((∫⁻ u, p u).toReal - (∫⁻ u, q u).toReal) ∧
      (∫ ω, L ω * H ω ∂P) = (∫⁻ u, p u * ENNReal.ofReal (ρ^2*g u)).toReal -
        (∫⁻ u, q u * ENNReal.ofReal (ρ^2*g u)).toReal := by
  obtain ⟨hpg,hpos⟩ := finite_positive_part h hs ENNReal.ofReal_ne_top hp hq hsp hsq hd hneg hc hC hg
  have hqg : (∫⁻ u, q u * ENNReal.ofReal (ρ^2*g u)) ≠ ∞ := by
    have ht : (∫⁻ u, q u * C) ≠ ∞ := by
      rw [lintegral_mul_const _ hq]
      exact ENNReal.mul_ne_top hneg hC
    refine ne_of_lt (lt_of_le_of_lt (lintegral_mono_ae ?_) ht.lt_top)
    filter_upwards [hg] with u hu using mul_le_mul_left' hu.2 (q u)
  have hl := mean_rate h.measurable h.locallyFinite hs h.first (diff_meas hp) (diff_meas hq)
    (diff_symm hsp) (diff_symm hsq) hd
  have hp' := weighted_rate h hs (diff_meas hp) (diff_meas hq) (diff_symm hsp) (diff_symm hsq) hd hp
  have hq' := weighted_rate h hs (diff_meas hp) (diff_meas hq) (diff_symm hsp) (diff_symm hsq) hd hq
  filter_upwards [hl,hp',hq'] with a h0 h1 h2
  have ha := ordinary_rate h hp a
  have hb := ordinary_rate h hq a
  have aux := real_moments ((energySum_meas hp a).comp h.measurable)
    ((energySum_meas hq a).comp h.measurable) ((rate_meas hp hq z a).comp h.measurable)
    hz.le (fun _ => rfl) (P:=P) (ha.trans_ne (ENNReal.mul_ne_top hpos ENNReal.ofReal_ne_top))
    (hb.trans_ne (ENNReal.mul_ne_top hneg ENNReal.ofReal_ne_top)) (h0.trans_ne ENNReal.ofReal_ne_top)
    (h1.trans_ne hpg) (h2.trans_ne hqg)
  obtain ⟨h3,h4,h5,h6,h7,h8,h9⟩ := aux
  refine ⟨h3,h4,h5,h6,h7.trans ?_,h8.trans ?_,h9.trans ?_⟩
  · exact (congrArg ENNReal.toReal h0).trans (ENNReal.toReal_ofReal h.intensity_nonneg)
  · refine (congrArg₂ (· - ·) (congrArg ENNReal.toReal ha) (congrArg ENNReal.toReal hb)).trans ?_
    rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal h.intensity_nonneg]
    ring
  · exact congrArg₂ (· - ·) (congrArg ENNReal.toReal h1) (congrArg ENNReal.toReal h2)

#print axioms local_insertion
end Paper2.WindowGNZ
end
