import Pilot.Paper2Full.WeightedRate
import Pilot.Paper2Full.PositiveEnergy

/-! Finiteness of the repulsive part follows from a nontrivial Gibbs window
and two-sided bounds on the pair density. No bound on the repulsive part
is imposed in the hypotheses. -/
open MeasureTheory Set Paper3.PoissonMarked Paper2.PairProcess
open scoped ENNReal
noncomputable section
namespace Paper2.WindowGNZ
set_option maxHeartbeats 1400000
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : Ω → Measure (Space d)} {s : Set (Space d)} {z : ℝ≥0∞}
  {p q : Space d → ℝ≥0∞} {ρ : ℝ} {g : Space d → ℝ}

def diff (p : Space d → ℝ≥0∞) (a b : Space d) := p (a-b)

theorem diff_meas (hp : Measurable p) : Measurable (Function.uncurry (diff p)) :=
  hp.comp (measurable_fst.sub measurable_snd)

theorem diff_symm (hp : ∀ x, p (-x) = p x) (a b : Space d) : diff p a b = diff p b a := by
  simpa only [neg_sub,diff] using hp (b-a)

theorem finite_positive_part [NeZero d] (h : IsPair P Z ρ g) (hs : MeasurableSet s)
    [NeZero (volume.restrict s)] (hz : z ≠ ∞) (hp : Measurable p) (hq : Measurable q)
    (hsp : ∀ x, p (-x) = p x) (hsq : ∀ x, q (-x) = q x)
    (hd : Resamples P Z s (volume.restrict s) z
      (field (diff p) (diff q)) (interaction (diff p) (diff q)))
    (hneg : (∫⁻ u, q u) ≠ ∞) {c C : ℝ≥0∞} (hc : c ≠ 0) (hC : C ≠ ∞)
    (hg : ∀ᵐ u ∂volume, c ≤ ENNReal.ofReal (ρ^2 * g u) ∧ ENNReal.ofReal (ρ^2 * g u) ≤ C) :
    (∫⁻ u, p u * ENNReal.ofReal (ρ^2 * g u)) ≠ ∞ ∧ (∫⁻ u, p u) ≠ ∞ := by
  have hn : (∫⁻ u, q u * ENNReal.ofReal (ρ^2 * g u)) ≠ ∞ := by
    have ht : (∫⁻ u, q u * C) ≠ ∞ := by
      rw [lintegral_mul_const _ hq]
      exact ENNReal.mul_ne_top hneg hC
    refine ne_of_lt (lt_of_le_of_lt (lintegral_mono_ae ?_) ht.lt_top)
    filter_upwards [hg] with u hu using mul_le_mul_left' hu.2 (q u)
  have hp' := weighted_rate h hs (diff_meas hp) (diff_meas hq) (diff_symm hsp) (diff_symm hsq) hd hp
  have hq' := weighted_rate h hs (diff_meas hp) (diff_meas hq) (diff_symm hsp) (diff_symm hsq) hd hq
  obtain ⟨a,ha,hb⟩ := (hp'.and hq').exists
  have hA : Measurable (fun ω => ∫⁻ y, p (a-y) ∂Z ω) :=
    (Measure.measurable_lintegral (hp.comp (measurable_const.sub measurable_id))).comp h.measurable
  have hB : Measurable (fun ω => ∫⁻ y, q (a-y) ∂Z ω) :=
    (Measure.measurable_lintegral (hq.comp (measurable_const.sub measurable_id))).comp h.measurable
  have hm : (∫⁻ u, p u * ENNReal.ofReal (ρ^2 * g u)) ≠ ∞ := by
    rw [← ha]
    exact positive_moment_finite hz hA hB (hb.trans_ne hn)
  exact ⟨hm,remove_lower_density hp hc (hg.mono fun _ hu => hu.1) hm⟩

#print axioms diff_meas
#print axioms diff_symm
#print axioms finite_positive_part
end Paper2.WindowGNZ
end
