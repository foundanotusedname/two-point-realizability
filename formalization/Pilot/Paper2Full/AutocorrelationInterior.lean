import Pilot.Paper2Full.Interior
import Pilot.Paper2Full.TargetKernel

/-! At the autocorrelation, the radius uses the actual essential supremum. -/
open MeasureTheory Set Paper3.PoissonMarked
open scoped ENNReal
noncomputable section
namespace Paper2.PairProcess
set_option maxHeartbeats 1200000
variable {d : ℕ} {ρ α : ℝ} {w k : Space d → ℝ}

def supNorm (w : Space d → ℝ) : ℝ := (eLpNorm w ∞ volume).toReal

theorem density_sup (hi : Integrable w) (hn : ∀ x, 0 ≤ w x) (hm : (∫ x, w x) = 1)
    (hb : ∃ C : ℝ, 0 < C ∧ ∀ x, |w x| ≤ C) :
    0 < supNorm w ∧ ∀ᵐ x ∂volume, w x ≤ supNorm w := by
  obtain ⟨C,_,hc⟩ := hb
  have hl := memLp_top_of_bound hi.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x => (Real.norm_eq_abs (w x)).trans_le (hc x))
  have ht := hl.2.ne
  rw [eLpNorm_exponent_top] at ht
  have hb' : ∀ᵐ x ∂volume, w x ≤ supNorm w := by
    filter_upwards [enorm_ae_le_eLpNormEssSup w volume] with x hx
    unfold supNorm
    rw [eLpNorm_exponent_top]
    simpa only [toReal_enorm,Real.norm_eq_abs,abs_of_nonneg (hn x)] using ENNReal.toReal_mono ht hx
  refine ⟨?_,hb'⟩
  by_contra! h
  have hz : w =ᵐ[volume] 0 := hb'.mono fun x hx => le_antisymm (hx.trans h) (hn x)
  have h0 := (integral_eq_zero_iff_of_nonneg hn hi).mpr hz
  linarith

theorem autocorrelation_interior (hd : 0 < d) (hr : 0 < ρ) (ha : 0 < α)
    (hs : Continuous k) (hc : HasCompactSupport k) (hn : ∀ x, 0 ≤ k x) (hm : (∫ x, k x) = 1)
    (hsmall : α < min (1/(4 * supNorm (targetKernel k))) (1/(2 * Real.exp 1 * ρ))) :
    ∃ p ∈ interior (feasible d ρ), ⇑p.val.fst =ᵐ[volume] (fun x => α * targetKernel k x) := by
  have hi : Integrable k (volume : Measure (Space d)) := hs.integrable_of_hasCompactSupport hc
  have hwi := targetKernel_integrable hi
  have hwn := targetKernel_nonneg hn
  have hwm := targetKernel_mass hi hm
  obtain ⟨hC,hb⟩ := density_sup hwi hwn hwm (targetKernel_bounded hs hc)
  exact target_interior hd hr hwi hwn (targetKernel_even k) hwm hb hC ha hsmall

#print axioms supNorm
#print axioms density_sup
#print axioms autocorrelation_interior
end Paper2.PairProcess
end
