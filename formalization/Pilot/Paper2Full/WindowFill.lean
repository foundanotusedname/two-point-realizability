import Pilot.Paper2Full.FiniteGNZ
import Mathlib.MeasureTheory.Measure.GiryMonad

/-! From ordered lists to full configurations, retaining multiplicities in the Campbell sum. -/
open MeasureTheory Set Paper2.FiniteGNZ
open scoped ENNReal
noncomputable section
namespace Paper2.WindowGNZ
variable {E : Type} [MeasurableSpace E] {n : ℕ}

def fill (η : Measure E) (x : Fin n → E) := η + ∑ i, Measure.dirac (x i)

theorem fill_meas (η : Measure E) (m : ℕ) : Measurable (fill (n:=m) η) :=
  measurable_const.add (Finset.measurable_sum _ fun i _ =>
    Measure.measurable_dirac.comp (measurable_pi_apply i))

theorem fill_rest (η : Measure E) (x : Fin (n+1) → E) (i : Fin (n+1)) :
    fill η (rest i x) + Measure.dirac (x i) = fill η x := by
  unfold fill rest
  rw [Fin.sum_univ_succAbove (fun j => Measure.dirac (x j)) i]
  rw [add_assoc,add_comm (∑ j : Fin n, Measure.dirac (x (i.succAbove j))) (Measure.dirac (x i))]

def marked (η : Measure E) (G : E → Measure E → ℝ≥0∞) (m : ℕ)
    (p : E × (Fin m → E)) := G p.1 (fill η p.2 + Measure.dirac p.1)

theorem marked_meas (η : Measure E) {G : E → Measure E → ℝ≥0∞}
    (hg : Measurable (Function.uncurry G)) (m : ℕ) : Measurable (marked η G m) :=
  hg.comp (measurable_fst.prodMk (((fill_meas η m).comp measurable_snd).add
    (Measure.measurable_dirac.comp measurable_fst)))

theorem full_sum (η : Measure E) {G : E → Measure E → ℝ≥0∞}
    (hg : Measurable (Function.uncurry G)) (h0 : ∀ᵐ a ∂η, ∀ ξ, G a ξ = 0) (x : Fin n → E) :
    (∫⁻ a, G a (fill η x) ∂fill η x) = deleted (marked η G) n x := by
  have h : (∫⁻ a, G a (fill η x) ∂η) = 0 := by
    refine (lintegral_congr_ae (g:=fun _ => 0) ?_).trans (by simp)
    filter_upwards [h0] with a ha using ha _
  have hm : Measurable (fun a => G a (fill η x)) := hg.comp (measurable_id.prodMk measurable_const)
  rw [show fill η x = η + ∑ i, Measure.dirac (x i) from rfl,lintegral_add_measure,
    lintegral_finset_sum_measure]
  change (∫⁻ a, G a (fill η x) ∂η) + (∑ i, ∫⁻ a, G a (fill η x) ∂Measure.dirac (x i)) = _
  simp only [h,zero_add,lintegral_dirac' _ hm]
  cases n with
  | zero => simp [deleted]
  | succ n => simp only [deleted,marked,fill_rest]

#print axioms fill_meas
#print axioms fill_rest
#print axioms marked_meas
#print axioms full_sum
end Paper2.WindowGNZ
end
