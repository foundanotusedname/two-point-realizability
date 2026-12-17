import Pilot.Paper2Full.PeriodMeanMeasure
import Pilot.Paper2Full.PeriodCountingLaw

/-! Convert the exact first-moment formula back to the Euclidean counting law. -/
open Set MeasureTheory Paper2.WindowGNZ Paper3.PoissonMarked
open scoped ENNReal
noncomputable section
namespace Paper2.Period
set_option maxHeartbeats 2900000
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

theorem coordinate_mean_measure (X : Ω → Set (Fin d → ℝ))
    (hx : ∀ u, ∀ K : Set (Fin d → ℝ), IsCompact K → (X u ∩ K).Finite)
    (hm : Measurable (fun u => (coordinateConfig (X u) (hx u)).val))
    {ρ : ℝ} (hr : 0 < ρ)
    (h : ∀ g : (Fin d → ℝ) → ℝ, Continuous g → HasCompactSupport g →
      (∫ u, observable (fun y : Fin 1 → Fin d → ℝ => g (y 0)) (X u) ∂P) = ρ * ∫ y, g y) :
    (P.map (fun u => (coordinateConfig (X u) (hx u)).val)).bind id = ENNReal.ofReal ρ • volume := by
  refine law_mean_measure P _ hm (fun u => (coordinateConfig (X u) (hx u)).property) hr ?_
  intro f hf hs
  let e := EuclideanSpace.equiv (Fin d) ℝ
  let g := f ∘ e.symm
  have hg : Continuous g := hf.comp e.symm.continuous
  have hk : HasCompactSupport g := by
    have hK : IsCompact (e '' tsupport f) := hs.image e.continuous
    refine hK.of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_ hK.isClosed)
    intro x hx'
    exact ⟨e.symm x,subset_tsupport f (show e.symm x ∈ Function.support f from hx'),e.apply_symm_apply x⟩
  have he : MeasurePreserving e volume volume := PiLp.volume_preserving_equiv (Fin d)
  have hi : (∫ y, g y) = ∫ x, f x := by
    calc
      _ = ∫ y, g y ∂Measure.map e volume := by rw [he.map_eq]
      _ = ∫ x, g (e x) := integral_map he.measurable.aemeasurable hg.measurable.aestronglyMeasurable
      _ = _ := by simp only [g,Function.comp_apply,ContinuousLinearEquiv.symm_apply_apply]
  refine Eq.trans ?_ ((h g hg hk).trans (congrArg (fun r => ρ * r) hi))
  exact integral_congr_ae (ae_of_all _ fun u => coordinate_integral (X u) (hx u) hf hs)

#print axioms coordinate_mean_measure
end Paper2.Period
