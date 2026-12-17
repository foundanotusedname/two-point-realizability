import Pilot.Paper2Full.PeriodSimpleIntensity
import Pilot.Paper2Full.PeriodEnvelope
import Pilot.Paper2Full.PeriodCountFourth

/-!
# The target assumptions in terms of the original point-process distribution

The intensity is the density of its mean measure. Only compact-window second
moments enter the sampling step. No ergodicity is needed for the target law.
-/
open Set MeasureTheory Paper2.WindowGNZ Paper3.PoissonMarked
open scoped ENNReal
noncomputable section
namespace Paper2.Period
set_option maxHeartbeats 2600000
variable {d : ℕ} {P : Measure (Measure (Space d))} {B : Measure (SimpleSpace d)}

theorem target_mass_integrable (hb : B.map Subtype.val = P)
    (hi : ∀ C : Set (Space d), IsCompact C → Integrable (fun ξ => (ξ C).toReal ^ 2) P) (r : ℝ) :
    Integrable (fun u => massAt simpleRead simpleRead_finite r u ^ 2) B := by
  let K := window (Fin d) r
  let e := EuclideanSpace.equiv (Fin d) ℝ
  have hk : IsCompact K := compact_window r
  have hke : IsCompact (e ⁻¹' K) := by
    rw [show e ⁻¹' K = e.symm '' K by ext x; simp [e]]
    exact hk.image e.symm.continuous
  have hem (u : SimpleSpace d) : massAt simpleRead simpleRead_finite r u = (u.val (e ⁻¹' K)).toReal := by
    have he := congrArg ENNReal.toReal (coordinate_count (simpleRead u) (simpleRead_finite u) hk)
    rw [simpleRead_val,ENNReal.toReal_natCast,Set.ncard_eq_toFinset_card _ (simpleRead_finite u K hk)] at he
    exact he.symm
  have hp : MeasurePreserving (fun u : SimpleSpace d => u.val) B P := ⟨measurable_subtype_coe,hb⟩
  simp only [hem]
  exact (hp.integrable_comp (hi _ hke).aestronglyMeasurable).mpr (hi _ hke)

theorem target_first_mean (hb : B.map Subtype.val = P) {ρ : ℝ} (hr : 0 < ρ)
    (hmean : P.bind id = ENNReal.ofReal ρ • volume) :
    ∀ f : (Fin d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
      (∫ u, observable (fun y : Fin 1 → Fin d → ℝ => f (y 0)) (simpleRead u) ∂B) =
        ρ * ∫ y, f y := by
  have hraw (g : Space d → ℝ) (hc : Continuous g) (hk : HasCompactSupport g) (hn : ∀ y, 0 ≤ g y) :
      (∫⁻ ξ, ∫⁻ y, ENNReal.ofReal (g y) ∂ξ ∂P) = ENNReal.ofReal ρ * ENNReal.ofReal (∫ y, g y) := by
    have he := Measure.lintegral_bind (m:=P) (show AEMeasurable id P from measurable_id.aemeasurable)
      (hc.measurable.ennreal_ofReal.aemeasurable (μ:=P.bind id))
    rw [hmean,lintegral_smul_measure,smul_eq_mul] at he
    rw [ofReal_integral_eq_lintegral_ofReal (hc.integrable_of_hasCompactSupport hk) (ae_of_all _ hn)]
    exact he.symm
  simpa only [ENNReal.toReal_ofReal hr.le] using simpleRead_signed_mean hb ENNReal.ofReal_ne_top hraw

#print axioms target_mass_integrable
#print axioms target_first_mean
end Paper2.Period
