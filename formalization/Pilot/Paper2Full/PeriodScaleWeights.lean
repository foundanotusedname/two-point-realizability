import Mathlib
import Pilot.Paper2Full.WindowWeight
import Pilot.Paper3Full.PoissonLocal

/-!
# Transport of the exterior and interaction weights under dilation

The scalar attached to the reference activity will enter via the Jacobian.
Here the configuration measure is pushed forward, including the exterior
atoms, and the pair potential is pulled back by the inverse dilation.
-/

open Set MeasureTheory Paper2.WindowGNZ Paper2.FiniteGNZ Paper3.PoissonMarked
open scoped ENNReal ContDiff
noncomputable section
namespace Paper2.Period

set_option maxHeartbeats 2100000
variable {d n : ℕ} {a : ℝ}

theorem transported_potential (ha : 0 < a) {v : Space d → ℝ} {M : ℝ}
    (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v)
    (hb : ∀ x, v x ∈ Icc 0 M) (hr : ∀ x y, ‖x‖ = ‖y‖ → v x = v y) :
    let w := fun x : Space d => v (a⁻¹ • x)
    ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧ (∀ x, w x ∈ Icc 0 M) ∧
      (∀ x y, ‖x‖ = ‖y‖ → w x = w y) ∧ ∀ x, w (a • x) = v x := by
  refine ⟨hv.comp (contDiff_const.smul contDiff_id),?_,fun _ => hb _,?_,?_⟩
  · have hi : Continuous (fun x : Space d => a • x) := continuous_const.smul continuous_id
    apply (hc.image hi).of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ (hc.image hi).isClosed
    exact fun x hx => ⟨a⁻¹ • x,subset_tsupport v hx,smul_inv_smul₀ ha.ne' x⟩
  · intro x y he
    apply hr
    rw [norm_smul,norm_smul,he]
  · intro x
    exact congrArg v (inv_smul_smul₀ ha.ne' x)

theorem transported_fill (η : Measure (Space d)) (x : Fin n → Space d) (a : ℝ) :
    (fill η x).map (fun y => a • y) = fill (η.map (fun y => a • y)) (a • x) := by
  have hm : Measurable (fun y : Space d => a • y) := measurable_const.smul measurable_id
  unfold fill
  rw [Measure.map_add _ _ hm]
  congr 1
  simp only [← Measure.mapₗ_apply_of_measurable hm,map_sum]
  simp only [Measure.mapₗ_apply_of_measurable hm,Measure.map_dirac hm,Pi.smul_apply]

theorem transported_field (ha : a ≠ 0) (η : Measure (Space d)) (x : Space d)
    (p q : Space d → Space d → ℝ≥0∞) :
    field (fun u v => p (a⁻¹ • u) (a⁻¹ • v)) (fun u v => q (a⁻¹ • u) (a⁻¹ • v))
      (η.map (fun y => a • y)) (a • x) = field p q η x := by
  let e : Space d ≃ᵐ Space d := (Homeomorph.smul (isUnit_iff_ne_zero.2 ha).unit).toMeasurableEquiv
  have h (r : Space d → Space d → ℝ≥0∞) :
      (∫⁻ y, r (a⁻¹ • a • x) (a⁻¹ • y) ∂(η.map (fun y => a • y))) = ∫⁻ y, r x y ∂η := by
    change (∫⁻ y, r (a⁻¹ • a • x) (a⁻¹ • y) ∂η.map e) = _
    rw [lintegral_map_equiv]
    apply lintegral_congr
    intro y
    change r (a⁻¹ • a • x) (a⁻¹ • a • y) = _
    rw [inv_smul_smul₀ ha,inv_smul_smul₀ ha]
  unfold field
  rw [h p,h q]

theorem transported_interaction (ha : a ≠ 0) (x y : Space d)
    (p q : Space d → Space d → ℝ≥0∞) :
    interaction (fun u v => p (a⁻¹ • u) (a⁻¹ • v)) (fun u v => q (a⁻¹ • u) (a⁻¹ • v))
      (a • x) (a • y) = interaction p q x y := by
  simp only [interaction,inv_smul_smul₀ ha]

theorem transported_weight (ha : a ≠ 0) (η : Measure (Space d)) (x : Fin n → Space d)
    (p q : Space d → Space d → ℝ≥0∞) :
    let p' := fun u v => p (a⁻¹ • u) (a⁻¹ • v)
    let q' := fun u v => q (a⁻¹ • u) (a⁻¹ • v)
    weight (field p' q' (η.map (fun y => a • y))) (interaction p' q') (a • x) =
      weight (field p q η) (interaction p q) x := by
  simp only [weight,pairs,Pi.smul_apply,transported_field ha,transported_interaction ha]

#print axioms transported_potential
#print axioms transported_fill
#print axioms transported_field
#print axioms transported_interaction
#print axioms transported_weight

end Paper2.Period
