import Pilot.Paper2Full.PeriodScaleWeights
import Pilot.Paper2Full.WindowResample

/-!
# Jacobian of a grand canonical update on every particle stratum

The change of variables uses the product Lebesgue measure, before
normalizing the unordered law. It includes the empty stratum.
-/

open Set MeasureTheory Paper2.WindowGNZ Paper2.FiniteGNZ Paper3.PoissonMarked
open scoped ENNReal
noncomputable section
namespace Paper2.Period

set_option maxHeartbeats 2500000
variable {d n : ℕ} {a : ℝ} {s : Set (Space d)}

theorem scaled_stratum_map (ha : 0 < a) (hs : MeasurableSet s) (n : ℕ) :
    (tuples (volume.restrict ((fun y => a • y) ⁻¹' s)) n).map (fun x => a • x) =
      (ENNReal.ofReal ((a ^ d)⁻¹)) ^ n • tuples (volume.restrict s) n := by
  let T := Set.pi Set.univ (fun _ : Fin n => s)
  have hT : MeasurableSet T := MeasurableSet.univ_pi (fun _ => hs)
  have he : (tuples (volume.restrict ((fun y => a • y) ⁻¹' s)) n) =
      (volume : Measure (Fin n → Space d)).restrict ((fun x => a • x) ⁻¹' T) := by
    have he' : (fun x : Fin n → Space d => a • x) ⁻¹' T =
        Set.pi Set.univ (fun _ : Fin n => (fun y => a • y) ⁻¹' s) := by rfl
    simp only [he',volume_pi,Measure.restrict_pi_pi,tuples]
  have ht : tuples (volume.restrict s) n = (volume : Measure (Fin n → Space d)).restrict T := by
    unfold T
    simp only [volume_pi,Measure.restrict_pi_pi,tuples]
  have hd : Module.finrank ℝ (Fin n → Space d) = d * n := by
    simp [Space,Module.finrank_pi_fintype,mul_comm]
  have hm : Measurable (fun y : Fin n → Space d => a • y) :=
    (continuous_const.smul continuous_id).measurable
  haveI : Measure.IsAddHaarMeasure (volume : Measure (Fin n → Space d)) := by
    rw [volume_pi]
    exact Measure.pi.isAddHaarMeasure (fun _ : Fin n => (volume : Measure (Space d)))
  rw [he,ht,← Measure.restrict_map hm hT,Measure.map_addHaar_smul _ ha.ne',hd,
    abs_of_nonneg (by positivity : 0 ≤ (a ^ (d*n))⁻¹),pow_mul,← inv_pow,
    ENNReal.ofReal_pow (by positivity),Measure.restrict_smul]

theorem scaled_stratum_integral (ha : 0 < a) (hs : MeasurableSet s) (z : ℝ≥0∞)
    (G : (Fin n → Space d) → ℝ≥0∞) :
    coeff z n * (∫⁻ x, G (a • x) ∂tuples (volume.restrict ((fun y => a • y) ⁻¹' s)) n) =
      coeff (z * ENNReal.ofReal ((a ^ d)⁻¹)) n * ∫⁻ x, G x ∂tuples (volume.restrict s) n := by
  let e : (Fin n → Space d) ≃ᵐ (Fin n → Space d) :=
    (Homeomorph.smul (isUnit_iff_ne_zero.2 ha.ne').unit).toMeasurableEquiv
  have h := lintegral_map_equiv (μ := tuples (volume.restrict ((fun y => a • y) ⁻¹' s)) n) G e
  change (∫⁻ x, G x ∂(tuples (volume.restrict ((fun y => a • y) ⁻¹' s)) n).map
    (fun x => a • x)) = ∫⁻ x, G (a • x) ∂tuples (volume.restrict ((fun y => a • y) ⁻¹' s)) n at h
  rw [← h,scaled_stratum_map ha hs,lintegral_smul_measure,smul_eq_mul]
  unfold coeff
  rw [mul_pow,div_eq_mul_inv,div_eq_mul_inv]
  ac_rfl

theorem scaled_partition (ha : 0 < a) (hs : MeasurableSet s) (z : ℝ≥0∞)
    (η : Measure (Space d)) (p q : Space d → Space d → ℝ≥0∞) :
    let p' := fun u v => p (a⁻¹ • u) (a⁻¹ • v)
    let q' := fun u v => q (a⁻¹ • u) (a⁻¹ • v)
    partition (volume.restrict s) (z * ENNReal.ofReal ((a ^ d)⁻¹))
      (field p' q' (η.map (fun y => a • y))) (interaction p' q') =
    partition (volume.restrict ((fun y => a • y) ⁻¹' s)) z (field p q η) (interaction p q) := by
  dsimp only [partition]
  apply tsum_congr
  intro n
  rw [← scaled_stratum_integral ha hs]
  simp only [transported_weight ha.ne']

theorem scaled_update_average (ha : 0 < a) (hs : MeasurableSet s) (z : ℝ≥0∞)
    (η : Measure (Space d)) (p q : Space d → Space d → ℝ≥0∞) (H : Measure (Space d) → ℝ≥0∞) :
    let p' := fun u v => p (a⁻¹ • u) (a⁻¹ • v)
    let q' := fun u v => q (a⁻¹ • u) (a⁻¹ • v)
    Paper2.FiniteGNZ.average (volume.restrict s) (z * ENNReal.ofReal ((a ^ d)⁻¹))
      (field p' q' (η.map (fun y => a • y))) (interaction p' q')
      (fun _ x => H (fill (η.map (fun y => a • y)) x)) =
    Paper2.FiniteGNZ.average (volume.restrict ((fun y => a • y) ⁻¹' s)) z
      (field p q η) (interaction p q) (fun _ x => H ((fill η x).map (fun y => a • y))) := by
  dsimp only [Paper2.FiniteGNZ.average]
  rw [scaled_partition ha hs]
  apply congrArg (fun t => (partition (volume.restrict ((fun y => a • y) ⁻¹' s)) z
    (field p q η) (interaction p q))⁻¹ * t)
  apply tsum_congr
  intro n
  rw [← scaled_stratum_integral ha hs]
  simp only [transported_weight ha.ne',transported_fill]

#print axioms scaled_stratum_map
#print axioms scaled_stratum_integral
#print axioms scaled_partition
#print axioms scaled_update_average

end Paper2.Period
