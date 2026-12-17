import Pilot.Paper2Full.PeriodTemplate
import Pilot.Paper3Full.PoissonLocal
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Lattice coordinates, the half-open physical window, and its Jacobian. -/
open Matrix Set Metric Filter MeasureTheory Paper3.PoissonMarked Paper2.Period
open scoped ENNReal Topology Classical
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 1400000
variable {d m : ℕ}

def coordinates (A : Matrix (Fin d) (Fin d) ℝ) (x : Space d) : Fin d → ℝ :=
  A⁻¹ *ᵥ (EuclideanSpace.equiv (Fin d) ℝ x)

theorem coordinates_continuous (A : Matrix (Fin d) (Fin d) ℝ) : Continuous (coordinates A) := by
  exact (A⁻¹).toLin'.continuous_of_finiteDimensional.comp (EuclideanSpace.equiv (Fin d) ℝ).continuous

theorem coordinates_add (A : Matrix (Fin d) (Fin d) ℝ) (x y : Space d) :
    coordinates A (x + y) = coordinates A x + coordinates A y := by
  simp only [coordinates,map_add,mulVec_add]

def latticeBox (A : Matrix (Fin d) (Fin d) ℝ) (M : ℕ) : Set (Space d) :=
  coordinates A ⁻¹' (univ.pi fun _ => Ico (0:ℝ) (M:ℝ))

theorem latticeBox_measurable (A : Matrix (Fin d) (Fin d) ℝ) (M : ℕ) :
    MeasurableSet (latticeBox A M) :=
  (MeasurableSet.univ_pi fun _ => measurableSet_Ico).preimage (coordinates_continuous A).measurable

theorem latticeBox_volume (A : Matrix (Fin d) (Fin d) ℝ) (ha : IsUnit A.det) (M : ℕ) :
    volume (latticeBox A M) = ENNReal.ofReal (|A.det| * (M:ℝ)^d) := by
  let s : Set (Fin d → ℝ) := univ.pi fun _ => Ico (0:ℝ) (M:ℝ)
  have hs : MeasurableSet s := MeasurableSet.univ_pi fun _ => measurableSet_Ico
  let B := A⁻¹
  have hB : B.det ≠ 0 := by rw [show B = A⁻¹ from rfl, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]; exact inv_ne_zero ha.ne_zero
  have hm := B.toLin'.continuous_of_finiteDimensional.measurable
  have hp : MeasurePreserving (WithLp.equiv 2 (Fin d → ℝ)) := PiLp.volume_preserving_equiv (Fin d)
  change volume ((WithLp.equiv 2 (Fin d → ℝ)) ⁻¹' (B.toLin' ⁻¹' s)) = _
  rw [hp.measure_preimage (hs.preimage hm).nullMeasurableSet, ← Measure.map_apply hm hs,
    Real.map_matrix_volume_pi_eq_smul_volume_pi hB, Measure.smul_apply, smul_eq_mul]
  rw [ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_pow (Nat.cast_nonneg M)]
  simp [B,s,Matrix.det_nonsing_inv,Ring.inverse_eq_inv,volume_pi_pi,Real.volume_Ico]

#print axioms coordinates_continuous
#print axioms coordinates_add
#print axioms latticeBox_measurable
#print axioms latticeBox_volume
end Paper2.Selection
end
