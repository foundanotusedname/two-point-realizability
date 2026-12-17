import Pilot.Paper2Full.RadialWindow

/-! A deterministic interior event for the uniform choice of the origin.
It handles an arbitrary compact observation region in Euclidean space. -/
open Matrix Set Metric Filter MeasureTheory Paper3.PoissonMarked
open scoped ENNReal Topology Classical
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 1600000
variable {d : ℕ}

def interiorOrigins (A : Matrix (Fin d) (Fin d) ℝ) (M : ℕ) (t : ℝ) : Set (Space d) :=
  coordinates A ⁻¹' (univ.pi fun _ => Ico t ((M:ℝ)-t))

theorem interior_measurable (A : Matrix (Fin d) (Fin d) ℝ) (M : ℕ) (t : ℝ) :
    MeasurableSet (interiorOrigins A M t) :=
  (MeasurableSet.univ_pi fun _ => measurableSet_Ico).preimage (coordinates_continuous A).measurable

theorem interior_in_window (A : Matrix (Fin d) (Fin d) ℝ) (M : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    interiorOrigins A M t ⊆ latticeBox A M := by
  intro y hy i hi
  have h : coordinates A y i ∈ Ico t ((M:ℝ)-t) := hy i hi
  exact ⟨ht.trans h.1, h.2.trans_le (sub_le_self _ ht)⟩

theorem good_origins (A : Matrix (Fin d) (Fin d) ℝ) {K : Set (Space d)} (hK : IsCompact K) :
    ∃ t : ℝ, 0 ≤ t ∧ ∀ M : ℕ, ∀ y ∈ interiorOrigins A M t, ∀ x ∈ K, x+y ∈ latticeBox A M := by
  obtain ⟨B,hB⟩ := (hK.image (coordinates_continuous A)).isBounded.exists_norm_le
  let t := max B 0
  have ht : 0 ≤ t := le_max_right _ _
  refine ⟨t,ht,?_⟩
  intro M y hy x hx i hi
  have hu := (pi_norm_le_iff_of_nonneg ht).mp ((hB _ ⟨x,hx,rfl⟩).trans (le_max_left _ _)) i
  rw [Real.norm_eq_abs,abs_le] at hu
  have hv : coordinates A y i ∈ Ico t ((M:ℝ)-t) := hy i hi
  change coordinates A (x+y) i ∈ Ico (0:ℝ) (M:ℝ)
  rw [coordinates_add,Pi.add_apply]
  constructor <;> linarith only [hu.1,hu.2,hv.1,hv.2]

theorem interior_volume (A : Matrix (Fin d) (Fin d) ℝ) (ha : IsUnit A.det) (M : ℕ)
    {t : ℝ} (ht : 2*t ≤ (M:ℝ)) :
    volume (interiorOrigins A M t) = ENNReal.ofReal (|A.det| * ((M:ℝ)-2*t)^d) := by
  let s : Set (Fin d → ℝ) := univ.pi fun _ => Ico t ((M:ℝ)-t)
  have hs : MeasurableSet s := MeasurableSet.univ_pi fun _ => measurableSet_Ico
  let B := A⁻¹
  have hB : B.det ≠ 0 := by
    rw [show B = A⁻¹ from rfl, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    exact inv_ne_zero ha.ne_zero
  have hm := B.toLin'.continuous_of_finiteDimensional.measurable
  have hp : MeasurePreserving (WithLp.equiv 2 (Fin d → ℝ)) := PiLp.volume_preserving_equiv (Fin d)
  change volume ((WithLp.equiv 2 (Fin d → ℝ)) ⁻¹' (B.toLin' ⁻¹' s)) = _
  rw [hp.measure_preimage (hs.preimage hm).nullMeasurableSet, ← Measure.map_apply hm hs,
    Real.map_matrix_volume_pi_eq_smul_volume_pi hB, Measure.smul_apply, smul_eq_mul,
    ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_pow (sub_nonneg.mpr ht)]
  simp [B,s,Matrix.det_nonsing_inv,Ring.inverse_eq_inv,volume_pi_pi,Real.volume_Ico,
    show (M:ℝ)-t-t=(M:ℝ)-2*t by ring]

#print axioms interior_measurable
#print axioms interior_in_window
#print axioms good_origins
#print axioms interior_volume
end Paper2.Selection
end
