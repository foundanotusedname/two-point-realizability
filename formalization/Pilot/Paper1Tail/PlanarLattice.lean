import Mathlib.MeasureTheory.Function.Floor
import Pilot.Paper1Tail.PlanarLocations
import Pilot.Paper1Tail.PlanarHierarchy

/-! Unit lattice cells as half-open Euclidean squares, with no exceptional
boundary cases in rounding or translation. -/
open MeasureTheory Paper1Full.Resampling Paper1Tail.Kernel Set
open scoped ENNReal Function
noncomputable section
namespace Paper1Tail.Planar.Lattice
set_option maxHeartbeats 1800000
abbrev Site := Grid 2

def point (a : Site) : Plane := (WithLp.equiv 2 (Fin 2 → ℝ)).symm (fun i => (a i : ℝ))
def index (x : Plane) : Site := fun i => ⌊x i + 1/2⌋
def square (a : Site) : Set Plane := {x | index x = a}

theorem point_apply (a : Site) (i : Fin 2) : point a i = (a i : ℝ) := rfl

theorem point_add (a b : Site) : point (a+b) = point a + point b := by
  ext i
  simp [point_apply]

theorem point_sub (a b : Site) : point (a-b) = point a - point b := by
  ext i
  simp [point_apply]

theorem point_zero : point 0 = 0 := by ext i; simp [point_apply]

theorem index_zero : index 0 = 0 := by
  ext i
  norm_num [index,Int.floor_eq_iff]

theorem index_translate (a : Site) (x : Plane) : index (point a + x) = a + index x := by
  ext i
  simp only [index,PiLp.add_apply,point_apply,add_assoc,Int.floor_intCast_add,Pi.add_apply]

theorem index_point (a : Site) : index (point a) = a := by
  simpa [index_zero] using index_translate a 0

theorem point_injective : Function.Injective point := Function.LeftInverse.injective index_point

theorem index_meas : Measurable index := by
  apply measurable_pi_lambda
  intro i
  exact (((measurable_pi_apply i).comp (PiLp.volume_preserving_equiv (Fin 2)).measurable).add_const (1/2:ℝ)).floor

theorem square_meas (a : Site) : MeasurableSet (square a) := index_meas (measurableSet_singleton a)

theorem square_disjoint : Pairwise (Disjoint on square) := by
  intro a b hab
  exact Set.disjoint_left.mpr fun _ ha hb => hab (ha.symm.trans hb)

theorem square_cover : ⋃ a, square a = univ := by
  exact eq_univ_of_forall fun x => mem_iUnion.mpr ⟨index x,rfl⟩

theorem square_description (a : Site) : square a = (WithLp.equiv 2 (Fin 2 → ℝ)) ⁻¹'
    (Set.pi univ fun i => Ico ((a i:ℝ)-1/2) ((a i:ℝ)+1/2)) := by
  ext x
  simp only [square,mem_setOf_eq,funext_iff,index,Int.floor_eq_iff,mem_preimage,mem_pi,mem_univ,
    forall_const,mem_Ico]
  apply forall_congr'
  intro i
  change _ ↔ (a i : ℝ) - 1/2 ≤ x i ∧ x i < (a i : ℝ) + 1/2
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem square_volume (a : Site) : volume (square a) = 1 := by
  have h := PiLp.volume_preserving_equiv (Fin 2)
  rw [square_description,h.measure_preimage (MeasurableSet.pi Set.countable_univ
    (fun _ _ => measurableSet_Ico)).nullMeasurableSet,Real.volume_pi_Ico]
  simp only [show ∀ i, ((a i:ℝ)+1/2)-((a i:ℝ)-1/2) = 1 from fun i => by ring, ENNReal.ofReal_one, Finset.prod_const_one]

theorem index_close (x : Plane) : dist x (point (index x)) < 1 := by
  have hc (i : Fin 2) : ‖(x-point (index x)) i‖^2 ≤ 1/4 := by
    simp only [PiLp.sub_apply,point_apply,Real.norm_eq_abs,sq_abs,index]
    have h := Int.floor_le (x i+1/2)
    have g := Int.lt_floor_add_one (x i+1/2)
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr g.le)]
  rw [dist_eq_norm]
  have e : ‖x - point (index x)‖^2 ≤ 1/2 := by
    rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two]
    linarith [hc 0,hc 1]
  nlinarith

#print axioms point_add
#print axioms point_sub
#print axioms point_zero
#print axioms index_zero
#print axioms index_translate
#print axioms index_point
#print axioms point_injective
#print axioms index_meas
#print axioms square_meas
#print axioms square_disjoint
#print axioms square_cover
#print axioms square_description
#print axioms square_volume
#print axioms index_close
end Paper1Tail.Planar.Lattice
end
