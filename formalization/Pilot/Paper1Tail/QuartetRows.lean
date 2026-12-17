import Pilot.Paper1Tail.QuartetIdle
import Pilot.Paper1Tail.QuartetSquare

/-! Horizontal pairs and ordered requests each generate two rows. They are
exclusive at a given root by uniqueness of the covering tile. -/
open MeasureTheory Paper1Full.Resampling Paper1Full.Conservation Paper1Tail.Pairing Paper1Tail.Request
open Paper1Tail.Reserve Paper1Tail.QuartetSwitch
noncomputable section
namespace Paper1Tail.Square
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000
variable {K d : ℕ} {i j : Fin d} {L A : ℝ} {P : Grid d → ℝ} {x : Grid d}

def rows (j : Fin d) (E : Grid d → Set (Fields d)) (x : Grid d) := E x ∪ E (x-unitVec j)

theorem rows_meas (j : Fin d) {E : Grid d → Set (Fields d)} (hm : ∀ x, MeasurableSet (E x))
    (x : Grid d) : MeasurableSet (rows j E x) := (hm x).union (hm _)

theorem rows_shift (j : Fin d) {E : Grid d → Set (Fields d)}
    (ha : ∀ x b, E (b+x) = move b ⁻¹' E x) (x b : Grid d) :
    rows j E (b+x) = move b ⁻¹' rows j E x := by
  rw [rows,add_sub_assoc,ha x b,ha (x-unitVec j) b,rows,Set.preimage_union]

theorem rows_prob (hij : i ≠ j) {E : Grid d → Set (Fields d)}
    (hm : ∀ x, MeasurableSet (E x)) (hr : ∀ x, ∀ ω ∈ E x, ω.1.1 ∈ reserved x)
    (ha : ∀ x b, E (b+x) = move b ⁻¹' E x) (x : Grid d) :
    (source d).real (rows j E x) = 2*(source d).real (E 0) := by
  haveI : IsProbabilityMeasure (inputs d) := by infer_instance
  haveI : IsProbabilityMeasure (source d) := by infer_instance
  have hd : Disjoint (E x) (E (x-unitVec j)) := by
    refine Set.disjoint_left.mpr fun ω hx hy => ?_
    have h := tile_index hij (ω:=ω.1.1) (x:=x) (p:=(false,false)) (q:=(false,true))
      (by simpa [offset,step] using hr x ω hx) (by simpa [offset,step] using hr _ ω hy)
    cases h
  have he (u : Grid d) : (source d).real (E u) = (source d).real (E 0) := by
    have h := ha 0 u
    rw [add_zero] at h
    rw [h,(source_shift u).measureReal_preimage (hm 0).nullMeasurableSet]
  rw [rows,measureReal_union hd (hm _),he x,he (x-unitVec j),two_mul]

theorem idle_shift (hl : 0 ≤ L) (K : ℕ) (A : ℝ) (e : Grid d) (P : Grid d → ℝ) (x b : Grid d) :
    idle K A L e P (b+x) = move b ⁻¹' idle K A L e P x := by
  rw [idle,idle,usedAt_shift hl,Set.preimage_diff]
  congr 1
  exact Set.ext fun ω => start_shift x b 3 (seed ω.1.1)

theorem horizontal_prob (hij : i ≠ j) (hl : 0 ≤ L) (K : ℕ) (A : ℝ) (P : Grid d → ℝ) (x : Grid d) :
    (source d).real (rows j (idle K A L (unitVec i) P) x) =
      2*(source d).real (idle K A L (unitVec i) P 0) :=
  rows_prob hij (idle_meas _ _ _ _ _) (fun _ _ h => h.1) (idle_shift hl _ _ _ _) x

def requestRows (j : Fin d) (K : ℕ) (A L : ℝ) (e : Grid d) (P : Grid d → ℝ)
    (v : Grid d × Option (Grid d)) := rows j (fun a => chosen K A L e P (a,v))

theorem requestRows_prob (hij : i ≠ j) (hl : 0 ≤ L)
    (ht : ∀ t, (source d).real (chosen K A L (unitVec i) P t) = targetRate A L (unitVec i) P t)
    (v : Grid d × Option (Grid d)) (x : Grid d) :
    (source d).real (requestRows j K A L (unitVec i) P v x) =
      2*targetRate A L (unitVec i) P (0,v) := by
  unfold requestRows
  rw [rows_prob hij (fun _ => chosen_meas _ _ _ _ _ _)
    (fun a _ h => chosen_reserved h a (first_mem (a,v)))
    (fun a b => chosen_shift hl K A _ _ (a,v) b),ht]

#print axioms rows_meas
#print axioms rows_shift
#print axioms rows_prob
#print axioms idle_shift
#print axioms horizontal_prob
#print axioms requestRows_prob
end Paper1Tail.Square
end
