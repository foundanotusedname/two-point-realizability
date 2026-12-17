import Pilot.Paper1Tail.PlanarBallotMeas
import Pilot.Paper1Tail.PlanarGeometryTail
import Pilot.Paper1Tail.PlanarScan

/-! An actual integer radius on the product of the independent priority
and voting arrays. Its tail uses conditional survival on the random mesh. -/
open MeasureTheory Paper1Phase.FluxReal Paper1Full.Resampling Finset
noncomputable section
namespace Paper1Tail.Planar.Lattice
attribute [local instance] Paper1Phase.FluxReal.uniform_prob
set_option maxHeartbeats 1900000
abbrev ReadInput := Priorities × Pool Site
abbrev readLaw := (rows Site).prod (poolLaw Site)
variable (A B : ℝ)

def limitLevel (z : ReadInput) := univ.sup fun c => level B z.1 z.2 c 0

def budget (j : ℕ) := Planar.region point A B (j+2)

def readBound (z : ReadInput) := scan (budget A B) z.1 (limitLevel B z)

def tailCost := 3*(256*(radiusCost A B 4 * 10000^4))*(101*B)^2

theorem limitLevel_meas : Measurable (limitLevel B) :=
  (measurable_of_countable (fun f : Fin 4 → ℕ => univ.sup f)).comp
    (measurable_pi_lambda _ (fun c => level_meas B 0 c))

theorem limitLevel_ge (z : ReadInput) (c : Fin 4) : level B z.1 z.2 c 0 ≤ limitLevel B z :=
  Finset.le_sup (f:=fun i => level B z.1 z.2 i 0) (mem_univ c)

theorem budget_meas (j : ℕ) : Measurable (budget A B j) := Planar.region_meas point A B (j+2)

theorem scan_at_meas {G U : Type} [MeasurableSpace G] [MeasurableSpace U]
    (W : ℕ → G → ℝ) (hm : ∀ i, Measurable (W i)) (J : G × U → ℕ) (hj : Measurable J) :
    Measurable (fun z => scan W z.1 (J z)) :=
  (scan_meas W hm).comp (measurable_fst.prodMk hj)

theorem readBound_meas : Measurable (readBound A B) := by
  unfold readBound
  exact scan_at_meas (G:=Priorities) (U:=Pool Site) (budget A B) (budget_meas A B) (limitLevel B)
    (limitLevel_meas B)

variable {A B} (hA : 1 ≤ A) (hB : 100 ≤ B)
include hA hB

theorem budget_nonneg (j : ℕ) (r : Priorities) : 0 ≤ budget A B j r := by
  have ha : 0 ≤ A := by linarith
  have hb : 0 ≤ B := by linarith
  exact le_trans (by positivity) (region_inner point A B (j+2) hb r)

theorem readBound_tail {t : ℝ} (ht : 0 ≤ t) :
    readLaw.real {z | t < (readBound A B z:ℝ)} ≤ tailCost A B / (1+t)^2 := by
  have hc : 1 ≤ radiusCost A B 4 * 10000^4 :=
    one_le_mul_of_one_le_of_one_le (radiusCost_one hA B 4) (by norm_num)
  refine conditional_radius (μ:=rows Site) (ν:=poolLaw Site) (by linarith : 1 ≤ B) hc
    (fun c r u => level B r u c 0) (limitLevel B) (budget A B) (fun z => (readBound A B z:ℝ))
    (limitLevel_meas B) (budget_meas A B) (Filter.Eventually.of_forall fun z =>
      scan_witness (budget A B) (budget_nonneg hA hB) z.1 (limitLevel B z)) ?_ ?_ ?_ ht
  · exact fun r u => lastSlot_spec (voter B r 0) (offset B r 0) (options B r 0) (weight B r 0) u
  · intro j
    filter_upwards [mesh_nets point separated hB] with r hr
    exact level_tail hr hB 0 j
  · exact fun j _ hs => region_two_ahead point separated hA hB j hs

#print axioms limitLevel_meas
#print axioms limitLevel_ge
#print axioms budget_meas
#print axioms scan_at_meas
#print axioms readBound_meas
#print axioms budget_nonneg
#print axioms readBound_tail
end Paper1Tail.Planar.Lattice
end
