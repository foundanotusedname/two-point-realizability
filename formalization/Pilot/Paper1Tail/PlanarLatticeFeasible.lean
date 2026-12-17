import Pilot.Paper1Tail.PlanarLatticeMarks
import Pilot.Paper1Tail.PlanarLatticeCalibrate
import Pilot.Paper1Tail.PlanarBridgeSiteRates
import Pilot.Paper1Tail.PlanarFillChoice

/-! Feasibility only uses arrow bounds on genuine predecessors. Such
predecessors are bottom centers even though the field has coordinates
at every lattice site. -/
open MeasureTheory Metric Paper1Full.Resampling Paper1Tail.Kernel Finset Paper1Phase.FluxReal
open Paper1Tail.PlanarFill (Feasible feasible_interior countLaw)
open scoped Real Classical
noncomputable section
namespace Paper1Tail.Planar.Lattice.Algorithm
attribute [local instance] Paper1Phase.FluxReal.uniform_prob
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 240000
variable {B J δ ε φ : ℝ} {r : Priorities} {w : Marks} {k : ℕ}
  (hr : regular B r) (hB : 100 ≤ B) (h : calibrated J δ ε k) (hw : legitimate (scene B r w))
include hr hB h hw

theorem row_positive {n : Post} (hn : mesh point B r 1 n.2) :
    0 < ∑ p ∈ T B J r w n, W B J ε r w n p := by
  let i : Node B r := (n.1,⟨n.2,hn⟩)
  exact ((valid_rows hr hB h hw).2.1 i).trans_eq (weight_sum (J:=J) (ε:=ε) (w:=w) hw.2.1 i).symm

theorem actual_rates : ∀ᵐ v ∂countLaw Post, ∀ n, ∀ m ∈ P B J r w n,
    |beta B J ε r w v.1 m n| ≤ 1 := by
  have hh : ∀ᵐ u ∂iid uniform Post, ∀ m : Post, mesh point B r 1 m.2 →
      ∀ n : Post, |beta B J ε r w u m n| ≤ 1 := by
    refine ae_all_iff.mpr fun m => ?_
    by_cases hm : mesh point B r 1 m.2
    · have he : 0 < ε := h.2.1.trans_le h.2.2.2.1
      have ha := Bridge.chosen_rate_ae (r:=r) (u:=w.1) (n:=m) (X B r w) he h.2.2.2.2.2.1
        (by linarith : 0 < B) h.1 (0:Triple) (row_positive hr hB h hw hm)
      exact ha.mono fun _ hu _ => hu
    · exact ae_of_all _ fun _ h' => (hm h').elim
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hh] with v hv
  exact fun n m hm => hv m (predecessor_bottom (w:=w) (J:=J) hw.2.1 hm) n

theorem valid_count (a : Site) (hn : margin k J + 1 < min φ (1-φ) * (sites B r 0 a).card) :
    ∀ᵐ v ∂countLaw Post, Feasible (sites B r 0 a).card (total B J ε φ (1/low J δ ε) r w k v a) ∧
      |total B J ε φ (1/low J δ ε) r w k v a - φ*(sites B r 0 a).card| ≤ margin k J := by
  filter_upwards [actual_rates hr hB h hw] with v hv
  have hb : ∀ i ∈ Field.fiber a, baseLoad B φ r i = φ*(sites B r 0 a).card/4 := by
    intro i hi
    rw [baseLoad,Field.fiber_mem.mp hi,mass]
  have hd (i : Post) (_ : i ∈ Field.fiber a) : (P B J r w i).card ≤ 4*capacity J :=
    incoming_capacity hr hB hw.1 hw.2.1 h.1 i _
  have hβ (i : Post) (_ : i ∈ Field.fiber a) := hv i
  have hl := layered B J r w hw.2.1
  let U := V B J ε (1/low J δ ε) r w
  exact ⟨feasible_interior (count_feasible k _ _ (beta B J ε r w v.1) _ U hl _ (Field.fiber_card a)
    hb hd hβ hn v.2),count_bound k (L B r w) (P B J r w) (beta B J ε r w v.1) _ U _
    (Field.fiber_card a) hb hd hβ v.2⟩

#print axioms row_positive
#print axioms actual_rates
#print axioms valid_count
end Paper1Tail.Planar.Lattice.Algorithm
end
