import Pilot.Paper1Tail.PlanarLatticeCalibrate
import Pilot.Paper1Tail.PlanarLatticeCoverage
import Pilot.Paper1Tail.PlanarBridgeExpectation

/-! Two arbitrary cells, possibly identical. Their joint centered count
moment is the compactly supported action on the actual planar regions. -/
open MeasureTheory Metric Paper1Full.Resampling Paper1Tail.Kernel Finset
open scoped Real Classical
noncomputable section
namespace Paper1Tail.Planar.Lattice
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 250000
variable {B J δ ε : ℝ} {r : Priorities} {k : ℕ}

def cellMoment (B J ε Λ : ℝ) (r : Priorities) (k : ℕ) (b₀ : Node B r → ℝ)
    (a b : Bottom B r) (z : Scene B r) :=
  Bridge.moment (grade B r z) (parents B J r z) (choices B J r z) (values B J r z ε)
    (target B r) (Bridge.fiber a) (Bridge.fiber b) k b₀ (0:Triple) Λ z.2

theorem cell_moment (hr : regular B r) (hB : 100 ≤ B) (h : calibrated J δ ε k)
    (b₀ : Node B r → ℝ) (a b : Bottom B r) :
    Integrable (cellMoment B J ε (1/low J δ ε) r k b₀ a b) (sceneLaw hr hB) ∧
    (∫ z, cellMoment B J ε (1/low J δ ε) r k b₀ a b z ∂sceneLaw hr hB) =
      4*(1/low J δ ε)*H ε (J*B) (cell B r a) (cell B r b) := by
  have he : 0 < ε := h.2.1.trans_le h.2.2.2.1
  have hs := h.2.2.2.2.2.1
  have hv : volume (cell B r a) ≠ ⊤ := (ENNReal.toReal_pos_iff.mp (cell_pos hr hB a)).2.ne
  refine Bridge.geometric_counts (fun q : Bottom B r => voter B r q.val) (fun q => offset B r q.val)
    (fun q => options B r q.val) (fun q => weight B r q.val) (fun q => area B r q.val)
    (cell B r) (cell_pos hr hB) (fun q => area_pos hB hr q.val) (fun q => offset_mem r hB q.val)
    (fun q => weight_nonneg B r q.val) (fun q => weight_self B r q.val) (fun q => weight_total r hB q.val)
    (initial_area hr hB) (cell_meas hB) (cells_disjoint B r) (cells_cover hr)
    (fun q j => (area_ratio hB hr q.val j).2) (grade B r) (parents B J r) (choices B J r)
    (fun z => values B J r z ε) (fun _ => target B r) (Bridge.fiber a) (Bridge.fiber b) k b₀ (0:Triple)
    (1/low J δ ε) he hs (mul_pos h.1 (by linarith : 0 < B)) (cell_meas hB a) (cell_meas hB b) hv
    h.2.2.2.2.2.2.1 ?_
  filter_upwards [legitimate_ae hr hB] with z hz
  obtain ⟨hvar,hpos,hval⟩ := valid_rows hr hB h hz
  have hc := hz.2.1
  exact ⟨representative_iff hz a,representative_iff hz b,graph_layered hc J,hvar,hpos,hval,
    fun n t _ _ => target_color B r n t,fun _ _ ht _ => target_parent hc ht,
    fun _ _ ht _ _ hu _ => target_injective hc ht hu,
    fun _ _ ht _ => mass_matching hr hB hc ht,cover_row hr hB hc hz.2.2 h.1 he hs⟩

#print axioms cell_moment
end Paper1Tail.Planar.Lattice
end
