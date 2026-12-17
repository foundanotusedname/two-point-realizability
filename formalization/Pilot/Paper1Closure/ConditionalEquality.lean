import Pilot.Paper1Closure.Cancellation
import Pilot.Paper1Closure.RefinedAverage
import Pilot.Paper1Closure.RefinedRemainder
import Pilot.Paper1Closure.FullEntry
import Pilot.Paper1Closure.PositionStep
import Pilot.Paper1Closure.IntegralRows

/-! Agreement of the actual output with the row computed from the priority
field. The case distinction is on membership of the second point in the
piece containing zero, followed by the type of that piece. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1.Boxes Paper1.Boxes.Greedy Paper1.Boxes.Mixed
open Paper1Full.Conservation (shift)
open Paper1.Boxes.OldGroups Paper1.Closure.Voronoi Paper1.Closure.Tiling Paper1.Closure.Flow
open scoped Classical
noncomputable section
namespace Paper1.Closure.Refined
variable {d n r : ℕ} {φ : ℝ}
local instance conditionalEqualityValueSpace (N : ℕ) : MeasurableSpace (Finset (Fin N)) := AllMarks.valueSpace N
local instance conditionalEqualitySiteSpace (d n : ℕ) : MeasurableSpace (Finset (Site d n)) := ⊤
local instance conditionalEqualitySiteSingle (d n : ℕ) : MeasurableSingletonClass (Finset (Site d n)) := ⟨fun _ => trivial⟩
local instance conditionalEqualityUniformProb : IsProbabilityMeasure Paper1Phase.FluxReal.uniform := Paper1Phase.FluxReal.uniform_prob
variable (μ : Measure (Field d)) [IsProbabilityMeasure μ] [NeZero n]
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000

def flowRow (φ : ℝ) (hn : 0 < n) (r : ℕ) (w : Tape d) (y : Grid d) :=
  let α := min φ (1-φ)
  ∫ a, ((∫ U, ∫ m, ∫ e, realBit (output φ α hn r 0) (pack w (Layers.join (a,U)) m e) *
    realBit (output φ α hn r y) (pack w (Layers.join (a,U)) m e)
    ∂iid (Marks.source (law_all_counts μ n)) (Grid d) ∂iid AllMarks.source (Grid d)
    ∂iid Paper1Phase.FluxReal.uniform (Grid d)) - φ^2) ∂Arrow.law d

theorem conditional_identity (hd : 2 ≤ d) (hp : 0 < φ) (hq : φ < 1)
    (hn : 0 < n) (hscale : 8/min φ (1-φ) ≤ (n:ℝ)) (w : Tape d)
    (hw : ∀ q, (available r w q).Nonempty)
    (hc : ∀ x, FlowInput.feasible φ (piece (min φ (1-φ)) n r w x)) (y : Grid d) :
    flowRow μ φ hn r w y = conditionalRow μ φ hn r w y := by
  let α := min φ (1-φ)
  let c := cellOwner r w 0
  let A := region r w c
  let P := piece α n r w
  let X := outside (axis d 0) (axis d 1) P 0 y
  let D := correctedMoment (n:=n) μ (FlowInput.cubeLaw φ d n) φ
  have hx : (0 : Grid d) ∈ A := (in_region hw).mpr rfl
  have hdif (hy : y ∉ P 0) : flowRow μ φ hn r w y = X := by
    have he : P 0 ≠ P y := fun h => hy (h.symm ▸ piece_member hn hw α y)
    refine Eq.trans ?_ (show (∫ _a : Grid d → Bool, X ∂Arrow.law d) = X by simp)
    exact integral_congr_ae (conditional_cross μ hd hn w hw 0 y hc he)
  have hout (hy : y ∈ P 0) : X = 0 := if_pos (piece_const hn hw hy)
  by_cases h : (0 : Grid d) ∈ leftover α n c A
  · have he : conditionalRow μ φ hn r w y = inside (axis d 0) (axis d 1) φ (P 0) 0 y + X := if_pos h
    rw [he]
    by_cases hy : y ∈ P 0
    · rw [hout hy,add_zero]
      let k := inside (axis d 0) (axis d 1) φ (P 0) 0 y
      refine Eq.trans ?_ (show (∫ _a : Grid d → Bool, k ∂Arrow.law d) = k by simp)
      exact integral_congr_ae (same_remainder μ hd hn w hw h (hc 0) y hy)
    · rw [hdif hy,inside,if_neg hy,zero_add]
  · have hk : corner n c 0 ∈ kept α n c A := by
      by_contra he
      exact h ((in_leftover hn hx).mpr he)
    have ht : P 0 = tile n (corner n c 0) := if_pos hk
    have hs : atSite α hn r 0 w = some ((),relative hn c 0) := if_pos hk
    have he : conditionalRow μ φ hn r w y = byPosition y D () (relative hn c 0) + X := by
      have he' : conditionalRow μ φ hn r w y = insideScore μ φ hn r w y + X := if_neg h
      rw [he',insideScore,show atSite (min φ (1-φ)) hn r 0 w = some ((),relative hn c 0) from hs]
      rfl
    rw [he]
    by_cases hy : y ∈ P 0
    · rw [hout hy,add_zero]
      have hy' : y ∈ tile n (corner n c 0) := ht ▸ hy
      have hpos := position_hit hn D hy'
      rw [sub_zero] at hpos
      rw [hpos]
      have hb : cellOwner r w y = c := (in_region hw).mp (patch_sub α n c A 0 hy)
      simp only [flowRow,output_bit,hb]
      exact full_pair μ hd hp hq hscale hn hk hy' w
    · have hy' : y ∉ tile n (corner n c 0) := ht ▸ hy
      have hpos := position_miss hn D hy'
      rw [sub_zero] at hpos
      rw [hpos,zero_add,hdif hy]

theorem actual_kernel (hd : 2 ≤ d) (hp : 0 < φ) (hq : φ < 1)
    (hn : 0 < n) (hscale : 8/min φ (1-φ) ≤ (n:ℝ))
    (hc : ∀ᵐ w ∂tapeLaw d, ∀ x, FlowInput.feasible φ (piece (min φ (1-φ)) n r w x)) :
    kernel (source μ n) (output φ (min φ (1-φ)) hn r 0) φ =
      fun y => ∫ w, conditionalRow μ φ hn r w y ∂tapeLaw d := by
  let α := min φ (1-φ)
  let Y := output φ α hn r (0 : Grid d)
  have hm : Measurable (realBit Y) := bit_meas (measurable_to_countable' (output_read μ hd φ α hn r 0).1)
  funext y
  let F := fun z => realBit Y z * realBit Y (shift y z)
  have hm' : Measurable F := hm.mul (hm.comp (Paper1Full.Conservation.shift_meas _))
  have hb (z) : |F z| ≤ 1 := by
    unfold F
    rw [abs_mul]
    exact mul_le_one₀ (bit_bound Y z) (abs_nonneg _) (bit_bound Y _)
  change (∫ z, F z ∂iid (source μ n) (Grid d)) - φ^2 = _
  rw [unpack μ F hm' hb]
  have he : F = fun z => realBit (output φ α hn r 0) z * realBit (output φ α hn r y) z := by
    funext z
    change realBit Y z * (if process (output φ α hn r 0) z y then (1:ℝ) else 0) = _
    rw [output_process]
    rfl
  rw [he]
  apply integral_congr_ae
  filter_upwards [hc,cell_local d r] with w hw hv
  exact conditional_identity μ hd hp hq hn hscale w (fun q => (hv q).1) hw y

#print axioms flowRow
#print axioms conditional_identity
#print axioms actual_kernel
end Paper1.Closure.Refined
end
