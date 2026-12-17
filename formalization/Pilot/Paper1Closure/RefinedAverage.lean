import Pilot.Paper1Closure.RefinedCross

/-! Integrating the actual refined binary output on its single iid source.
The same identity applies to the one-site indicator and the two-site product. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1.Boxes Paper1.Boxes.Greedy Paper1.Boxes.Mixed
open Paper1.Closure.Voronoi Paper1.Closure.Tiling Paper1.Closure.Flow
open scoped Classical
noncomputable section
namespace Paper1.Closure.Refined
variable {d n r : ℕ} {φ α : ℝ}
local instance refinedAverageValueSpace (N : ℕ) : MeasurableSpace (Finset (Fin N)) := AllMarks.valueSpace N
local instance refinedAverageSiteSpace (d n : ℕ) : MeasurableSpace (Finset (Site d n)) := ⊤
local instance refinedAverageSiteSingle (d n : ℕ) : MeasurableSingletonClass (Finset (Site d n)) := ⟨fun _ => trivial⟩
local instance refinedAverageUniformProb : IsProbabilityMeasure Paper1Phase.FluxReal.uniform := Paper1Phase.FluxReal.uniform_prob
variable (μ : Measure (Field d)) [IsProbabilityMeasure μ] [NeZero n]
set_option maxHeartbeats 2400000

theorem unpack (F : (Grid d → Label d n) → ℝ) (hm : Measurable F) (hb : ∀ z, |F z| ≤ 1) (c : ℝ) :
    (∫ z, F z ∂iid (source μ n) (Grid d)) - c =
    ∫ w, ∫ a, ((∫ U, ∫ m, ∫ e, F (pack w (Layers.join (a,U)) m e)
      ∂iid (Marks.source (law_all_counts μ n)) (Grid d) ∂iid AllMarks.source (Grid d)
      ∂iid Paper1Phase.FluxReal.uniform (Grid d)) - c) ∂Arrow.law d ∂tapeLaw d := by
  let ν := Marks.source (law_all_counts μ n)
  let G (v : Grid d → JoinedInput.Label) := ∫ e, F (Layers.join (v,e)) ∂iid ν (Grid d)
  have hg : Measurable G := (hm.comp Layers.join_meas).stronglyMeasurable.integral_prod_right'.measurable
  have hi : Integrable F (iid (source μ n) (Grid d)) :=
    (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hb z)
  have hg' (v) : |G v| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    apply (norm_integral_le_integral_norm _).trans
    have he : (∫ _z : Grid d → Extra d n, (1:ℝ) ∂iid ν (Grid d)) = 1 := by simp
    apply le_trans _ he.le
    apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _) (integrable_const _)
    exact Filter.Eventually.of_forall fun e => by simpa [Real.norm_eq_abs] using hb (Layers.join (v,e))
  exact (congrArg (fun t : ℝ => t - c) (Layers.integrate JoinedInput.law ν F hm hi)).trans
    (JoinedInput.unpack G hg hg' c)

theorem actual_mean (hd : 2 ≤ d) (hn : 0 < n)
    (hc : ∀ᵐ w ∂tapeLaw d, ∀ x, FlowInput.feasible φ (piece α n r w x)) (x : Grid d) :
    (∫ z, realBit (output φ α hn r x) z ∂iid (source μ n) (Grid d)) = φ := by
  let Y := output φ α hn r x
  have hm : Measurable (realBit Y) := bit_meas (measurable_to_countable' (output_read μ hd φ α hn r x).1)
  rw [← sub_eq_zero,unpack μ _ hm (bit_bound Y) φ]
  apply integral_eq_zero_of_ae
  filter_upwards [hc,cell_local d r] with w hw hv
  have he := fun q => (hv q).1
  apply integral_eq_zero_of_ae
  filter_upwards [FlowInput.share_mean hd (hw x) ⟨x,piece_member hn he α x⟩] with a ha
  refine sub_eq_zero.mpr (Eq.trans ?_ ha)
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun U => site_mean μ hn r φ α w he x (Layers.join (a,U))

theorem conditional_cross (hd : 2 ≤ d) (hn : 0 < n) (w : Tape d)
    (hw : ∀ q, (available r w q).Nonempty) (x y : Grid d)
    (hc : ∀ z, FlowInput.feasible φ (piece α n r w z))
    (hne : piece α n r w x ≠ piece α n r w y) :
    ∀ᵐ a ∂Arrow.law d,
      (∫ U, ∫ m, ∫ e, realBit (output φ α hn r x) (pack w (Layers.join (a,U)) m e) *
        realBit (output φ α hn r y) (pack w (Layers.join (a,U)) m e)
        ∂iid (Marks.source (law_all_counts μ n)) (Grid d) ∂iid AllMarks.source (Grid d)
        ∂iid Paper1Phase.FluxReal.uniform (Grid d)) - φ^2 =
          outside (OldGroups.axis d 0) (OldGroups.axis d 1) (piece α n r w) x y := by
  have hm := piece_member hn hw α
  have hs (u v : Grid d) (h : v ∈ piece α n r w u) : piece α n r w v = piece α n r w u :=
    piece_const hn hw h
  filter_upwards [FlowInput.share_raw hd (hc x) (hc y) ⟨x,hm x⟩ ⟨y,hm y⟩
    (pieces_disjoint hs x y hne)] with a ha
  rw [outside,if_neg hne.symm]
  refine Eq.trans ?_ ha
  refine congrArg (fun z : ℝ => z - φ^2) ?_
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun U => site_cross μ hn r φ α w hw x y (Layers.join (a,U)) hne

#print axioms unpack
#print axioms actual_mean
#print axioms conditional_cross
end Paper1.Closure.Refined
end
