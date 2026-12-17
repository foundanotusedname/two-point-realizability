import Pilot.Paper2Full.RadialInsertionBounds

/-! Quantitative form of the window insertion equation for the averaged
finite-volume law. The error is controlled only by the relative loss of
origins and a constant independent of the size of the physical box. -/
open Set MeasureTheory Filter Paper3.PoissonMarked Paper2.FiniteGNZ Paper2.WindowGNZ
open scoped ENNReal Classical Topology
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 3200000
variable {d : ℕ}

theorem origin_loss_integral {E : Type} [MeasurableSpace E] (μ : Measure E)
    {G : Set E} (hg : MeasurableSet G) {f g : E → ℝ≥0∞} {B : ℝ≥0∞}
    (he : ∀ x ∈ G, f x = g x) (hb : ∀ x, g x ≤ B) :
    (∫⁻ x, g x ∂μ) ≤ (∫⁻ x, f x ∂μ) + B * μ Gᶜ := by
  let u := Gᶜ.indicator (fun _ => B)
  have hu : Measurable u := measurable_const.indicator hg.compl
  have h x : g x ≤ f x + u x := by
    by_cases hx : x ∈ G
    · rw [← he x hx]
      exact le_add_right le_rfl
    · have h' : u x = B := indicator_of_mem (show x ∈ Gᶜ from hx) _
      rw [h']
      exact (hb x).trans (le_add_left le_rfl)
  refine (lintegral_mono h).trans_eq ?_
  rw [lintegral_add_right _ hu]
  unfold u
  rw [lintegral_indicator hg.compl,setLIntegral_const]

theorem observed_window_sandwich (A : Matrix (Fin d) (Fin d) ℝ) (ha : IsUnit A.det)
    {M : ℕ} (hM : 0 < M) {z : ℝ≥0∞} (hz : z ≠ ∞) {v : Space d → ℝ} (hv : Continuous v)
    (hr : ∀ x y, ‖x‖ = ‖y‖ → v x = v y) {s G : Set (Space d)} (hs : MeasurableSet s)
    (hg : MeasurableSet G) (hin : ∀ t ∈ G, ∀ a ∈ s, a+t ∈ latticeBox A M)
    {H : Measure (Space d) → ℝ≥0∞} (hh : Measurable H) {C : ℝ≥0∞} (hb : ∀ ξ, H ξ ≤ C) :
    let P := law (volume.restrict (latticeBox A M)) z (fun _ => 1) (repulsion v)
    let Q := observedLaw A M P
    let L := ∫⁻ ξ, ξ s * H ξ ∂Q
    let R := ∫⁻ a in s, ∫⁻ ξ, proposal z v H a ξ ∂Q
    L ≤ R ∧ R ≤ L + z * C * volume s * uniformOrigin A M Gᶜ := by
  intro P Q L R
  haveI : IsFiniteMeasure (volume.restrict (latticeBox A M)) := by
    constructor
    rw [Measure.restrict_apply_univ,latticeBox_volume A ha]
    exact ENNReal.ofReal_lt_top
  obtain ⟨hk,_,bk⟩ := repulsion_data hv hr
  haveI : IsProbabilityMeasure P := law_probability _ measurable_const hk
    (partition_ne_top _ hz (fun _ => le_rfl) bk)
  have hS := latticeBox_measurable A M
  unfold L R Q
  rw [origin_countingMass A M P hs hh,origin_insertionMass A ha hM P s z hv hh]
  exact ⟨lintegral_mono (fun t => countingMass_le hS hz hv hr t hs hh),
    origin_loss_integral _ hg (fun t ht => interior_countingMass hS hz hv hr t hs hh (hin t ht))
      (insertionMass_bound P z v s hb)⟩

theorem boundary_probability (A : Matrix (Fin d) (Fin d) ℝ) (ha : IsUnit A.det)
    {K : Set (Space d)} (hK : IsCompact K) :
    ∃ G : ℕ → Set (Space d), (∀ M, MeasurableSet (G M) ∧
      ∀ t ∈ G M, ∀ a ∈ K, a+t ∈ latticeBox A M) ∧
      Tendsto (fun M => uniformOrigin A M (G M)ᶜ) atTop (𝓝 0) := by
  obtain ⟨G,hg,ht⟩ := boundary_loss A ha hK
  refine ⟨G,fun M => ⟨(hg M).1,(hg M).2.2⟩,?_⟩
  have he := (ENNReal.continuous_ofReal.tendsto 0).comp ht
  rw [ENNReal.ofReal_zero] at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with M hM
  have hf : volume (latticeBox A M) ≠ ∞ := by rw [latticeBox_volume A ha]; exact ENNReal.ofReal_ne_top
  have hp : 0 < (volume (latticeBox A M)).toReal := by
    have hdet := abs_pos.mpr ha.ne_zero
    rw [latticeBox_volume A ha,ENNReal.toReal_ofReal (by positivity)]
    positivity
  have hdiff : volume (latticeBox A M \ G M) ≠ ∞ := ne_top_of_le_ne_top hf (measure_mono diff_subset)
  change ENNReal.ofReal ((volume (latticeBox A M \ G M)).toReal / (volume (latticeBox A M)).toReal) = _
  rw [uniformOrigin,Measure.smul_apply,Measure.restrict_apply (hg M).1.compl,inter_comm,← diff_eq,
    smul_eq_mul,ENNReal.ofReal_div_of_pos hp,ENNReal.ofReal_toReal hdiff,ENNReal.ofReal_toReal hf,
    ENNReal.div_eq_inv_mul]

#print axioms origin_loss_integral
#print axioms observed_window_sandwich
#print axioms boundary_probability
end Paper2.Selection
end
