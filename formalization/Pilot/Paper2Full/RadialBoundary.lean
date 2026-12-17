import Pilot.Paper2Full.RadialInterior

/-! The loss of origins for which the observation region might cross
the boundary tends to zero with the order of limits specified in Paper 2. -/
open Matrix Set Metric Filter MeasureTheory Paper3.PoissonMarked
open scoped ENNReal Topology Classical
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 1500000
variable {d : ℕ}

theorem interior_fraction (A : Matrix (Fin d) (Fin d) ℝ) (ha : IsUnit A.det) (t : ℝ) :
    Tendsto (fun M : ℕ => (volume (interiorOrigins A M t)).toReal /
        (volume (latticeBox A M)).toReal) atTop (𝓝 1) := by
  have hm : Tendsto (fun M : ℕ => (M:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h : Tendsto (fun M : ℕ => (1 - 2*t / (M:ℝ))^d) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x:=(1:ℝ))).sub
      ((tendsto_const_nhds (x:=2*t)).div_atTop hm)).pow d
  apply h.congr'
  filter_upwards [hm.eventually (eventually_ge_atTop (2*t)),hm.eventually (eventually_gt_atTop 0)]
    with M ht hp
  have hn : 0 ≤ (M:ℝ)-2*t := sub_nonneg.mpr ht
  have he : 0 < |A.det| := abs_pos.mpr ha.ne_zero
  rw [interior_volume A ha M ht,latticeBox_volume A ha,
    ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal (by positivity),
    mul_div_mul_left _ _ he.ne',← div_pow, sub_div, div_self hp.ne']

theorem boundary_loss (A : Matrix (Fin d) (Fin d) ℝ) (ha : IsUnit A.det)
    {K : Set (Space d)} (hK : IsCompact K) :
    ∃ G : ℕ → Set (Space d), (∀ M, MeasurableSet (G M) ∧ G M ⊆ latticeBox A M ∧
      ∀ y ∈ G M, ∀ x ∈ K, x+y ∈ latticeBox A M) ∧
      Tendsto (fun M => (volume (latticeBox A M \ G M)).toReal /
        (volume (latticeBox A M)).toReal) atTop (𝓝 0) := by
  obtain ⟨t,ht,hgood⟩ := good_origins A hK
  refine ⟨fun M => interiorOrigins A M t, fun M =>
    ⟨interior_measurable _ _ _,interior_in_window A M ht,hgood M⟩,?_⟩
  have hl := (tendsto_const_nhds (x:=(1:ℝ))).sub (interior_fraction A ha t)
  rw [sub_self] at hl
  apply hl.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with M hM
  have htop : volume (latticeBox A M) ≠ ∞ := by rw [latticeBox_volume A ha]; exact ENNReal.ofReal_ne_top
  have hpos : (volume (latticeBox A M)).toReal ≠ 0 := by
    have hdet := abs_pos.mpr ha.ne_zero
    rw [latticeBox_volume A ha,ENNReal.toReal_ofReal (by positivity)]
    positivity
  have hs := interior_in_window A M ht
  have hf := (measure_mono hs).trans_lt (lt_top_iff_ne_top.mpr htop)
  rw [measure_diff hs (interior_measurable _ _ _).nullMeasurableSet hf.ne,
    ENNReal.toReal_sub_of_le (measure_mono hs) htop,sub_div,div_self hpos]

#print axioms interior_fraction
#print axioms boundary_loss
end Paper2.Selection
end
