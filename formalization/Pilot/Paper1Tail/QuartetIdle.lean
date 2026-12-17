import Pilot.Paper1Tail.QuartetSelect

/-! Unused squares supply a deterministic lower bound on the mean number
of horizontal pairs, independent of all compensation parameters. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1Full.AnchorDensity Paper1Tail.Pairing
noncomputable section
namespace Paper1Tail.Request
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1400000
variable {K d : ℕ} {L A : ℝ} {e : Grid d} {P : Grid d → ℝ}

def idle (K : ℕ) (A L : ℝ) (e : Grid d) (P : Grid d → ℝ) (x : Grid d) :=
  {ω : Fields d | ω.1.1 ∈ reserved x} \ usedAt K A L e P x

theorem idle_meas (K : ℕ) (A L : ℝ) (e : Grid d) (P : Grid d → ℝ) (x : Grid d) :
    MeasurableSet (idle K A L e P x) :=
  ((measurable_fst.comp measurable_fst) (reserved_meas x)).diff (usedAt_meas K A L e P x)

theorem used_mark (hd : 0 < d) (hl : 1 ≤ L) (hk : 2*(K:ℝ) ≤ L) {x : Grid d}
    {ω : Fields d} (h : ω ∈ usedAt K A L e P x) : ω.1.2 x < 1/2 := by
  obtain ⟨t,hx,ht⟩ := h
  obtain ⟨c,hc⟩ := Set.mem_iUnion.mp (keep_info ht).2.2
  have hs : L ≤ size L t.2.1 := le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by norm_num))
  have hw := (width_pos d (show 0 < size L t.2.1 by linarith)).le
  exact (colour_range c hw (role_colour c _ hw (prescribed_at hc.1 hx))).2.trans_le
    (width_budget hd (hl.trans hs) (hk.trans hs))

theorem idle_lower (hd : 0 < d) (hl : 1 ≤ L) (hk : 2*(K:ℝ) ≤ L)
    (A : ℝ) (e : Grid d) (P : Grid d → ℝ) (x : Grid d) :
    1 / (7:ℝ)^d ≤ 2 * (source d).real (idle K A L e P x) := by
  haveI : IsProbabilityMeasure (law d) := by infer_instance
  haveI : IsProbabilityMeasure (inputs d) := by infer_instance
  haveI : IsProbabilityMeasure (source d) := by infer_instance
  let B := Set.Ico (1/2:ℝ) (1/2+1/2)
  have hb : uniformMark.real B = 1/2 := interval_prob (by norm_num)
    (Set.Ico_subset_Ico (by norm_num) (by norm_num))
  have hin : (reserved x ×ˢ atSite x B) ×ˢ (Set.univ : Set (Marks d)) ⊆ idle K A L e P x := by
    intro ω h
    exact ⟨h.1.1,fun hh => not_lt_of_ge (show 1/2 ≤ ω.1.2 x from h.1.2.1) (used_mark hd hl hk hh)⟩
  have h := measureReal_mono (μ:=source d) hin
  rw [source,product_mass,measureReal_univ_eq_one,mul_one,inputs,product_mass,reserved_prob,
    site_prob x (show MeasurableSet B from measurableSet_Ico),hb] at h
  unfold source inputs at *
  linarith

#print axioms idle_meas
#print axioms used_mark
#print axioms idle_lower
end Paper1Tail.Request
end
