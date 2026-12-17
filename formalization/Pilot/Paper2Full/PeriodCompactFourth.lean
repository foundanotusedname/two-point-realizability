import Pilot.Paper2Full.PeriodDLRFourth

/-!
# Compact fourth moments under a fixed short-distance penalty

A bounded observation is read from the same tuple representation on a
window containing the entire observation. The covering radius is uniform
in the sequence index, with constants depending on the fixed template.
-/
open Set Metric Filter Topology MeasureTheory Paper2.WindowGNZ Paper2.FiniteGNZ
  Paper2.Selection Paper3.PoissonMarked
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Period
set_option maxHeartbeats 3500000
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω]

theorem compact_tuple_count_bound (B : Measure (Box (Space d)))
    {r : ℝ} {K : Set (Space d)} (s : Finset (Space d))
    (h : ∀ (y : Space d) (x : Box (Space d)), (fromOrigin y x K)^4 ≤
      (s.card:ℝ≥0∞)^4 * ∑ a ∈ s, (fromOrigin y x (ball a r))^4)
    (hs : MeasurableSet K) {C : ℝ≥0∞}
    (hB : ∀ a : Space d, (∫⁻ x, (localN (ball a r) x.2:ℝ≥0∞)^4 ∂B) ≤ C) :
    (∫⁻ ξ, (ξ K)^4 ∂B.map (fun x => fill 0 x.2)) ≤ (s.card:ℝ≥0∞)^4 * ∑ _a ∈ s, C := by
  let G (a : Space d) (x : Box (Space d)) := (fromOrigin 0 x (ball a r))^4
  have hG (a : Space d) : Measurable (G a) :=
    ((Measure.measurable_coe measurableSet_ball).pow_const 4).comp
      (fromOrigin_measurable.comp (measurable_const.prodMk measurable_id))
  have hfill : Measurable (fun x : Box (Space d) => fill 0 x.2) := on_strata (fun n => fill_meas 0 n)
  have he (x : Box (Space d)) : fill 0 x.2 = fromOrigin 0 x := by simp only [fromOrigin,sub_zero]
  rw [lintegral_map ((Measure.measurable_coe hs).pow_const 4) hfill]
  simp only [he]
  refine (lintegral_mono (μ:=B) (h 0)).trans ?_
  rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _) : (s.card:ℝ≥0∞)^4 ≠ ∞),
    lintegral_finset_sum _ (fun a _ => hG a)]
  refine mul_le_mul' le_rfl (Finset.sum_le_sum fun a _ => ?_)
  simpa only [G,view_ball,add_zero] using hB a

theorem dlr_compact_fourth (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (Z : ℕ → Ω → Measure (Space d)) (hm : ∀ n, Measurable (Z n))
    (hl : ∀ n, ∀ᵐ sample ∂P n, IsLocallyFiniteMeasure (Z n sample))
    (v : ℕ → Space d → ℝ) (hv : ∀ n, Continuous (v n))
    (hr : ∀ n x y, ‖x‖ = ‖y‖ → v n x = v n y)
    (H : ℕ → ℝ) (hh : ∀ n, 0 ≤ H n)
    {r : ℝ} (hpos : 0 < r)
    (hsmall : ∀ n, ∀ a : Space d, ∀ x ∈ ball a r, ∀ y ∈ ball a r, v n (x-y) = 10 * H n)
    (hd : ∀ n, ∀ s : Set (Space d), MeasurableSet s → Bornology.IsBounded s →
      Resamples (P n) (Z n) s (volume.restrict s) (ENNReal.ofReal (Real.exp (H n)))
        (field (fun x y => ENNReal.ofReal (v n (x-y))) (fun _ _ => 0)) (repulsion (v n)))
    (K : Set (Space d)) (hk : IsCompact K) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ n, (∫⁻ ξ, (ξ K)^4 ∂(P n).map (Z n)) ≤ C := by
  obtain ⟨s,hs⟩ := compact_view_bound hk hpos
  let c := volume (ball (0 : Space d) r)
  let C := 1 + 8*c^2 + 6*c^3 + c^4
  have hc : c ≠ ∞ := measure_ball_lt_top.ne
  have hC : C ≠ ∞ := by
    refine ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
      ⟨ENNReal.one_ne_top, ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top hc)⟩,
        ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top hc)⟩, ENNReal.pow_ne_top hc⟩
  refine ⟨(s.card:ℝ≥0∞)^4 * ∑ _a ∈ s, C,ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))
    (ENNReal.sum_ne_top.mpr (fun _ _ => hC)),?_⟩
  intro n
  obtain ⟨B,_,hker,hmap⟩ := radial_tuple_law (P n) (Z n) (hm n) (hl n) hk.measurableSet (hv n)
    (hd n K hk.measurableSet hk.isBounded)
  haveI : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hk.measure_lt_top (μ:=volume)⟩
  have hcount (a : Space d) : (∫⁻ x, (localN (ball a r) x.2:ℝ≥0∞)^4 ∂B) ≤ C := by
    have hmeas : Measurable (fun x : Box (Space d) => (localN (ball a r) x.2:ℝ≥0∞)^4) := by
      have h : Measurable (fun x : Box (Space d) => (fromOrigin 0 x (ball a r))^4) :=
        ((Measure.measurable_coe measurableSet_ball).pow_const 4).comp
          (fromOrigin_measurable.comp (measurable_const.prodMk measurable_id))
      simpa only [view_ball,add_zero] using h
    rw [hker _ hmeas]
    refine le_trans (b:= ∫⁻ _ : Ω, C ∂P n) ?_ (by simp)
    apply lintegral_mono_ae
    filter_upwards [hl n] with sample hsample
    haveI : IsLocallyFiniteMeasure (Z n sample) := hsample
    obtain ⟨hu,bu⟩ := external_weight (v n) (hv n) ((Z n sample).restrict Kᶜ)
      (Measure.isLocallyFiniteMeasure_of_le Measure.restrict_le_self)
    have hle : volume.restrict K (ball a r) ≤ c := by
      apply le_trans (b:=volume (ball a r)) (Measure.restrict_le_self _)
      exact (Measure.addHaar_ball_center _ _ _).le
    refine (exterior_fourth_bound (volume.restrict K) hu bu (hv n) (hr n) (hh n) measurableSet_ball
      (hsmall n a)).trans ?_
    unfold C
    gcongr
  have ht := compact_tuple_count_bound B s hs hk.measurableSet hcount
  rw [hmap,lintegral_map ((Measure.measurable_coe hk.measurableSet).pow_const 4)
    (show Measurable (fun ξ : Measure (Space d) => ξ.restrict K) from by
      refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
      simp only [Measure.restrict_apply hA]
      exact Measure.measurable_coe (hA.inter hk.measurableSet))] at ht
  simpa only [Measure.restrict_apply hk.measurableSet,inter_self] using ht

#print axioms compact_tuple_count_bound
#print axioms dlr_compact_fourth
end Paper2.Period
