import Pilot.Paper2Full.CanonicalHalfMass
import Pilot.Paper2Full.CanonicalThreshold
import Pilot.Paper2Full.CanSpatialAverage

/-! The exceptional set of an extended potential is translated in the
volume coordinate before applying Fubini to a fixed counting measure. -/
open MeasureTheory Set Filter Paper3.PoissonMarked Paper2.PairProcess Paper2.Rare
open scoped ENNReal Topology Classical
noncomputable section
namespace Paper2.Canonical
set_option maxHeartbeats 1900000
variable {d : ℕ} {p : Space d → ℝ≥0∞} {M : ℝ}

theorem clipSum_integral (hp : Measurable p) (hfin : ∀ᵐ u ∂volume, p u ≠ ∞)
    (hM : 0 < M) {ξ : Measure (Space d)} [IsLocallyFiniteMeasure ξ] {s : Set (Space d)}
    (hi : Integrable (Function.uncurry (fun x y => scaledCost p M (x-y)))
      ((volume.restrict s).prod ξ)) :
    (∫⁻ x in s, clipSum p M ξ x) = ENNReal.ofReal (∫ x in s, ∫ y, scaledCost p M (x-y) ∂ξ) := by
  let f := fun z : Space d × Space d => scaledCost p M (z.1-z.2)
  have hm : Measurable f := (scaledCost_meas hp M).comp (measurable_fst.sub measurable_snd)
  have hn : ∀ z, 0 ≤ f z := fun z => scaledCost_nonneg hM _
  have hh : ∀ᵐ x ∂volume, ∀ᵐ y ∂ξ, p (x-y) ≠ ∞ := by
    have hh' : Measurable (fun z : Space d × Space d => p (z.1-z.2)) :=
      hp.comp (measurable_fst.sub measurable_snd)
    apply (Measure.ae_ae_comm (μ:=volume) (ν:=ξ) (p:=fun x y => p (x-y) ≠ ∞)
      (hh' (measurableSet_singleton ∞)).compl).mpr
    exact ae_of_all _ fun y => (measurePreserving_sub_right volume y).quasiMeasurePreserving.ae hfin
  have hi' : Integrable f ((volume.restrict s).prod ξ) := hi
  have he : (∫ z, f z ∂(volume.restrict s).prod ξ) = ∫ x in s, ∫ y, scaledCost p M (x-y) ∂ξ :=
    integral_prod f hi'
  rw [← he,ofReal_integral_eq_lintegral_ofReal hi' (ae_of_all _ hn),lintegral_prod _ hm.ennreal_ofReal.aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae hh] with x hx
  unfold clipSum
  apply lintegral_congr_ae
  filter_upwards [hx] with y hy
  have emin (a : ℝ) : ENNReal.ofReal (min a 1) = min (ENNReal.ofReal a) (ENNReal.ofReal 1) := by
    rcases le_total a 1 with h|h
    · rw [min_eq_left h,min_eq_left (ENNReal.ofReal_le_ofReal h)]
    · rw [min_eq_right h,min_eq_right (ENNReal.ofReal_le_ofReal h)]
  simp only [f,scaledCost,emin,ENNReal.ofReal_div_of_pos hM,
    ENNReal.ofReal_toReal hy,ENNReal.ofReal_one]

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : Ω → Measure (Space d)} {ρ α : ℝ} {k : Space d → ℝ}

theorem clipped_windows (ha : 0 ≤ α) (hs : Continuous k) (hc : HasCompactSupport k)
    (hn : ∀ u, 0 ≤ k u) (hk : (∫ u, k u) = 1)
    (h : IsPair P Z ρ (fun u => 1+α*targetKernel k u))
    (hp : Measurable p) (hfin : ∀ᵐ u ∂volume, p u ≠ ∞) (hi : (∫⁻ x, min (p x) 1) ≠ ∞)
    {D : ℕ → Set (Space d)} (hD : Tendsto (fun n => (volume (D n)).toReal) atTop atTop)
    (h0 : ∀ n, 0 < volume (D n)) (ht : ∀ n, volume (D n) ≠ ∞) :
    ∃ (M : ℝ) (φ : ℕ → ℕ), 1 ≤ M ∧ StrictMono φ ∧ ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      (∫⁻ x in D (φ n), clipSum p M (Z ω) x) ≤ volume (D (φ n)) / 2 := by
  obtain ⟨M,hM,hf,hlt⟩ := threshold_exists hp hi ρ
  have hm : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hf0 : ∀ x, 0 ≤ scaledCost p M x := scaledCost_nonneg hm
  have hme := scaledCost_meas hp M
  obtain ⟨φ,hφ,hl⟩ := spatial_subsequence ha hs hc hn hk h hme hf hf0 hD
  refine ⟨M,φ,hM,hφ,?_⟩
  have hall := ae_all_iff.mpr (fun i => spatial_fubini h hme hf hf0 (ht (φ i)))
  filter_upwards [hl,h.locallyFinite,hall] with ω hω hloc hb
  haveI : IsLocallyFiniteMeasure (Z ω) := hloc
  filter_upwards [hω.eventually (gt_mem_nhds hlt)] with n hlt'
  have hv := ENNReal.toReal_pos (h0 (φ n)).ne' (ht (φ n))
  have hle := ((div_lt_iff₀ hv).mp hlt').le
  rw [clipSum_integral hp hfin hm (hb n).1]
  refine (ENNReal.ofReal_le_ofReal hle).trans_eq ?_
  rw [one_div,inv_mul_eq_div,ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<2),
    ENNReal.ofReal_toReal (ht (φ n))]
  norm_num

#print axioms clipSum_integral
#print axioms clipped_windows
end Paper2.Canonical
end
