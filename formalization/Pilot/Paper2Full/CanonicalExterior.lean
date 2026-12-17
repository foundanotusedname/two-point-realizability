import Pilot.Paper2Full.CanonicalTruncation

/-! Deleting a finite window preserves divergence of a bounded positive sum.
The negative energy is not used in this argument. -/
open MeasureTheory Set Filter Paper3.PoissonMarked Paper2.PairProcess Paper2.Rare
open scoped ENNReal Topology
noncomputable section
namespace Paper2.Canonical
set_option maxHeartbeats 1900000
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : Ω → Measure (Space d)} {ρ α : ℝ} {k : Space d → ℝ} {p : Space d → ℝ≥0∞}

theorem outside_infinite (hr : 0 < ρ) (ha : 0 ≤ α) (hs : Continuous k) (hc : HasCompactSupport k)
    (hn : ∀ u, 0 ≤ k u) (hk : (∫ u, k u) = 1)
    (h : IsPair P Z ρ (fun u => 1+α*targetKernel k u))
    (hp : Measurable p) (hi : (∫⁻ u, min (p u) 1) = ∞)
    {s : Set (Space d)} (hS : MeasurableSet s) (hv : volume s < ∞) (a : Space d) :
    ∀ᵐ ω ∂P, (∫⁻ y, p (a-y) ∂(Z ω).restrict sᶜ) = ∞ := by
  let f := fun y => min (p (a-y)) 1
  have hm : Measurable f := (hp.comp (measurable_const.sub measurable_id)).min measurable_const
  have hf : (∫⁻ y, f y) = ∞ := by
    exact (lintegral_sub_left_eq_self (fun u => min (p u) 1) a).trans hi
  have hi' := infinite_particle_sum hr ha hs hc hn hk h hm (fun y => min_le_right _ _) hf
  have hm' : Measurable (fun ω => Z ω s) := (Measure.measurable_coe hS).comp h.measurable
  have hfin := (h.first s hS).trans_ne (ENNReal.mul_ne_top hv.ne ENNReal.ofReal_ne_top)
  filter_upwards [hi',ae_lt_top hm' hfin] with ω hw hb
  by_contra he
  have he1 : (∫⁻ y, f y ∂(Z ω).restrict s) ≠ ∞ := by
    refine ne_of_lt ((lintegral_mono (fun y => show f y ≤ 1 from min_le_right _ _)).trans_lt ?_)
    rw [setLIntegral_one]
    exact hb
  have he2 : (∫⁻ y, f y ∂(Z ω).restrict sᶜ) ≠ ∞ := by
    exact ne_top_of_le_ne_top he (lintegral_mono (fun y => min_le_left _ _))
  have eq := lintegral_add_compl (μ:=Z ω) f hS
  exact (ENNReal.add_ne_top.mpr ⟨he1,he2⟩) (eq.trans hw)

#print axioms outside_infinite
end Paper2.Canonical
end
