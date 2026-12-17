import Pilot.Paper2Full.RadialExpectation
import Pilot.Paper2Full.RadialPressure

/-! Pressure comparison for the finite-volume law in the selection argument.
The window may be any bounded measurable box containing the trial balls. -/
open Set Metric MeasureTheory Paper3.PoissonMarked Paper2.FiniteGNZ Paper2.WindowGNZ Real
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 1600000
variable {d n : ℕ} {D : Set ℝ} {b ε R H : ℝ}

theorem pressure_to_density {H V L a m r : ℝ} (hh : 0 < H) (hv : 0 < V)
    (hl : r * (H+a) ≤ L/V) (hu : L-V ≤ H*m) :
    r+(r*a-1)/H ≤ m/V := by
  have h := (le_div_iff₀ hv).mp hl
  apply (le_div_iff₀ hv).mpr
  refine le_of_mul_le_mul_left ?_ hh
  calc
    H * ((r+(r*a-1)/H) * V) = r*(H+a)*V - V := by field_simp; ring
    _ ≤ H*m := (sub_le_sub_right h V).trans hu

theorem finite_density {s : Set (Space d)} (hs : volume s ≠ ∞) (hs' : 0 < volume s)
    (he : 0 < ε) (heb : ε ≤ b/3) (hb : 0 < b) (hw : ∀ t ∈ D, b ≤ t)
    {c : Fin n → Space d} (hc : ∀ i j, i ≠ j → dist (c i) (c j) ∈ D)
    (hsub : ∀ i, ball (c i) (ε/10) ⊆ s) {v : Space d → ℝ} (hv : Continuous v)
    (hr : ∀ x y, ‖x‖ = ‖y‖ → v x = v y)
    (hz : ∀ x, R+1 ≤ ‖x‖ ∨ infDist ‖x‖ D ≤ ε/3 → v x = 0) (hh : 0 < H) :
    let K := interaction (fun x y => ENNReal.ofReal (v (x-y))) (fun _ _ => 0)
    let P := law (volume.restrict s) (ENNReal.ofReal (exp H)) (fun _ => 1) K
    let V := (volume s).toReal
    let r := (n:ℝ)/V
    let a := (volume (ball (0 : Space d) (ε/10))).toReal
    IsProbabilityMeasure P ∧ (∫⁻ x, (x.1:ℝ≥0∞) ∂P) ≠ ∞ ∧
      r + (r * log a - 1)/H ≤ (∫⁻ x, (x.1:ℝ≥0∞) ∂P).toReal/V := by
  intro K P V r a
  haveI : IsFiniteMeasure (volume.restrict s) := ⟨by simpa using lt_top_iff_ne_top.mpr hs⟩
  have hm : Measurable (Function.uncurry K) :=
    factor_meas.comp (((hv.measurable.comp (measurable_fst.sub measurable_snd)).ennreal_ofReal).prodMk measurable_const)
  have hsym (x y : Space d) : K x y = K y x := by
    change factor (ENNReal.ofReal (v (x-y))) 0 = factor (ENNReal.ofReal (v (y-x))) 0
    rw [hr (x-y) (y-x) (norm_sub_rev _ _)]
  have hk (x y : Space d) : K x y ≤ 1 := by
    simp only [K,interaction,factor,ENNReal.ofReal_ne_top,ENNReal.zero_ne_top,false_or,if_false,
      ENNReal.toReal_zero,zero_sub]
    exact ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ENNReal.toReal_nonneg))
  obtain ⟨_,ht,hl⟩ := pressure_bound hs hs' he heb hb hw hc hsub hz H
  refine ⟨law_probability _ measurable_const hm ht,?_,?_⟩
  · unfold P
    rw [count_law _ hm]
    exact count_finite _ ENNReal.ofReal_ne_top hm hsym hk
  · have hu := count_log_bound (volume.restrict s) hm hsym hk H
    simp only [Measure.restrict_apply_univ] at hu
    exact pressure_to_density hh (ENNReal.toReal_pos hs'.ne' hs) hl hu

#print axioms pressure_to_density
#print axioms finite_density
end Paper2.Selection
end
