import Pilot.Paper2Full.RadialCapTest
import Pilot.Paper2Full.RadialObservedBound

/-! In a fixed interaction, the loss in the boundary layer vanishes
along every increasing sequence of boxes. The same observation limit
therefore retains the lower intensity against every normalized test. -/
open Set MeasureTheory Filter Paper3.PoissonMarked Paper2.FiniteGNZ Paper2.WindowGNZ Metric
open scoped Classical ENNReal Topology
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 3200000
variable {d : ℕ}

theorem mass_limit_lower (A : Matrix (Fin d) (Fin d) ℝ) (ha : IsUnit A.det)
    {z : ℝ≥0∞} (hz : z ≠ ∞) {v : Space d → ℝ} (hv : Continuous v)
    (hr : ∀ x y, ‖x‖ = ‖y‖ → v x = v y) {r : ℝ} {ψ : ℕ → ℕ} (hψ : StrictMono ψ)
    {a : ℝ} (ha' : 0 < a) {C : ℝ≥0∞} (hc : C ≠ ∞)
    (Q : Measure (Measure (Space d))) [IsProbabilityMeasure Q] :
    let S := fun n => latticeBox A (ψ n+1)
    let P := fun n => law (volume.restrict (S n)) z (fun _ => 1) (repulsion v)
    let R := fun n => observedLaw A (ψ n+1) (P n)
    (∀ n, IsProbabilityMeasure (P n)) →
    (∀ n, r ≤ (∫⁻ x, (x.1:ℝ≥0∞) ∂P n).toReal / (volume (S n)).toReal) →
    (∀ n, ∀ y : Space d, (∫⁻ x, (localN (ball y a) x.2:ℝ≥0∞)^4 ∂P n) ≤ C) →
    (∀ F : Measure (Space d) → ℝ, Measurable F →
      Continuous (fun ξ : LocalConfig d => F ξ.val) → (∃ B, ∀ ξ, |F ξ| ≤ B) →
      Tendsto (fun n => ∫ ξ, F ξ ∂ R n) atTop (𝓝 (∫ ξ, F ξ ∂Q))) →
    ∀ f : Space d → ℝ, Continuous f → HasCompactSupport f → (∀ y, 0 ≤ f y) →
      (∫ y, f y) = 1 → ENNReal.ofReal r ≤ ∫⁻ ξ, ∫⁻ y, ENNReal.ofReal (f y) ∂ξ ∂Q := by
  intro S P R hp hd hm hw f hf hs hn h1
  haveI : ∀ n, IsProbabilityMeasure (P n) := hp
  haveI : ∀ n, IsProbabilityMeasure (R n) := fun n => observed_probability A ha (Nat.succ_pos _) _
  let g := fun y => ENNReal.ofReal (f y)
  have hgm : Measurable g := hf.measurable.ennreal_ofReal
  have hg1 : (∫⁻ y, g y) = 1 := by
    unfold g
    rw [← ofReal_integral_eq_lintegral_ofReal (hf.integrable_of_hasCompactSupport hs) (ae_of_all _ hn),h1,
      ENNReal.ofReal_one]
  have hgs : ∀ y, g y ≠ 0 → y ∈ tsupport f := by
    intro y hy
    apply subset_tsupport
    exact Function.mem_support.mpr (fun he => hy (by simp [g,he]))
  have hkg : HasCompactSupport g := by
    apply (show IsCompact (tsupport f) from hs).of_isClosed_subset (isClosed_tsupport g)
    exact closure_minimal (fun y hy => hgs y hy) (isClosed_tsupport f)
  obtain ⟨e,he,hl⟩ := observed_density_errors A ha hz hv hr hgm hg1 hkg hψ hp hd
  obtain ⟨B,hB,hb⟩ := uniform_compact_fourth (show IsCompact (tsupport f) from hs) ha' hc
  obtain ⟨D,hD⟩ := (show IsCompact (tsupport f) from hs).bddAbove_image hf.continuousOn
  have hgd (y : Space d) : g y ≤ ENNReal.ofReal D := by
    by_cases hy : g y = 0
    · rw [hy]; exact zero_le _
    exact ENNReal.ofReal_le_ofReal (hD (mem_image_of_mem _ (hgs y hy)))
  refine cap_pass_lower R Q (Measure.measurable_lintegral hgm)
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top : ENNReal.ofReal D ^ 4 ≠ ∞) hB)
    ?_ he hl (capped_mass_limit R Q hw hf hs hn)
  intro n
  exact compact_observable_fourth (show IsCompact (tsupport f) from hs) ENNReal.ofReal_ne_top hgd hgs
    (R n) (hb A ha _ (Nat.succ_pos _) (P n) (hm n))

#print axioms mass_limit_lower
end Paper2.Selection
end
