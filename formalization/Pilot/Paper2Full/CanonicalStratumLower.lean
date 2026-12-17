import Pilot.Paper2Full.CanonicalStratumTest
import Pilot.Paper2Full.CanonicalLowCount
import Pilot.Paper2Full.RareClusterWindows

/-! The actual process gives the same event probability strictly above one
quarter. Only the first two factorial moments and the actual count are used. -/
open MeasureTheory Set Paper3.PoissonMarked Paper2.PairProcess Paper2.Rare Paper2.Rare.Cox Paper2.WindowGNZ
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Canonical
set_option maxHeartbeats 2500000
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : Ω → Measure (Space d)} {ρ α : ℝ} {k : Space d → ℝ} {q : Space d → ℝ≥0∞}
  {s : Set (Space d)} {N : Ω → ℕ}

theorem stratum_event_lower (hr : 0 < ρ) (ha : 0 ≤ α) (hs : Continuous k) (hc : HasCompactSupport k)
    (hn : ∀ u, 0 ≤ k u) (hk : (∫ u, k u) = 1)
    (h : IsPair P Z ρ (fun u => 1+α*targetKernel k u))
    (hm : MeasurableSet s) (hv : 0 < volume s) (ht : volume s ≠ ∞)
    (hV : (ρ+ρ^2*α)/(volume s).toReal ≤ (ρ/2)^2/8)
    (hN : Measurable N) (he : ∀ᵐ ω ∂P, Z ω s = ↑(N ω)) (hq : Measurable q)
    {B : Measure (Space d) → ℝ≥0∞} {W : Measure (Space d) × Measure (Space d) → ℝ≥0∞}
    (hB : Measurable B) (hW : Measurable W)
    (eW : ∀ η ξ, IsLocallyFiniteMeasure η → IsLocallyFiniteMeasure ξ → W (η,ξ) = negativeCost (diff q) η ξ)
    {b L : ℝ} (hb : 0 < b) (hL : 0 < L)
    (hbp : (∫⁻ ω, B ((Z ω).restrict sᶜ) ∂P) ≤ ENNReal.ofReal (b/8))
    (hLq : (∫⁻ u, q u * ENNReal.ofReal (ρ^2 * (1+α*targetKernel k u))) ≤ ENNReal.ofReal (L/8)) :
    (1:ℝ≥0∞)/4 < ∫⁻ ω, (goodStratum B W (ρ/2) (volume s).toReal b L).indicator 1
      ((Z ω).restrict sᶜ,N ω,(Z ω).restrict s) ∂P := by
  let V := (volume s).toReal
  let T := fun ω => ((Z ω).restrict sᶜ,N ω,(Z ω).restrict s)
  let G := goodStratum B W (ρ/2) V b L
  let D := {ω | (N ω : ℝ) < ρ/2 * V}
  let E := {ω | ENNReal.ofReal b < B ((Z ω).restrict sᶜ)}
  let Y := fun ω => W ((Z ω).restrict sᶜ,(Z ω).restrict s)
  let F := {ω | ENNReal.ofReal (L*V) < Y ω}
  have hη := (restrict_measurable hm.compl).comp h.measurable
  have hξ := (restrict_measurable hm).comp h.measurable
  have hT : Measurable T := hη.prodMk (hN.prodMk hξ)
  have hY : Measurable Y := hW.comp (hη.prodMk hξ)
  have hD : P D ≤ ENNReal.ofReal (1/8) := low_count_eighth hr ha hs hc hn hk h hm hv ht hV he
  have hE : P E ≤ ENNReal.ofReal (1/8) := eighth_bound (hB.comp hη).aemeasurable hb hbp
    (ae_of_all _ fun _ h' => le_of_lt h')
  have hp : 0 < V := ENNReal.toReal_pos hv.ne' ht
  have hi : (∫⁻ ω, Y ω ∂P) ≤ ENNReal.ofReal (L*V/8) := by
    have hy : Y =ᵐ[P] fun ω => negativeCost (diff q) ((Z ω).restrict sᶜ) ((Z ω).restrict s) := by
      filter_upwards [h.locallyFinite] with ω hω
      haveI : IsLocallyFiniteMeasure (Z ω) := hω
      exact eW _ _ inferInstance inferInstance
    rw [lintegral_congr_ae hy,cost_expectation h hq hm]
    refine (mul_le_mul' (le_refl (volume s)) hLq).trans_eq ?_
    rw [show L*V/8 = V * (L/8) by ring, ENNReal.ofReal_mul hp.le]
    unfold V
    rw [ENNReal.ofReal_toReal ht]
  have hF : P F ≤ ENNReal.ofReal (1/8) := eighth_bound hY.aemeasurable (mul_pos hL hp) hi
    (ae_of_all _ fun _ h' => le_of_lt h')
  have hsub : (D ∪ E ∪ F)ᶜ ⊆ T ⁻¹' G := by
    intro ω hω
    exact ⟨le_of_not_gt fun hd => hω (Or.inl (Or.inl hd)),
      le_of_not_gt fun he' => hω (Or.inl (Or.inr he')),le_of_not_gt fun hf => hω (Or.inr hf)⟩
  have hg : MeasurableSet (T ⁻¹' G) := hT (goodStratum_meas hB hW _ _ _ _)
  have hid : (fun ω => G.indicator (1 : (Measure (Space d) × ℕ × Measure (Space d)) → ℝ≥0∞) (T ω)) = (T ⁻¹' G).indicator 1 := by
    funext ω
    by_cases hw : T ω ∈ G <;> simp [hw]
  change (1:ℝ≥0∞)/4 < ∫⁻ ω, G.indicator (1 : (Measure (Space d) × ℕ × Measure (Space d)) → ℝ≥0∞) (T ω) ∂P
  rw [hid,lintegral_indicator_one hg]
  exact lt_of_lt_of_le (three_failures hD hE hF) (measure_mono hsub)

#print axioms stratum_event_lower
end Paper2.Canonical
end
