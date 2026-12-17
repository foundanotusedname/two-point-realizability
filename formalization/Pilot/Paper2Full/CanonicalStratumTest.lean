import Pilot.Paper2Full.CanonicalSmallEvent
import Pilot.Paper2Full.CanonicalDiffuse
import Pilot.Paper2Full.CanonicalCostMoment
import Pilot.Paper2Full.CanonicalTrialExterior
import Pilot.Paper2Full.CanonicalSpecification

/-! A single fixed-count test of the exterior, the actual particle count and
all the interior locations. The test sees neither labels nor their ordering. -/
open MeasureTheory Set Real Paper3.PoissonMarked Paper2.PairProcess Paper2.FiniteGNZ Paper2.WindowGNZ
open scoped Classical ENNReal
noncomputable section
namespace Paper2.Canonical
set_option maxHeartbeats 2600000
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : Ω → Measure (Space d)} {ρ : ℝ} {g k : Space d → ℝ} {p q : Space d → ℝ≥0∞}
  {s : Set (Space d)} {N : Ω → ℕ}

def goodStratum (B : Measure (Space d) → ℝ≥0∞) (W : Measure (Space d) × Measure (Space d) → ℝ≥0∞)
    (r V b L : ℝ) : Set (Measure (Space d) × ℕ × Measure (Space d)) :=
  {z | r * V ≤ (z.2.1 : ℝ) ∧ B z.1 ≤ ENNReal.ofReal b ∧ W (z.1,z.2.2) ≤ ENNReal.ofReal (L*V)}

theorem goodStratum_meas {B : Measure (Space d) → ℝ≥0∞}
    {W : Measure (Space d) × Measure (Space d) → ℝ≥0∞} (hB : Measurable B) (hW : Measurable W)
    (r V b L : ℝ) : MeasurableSet (goodStratum B W r V b L) := by
  have hN : Measurable (fun z : Measure (Space d) × ℕ × Measure (Space d) => (z.2.1 : ℝ)) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp measurable_snd.fst
  exact (measurableSet_le measurable_const hN).inter
    ((measurableSet_le (hB.comp measurable_fst) measurable_const).inter
      (measurableSet_le (hW.comp (measurable_fst.prodMk measurable_snd.snd)) measurable_const))

theorem stratum_event_upper [NeZero d] (hs : Continuous k) (hc : HasCompactSupport k)
    (hn : ∀ x, 0 ≤ k x) (hm : (∫ x, k x) = 1) (h : IsPair P Z ρ g)
    (hb' : volume s < ∞) (hs0 : 0 < volume s)
    {C : ℝ} (hC : 0 < C) (hd : trial k ≤ ENNReal.ofReal C • volume.restrict s)
    (hp : Measurable p) (hq : Measurable q) (hep : ∀ x, p (-x) = p x) (heq : ∀ x, q (-x) = q x)
    (hip : (∫⁻ x, p x) ≠ ∞) (hiq : (∫⁻ x, q x) ≠ ∞)
    {B : Measure (Space d) → ℝ≥0∞} {W : Measure (Space d) × Measure (Space d) → ℝ≥0∞}
    (hB : Measurable B) (hW : Measurable W)
    (eB : ∀ η, IsLocallyFiniteMeasure η → B η = ∫⁻ x, energySum p x η ∂trial k)
    (eW : ∀ η ξ, IsLocallyFiniteMeasure η → IsLocallyFiniteMeasure ξ → W (η,ξ) = negativeCost (diff q) η ξ)
    {a b r L : ℝ} (ha : 0 < a) (hr : 0 < r) (hL : 0 ≤ L) (hb : 0 ≤ b)
    (hmean : (∫ u, signedPotential p q u * targetKernel k u) = -a)
    (hrV : 1 ≤ r*(volume s).toReal)
    (hlog : log (volume s).toReal + log C + L/r + b + log 4 ≤ a * (r*(volume s).toReal - 1)/2)
    (hu : Specification P Z p q s N) :
    (∫⁻ ω, (goodStratum B W r (volume s).toReal b L).indicator 1
      ((Z ω).restrict sᶜ,N ω,(Z ω).restrict s) ∂P) ≤ 1/4 := by
  let G := goodStratum B W r (volume s).toReal b L
  have hG : MeasurableSet G := goodStratum_meas hB hW _ _ _ _
  have h1 : Measurable (1 : (Measure (Space d) × ℕ × Measure (Space d)) → ℝ≥0∞) := measurable_const
  rw [hu.2.2 (G.indicator 1) (h1.indicator hG)]
  suffices (∀ᵐ ω ∂P, (∫⁻ x, G.indicator 1 ((Z ω).restrict sᶜ,N ω,fill 0 x)
      ∂countLaw (volume.restrict s) (field (diff p) (diff q) ((Z ω).restrict sᶜ))
        (interaction (diff p) (diff q)) (N ω)) ≤ (1:ℝ≥0∞)/4) by
    exact (lintegral_mono_ae this).trans (by simp)
  haveI : IsFiniteMeasure (volume.restrict s) := ⟨by simpa using hb'⟩
  have hpos : 0 < (volume.restrict s) univ := by simpa using hs0
  have hA := exterior_finite_ae h.measurable h.locallyFinite h.first hb' hp hip
  have hD := exterior_finite_ae h.measurable h.locallyFinite h.first hb' hq hiq
  filter_upwards [hu.2.1,h.locallyFinite,hA,hD] with ω hω hl ha' hd'
  haveI : IsLocallyFiniteMeasure (Z ω) := hl
  let η := (Z ω).restrict sᶜ
  haveI : IsLocallyFiniteMeasure η := by unfold η; infer_instance
  by_cases hgood : r*(volume s).toReal ≤ (N ω : ℝ) ∧ B η ≤ ENNReal.ofReal b
  · have hex := trial_exterior_real (trial k) hp η hb ((eB η inferInstance).symm.trans_le hgood.2)
    refine small_count_event hs hc hn hm hb' hs0 hC hd hp hq hep heq hip hiq η ha' hd'
      ha hr hL hmean hex (N ω) hgood.1 (hrV.trans hgood.1) hlog hω.2.1 hω.2.2 _ ?_
    have hT : 0 ≤ L * (volume s).toReal := mul_nonneg hL ENNReal.toReal_nonneg
    filter_upwards [diffuse_bound _ hpos (diff p) (diff q) η (N ω) hT] with x hx
    by_cases hmem : (η,N ω,fill 0 x) ∈ G
    · rw [indicator_of_mem hmem,Pi.one_apply,mul_one]
      exact hx ((eW η (fill 0 x) inferInstance (fill_finite (by infer_instance) x)).symm.trans_le hmem.2.2)
    · rw [indicator_of_not_mem hmem,mul_zero]
      exact zero_le _
  · have hz (x : Fin (N ω) → Space d) : (η,N ω,fill 0 x) ∉ G :=
      fun hx => hgood ⟨hx.1,hx.2.1⟩
    have hzero (x : Fin (N ω) → Space d) : G.indicator (1 : (Measure (Space d) × ℕ × Measure (Space d)) → ℝ≥0∞) ((Z ω).restrict sᶜ,N ω,fill 0 x) = 0 :=
      indicator_of_not_mem (hz x) _
    simp only [hzero,lintegral_zero,zero_le]

#print axioms goodStratum_meas
#print axioms stratum_event_upper
end Paper2.Canonical
end
