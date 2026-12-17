import Pilot.Paper2Full.TargetKernel
import Pilot.Paper2Full.GibbsEnergy
import Mathlib.MeasureTheory.Group.LIntegral

/-! The trial law and the distribution of the difference of two independent
trial points. No assumption about insertion rates or correlation functions
enters this change of variables. -/
open MeasureTheory Set Paper3.PoissonMarked Paper2.PairProcess
open scoped ENNReal
noncomputable section
namespace Paper2.WindowGNZ
set_option maxHeartbeats 1100000
variable {d : ℕ} {k : Space d → ℝ}

def trial (k : Space d → ℝ) := (volume : Measure (Space d)).withDensity
  (fun x => ENNReal.ofReal (k x))

theorem trial_probability (hs : Continuous k) (hc : HasCompactSupport k)
    (hn : ∀ x, 0 ≤ k x) (hm : (∫ x, k x) = 1) : IsProbabilityMeasure (trial k) := by
  constructor
  rw [trial,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hs.integrable_of_hasCompactSupport hc)
      (ae_of_all _ hn),hm,ENNReal.ofReal_one]

theorem trial_dominated (hs : Continuous k) (hc : HasCompactSupport k)
    {s : Set (Space d)} (hb : MeasurableSet s) (hsup : Function.support k ⊆ s) :
    ∃ C : ℝ, 0 < C ∧ trial k ≤ ENNReal.ofReal C • volume.restrict s := by
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuous hs
  have he : s.indicator (fun x => ENNReal.ofReal (k x)) = fun x => ENNReal.ofReal (k x) := by
    funext x
    by_cases hx : x ∈ s
    · exact indicator_of_mem hx _
    · have h : k x = 0 := Classical.byContradiction fun ht => hx (hsup ht)
      simp [hx,h]
  refine ⟨max B 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_⟩
  have he' := withDensity_indicator (μ:=volume) hb (fun x => ENNReal.ofReal (k x))
  rw [he] at he'
  rw [trial,he',← withDensity_const]
  apply withDensity_mono
  exact ae_of_all _ fun x => ENNReal.ofReal_le_ofReal
    ((le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le ((hB x).trans (le_max_left _ _))))

theorem kernel_lintegral (hs : Continuous k) (hc : HasCompactSupport k)
    (hn : ∀ x, 0 ≤ k x) (u : Space d) :
    ENNReal.ofReal (targetKernel k u) =
      ∫⁻ x, ENNReal.ofReal (k x) * ENNReal.ofReal (k (x-u)) := by
  have hi : Integrable (fun x => k x * k (x-u)) :=
    (hs.mul (hs.comp (continuous_id.sub continuous_const))).integrable_of_hasCompactSupport hc.mul_right
  rw [targetKernel,ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun x => mul_nonneg (hn x) (hn (x-u)))]
  exact lintegral_congr fun x => ENNReal.ofReal_mul (hn x)

theorem trial_difference (hs : Continuous k) (hc : HasCompactSupport k)
    (hn : ∀ x, 0 ≤ k x) :
    MeasurePreserving (fun y : Space d × Space d => y.1 - y.2)
      ((trial k).prod (trial k)) (trial (targetKernel k)) := by
  have hd : Measurable (fun y : Space d × Space d => y.1 - y.2) := measurable_fst.sub measurable_snd
  let K := fun x => ENNReal.ofReal (k x)
  have hK : Measurable K := hs.measurable.ennreal_ofReal
  refine ⟨hd,?_⟩
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have h1 : Measurable (fun y : Space d × Space d => K y.1 * K y.2) :=
    (hK.comp measurable_fst).mul (hK.comp measurable_snd)
  have h2 : Measurable (Function.uncurry (fun x u => K x * K (x-u) * f u)) :=
    ((hK.comp measurable_fst).mul (hK.comp hd)).mul (hf.comp measurable_snd)
  have htest : Measurable (fun y : Space d × Space d => f (y.1-y.2)) := hf.comp hd
  rw [lintegral_map hf hd,trial,trial,prod_withDensity hK hK,
    lintegral_withDensity_eq_lintegral_mul _ h1 htest,
    lintegral_withDensity_eq_lintegral_mul _ (targetKernel_continuous hs hc).measurable.ennreal_ofReal hf]
  change (∫⁻ y : Space d × Space d, K y.1 * K y.2 * f (y.1-y.2) ∂volume.prod volume) =
    ∫⁻ u, ENNReal.ofReal (targetKernel k u) * f u
  rw [lintegral_prod _ (h1.mul htest).aemeasurable]
  have hsub (x : Space d) : (∫⁻ y, K x * K y * f (x-y)) = ∫⁻ u, K x * K (x-u) * f u := by
    simpa only [sub_sub_cancel] using
      (lintegral_sub_left_eq_self (μ:=volume) (fun u => K x * K (x-u) * f u) x)
  simp_rw [hsub]
  rw [lintegral_lintegral_swap (f:=fun x u => K x * K (x-u) * f u) h2.aemeasurable]
  refine lintegral_congr fun u => ?_
  have hmul : Measurable (fun x => K x * K (x-u)) :=
    hK.mul (hK.comp (measurable_id.sub measurable_const))
  exact (lintegral_mul_const (f u) hmul).trans
    (congrArg (fun v => v * f u) (kernel_lintegral hs hc hn u).symm)

theorem finite_trial_integral {E : Type} [MeasurableSpace E] {μ ν : Measure E}
    {C : ℝ} (hd : ν ≤ ENNReal.ofReal C • μ) {p : E → ℝ≥0∞} (hp : Measurable p)
    (hi : (∫⁻ x, p x ∂μ) ≠ ∞) :
    Integrable (fun x => (p x).toReal) ν ∧ ∀ᵐ x ∂ν, p x ≠ ∞ := by
  have ht : (∫⁻ x, p x ∂ν) ≠ ∞ := by
    apply ne_top_of_le_ne_top _ (lintegral_mono' hd (le_refl p))
    rw [lintegral_smul_measure,smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hi
  exact ⟨integrable_toReal_of_lintegral_ne_top hp.aemeasurable ht,
    (ae_lt_top hp ht).mono fun _ h => h.ne⟩

#print axioms trial_probability
#print axioms trial_dominated
#print axioms kernel_lintegral
#print axioms trial_difference
#print axioms finite_trial_integral
end Paper2.WindowGNZ
end
