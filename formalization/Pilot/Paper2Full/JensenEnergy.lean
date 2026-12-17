import Pilot.Paper2Full.JensenKernel
import Pilot.Paper2Full.JensenPartition

/-! Paper 2, th:exact part 4, first step. Finiteness of the actual
finite-window partition function forces nonnegative mean pair energy. -/
open MeasureTheory Set Real Paper3.PoissonMarked Paper2.PairProcess Paper2.FiniteGNZ Paper2.Insertion
open scoped ENNReal
noncomputable section
namespace Paper2.WindowGNZ
set_option maxHeartbeats 1300000
variable {d : ℕ} {k : Space d → ℝ} {p q : Space d → ℝ≥0∞}

theorem finite_factor {a b : ℝ≥0∞} (ha : a ≠ ∞) (hb : b ≠ ∞) :
    factor a b = ENNReal.ofReal (exp (-(a.toReal - b.toReal))) := by
  simp only [factor,ha,hb,false_or,if_false,neg_sub]

theorem jensen_energy_nonneg (hs : Continuous k) (hc : HasCompactSupport k)
    (hn : ∀ x, 0 ≤ k x) (hm : (∫ x, k x) = 1)
    {s : Set (Space d)} (hb : MeasurableSet s) (hb' : volume s < ∞) (hsup : Function.support k ⊆ s)
    (hp : Measurable p) (hq : Measurable q) (hep : ∀ x, p (-x) = p x) (heq : ∀ x, q (-x) = q x)
    (hip : (∫⁻ x, p x) ≠ ∞) (hiq : (∫⁻ x, q x) ≠ ∞)
    (η : Measure (Space d)) [SFinite η]
    (hA : (∫⁻ x in s, ∫⁻ y, p (x-y) ∂η) ≠ ∞) (hB : (∫⁻ x in s, ∫⁻ y, q (x-y) ∂η) ≠ ∞)
    {z : ℝ≥0∞} (hz : z ≠ 0) (hzt : z ≠ ∞)
    (hZ : partition (volume.restrict s) z
      (field (fun a b => p (a-b)) (fun a b => q (a-b)) η)
      (interaction (fun a b => p (a-b)) (fun a b => q (a-b))) ≠ ∞) :
    0 ≤ ∫ u, ((p u).toReal - (q u).toReal) * targetKernel k u := by
  let ν := trial k
  let τ := trial (targetKernel k)
  let v := fun u => (p u).toReal - (q u).toReal
  let V := fun y : Space d × Space d => v (y.1-y.2)
  let A := fun x => ∫⁻ y, p (x-y) ∂η
  let B := fun x => ∫⁻ y, q (x-y) ∂η
  let H := fun x => (A x).toReal - (B x).toReal
  let U := field (fun a b => p (a-b)) (fun a b => q (a-b)) η
  let W := interaction (fun a b => p (a-b)) (fun a b => q (a-b))
  haveI : IsFiniteMeasure (volume.restrict s) := ⟨by simpa using hb'⟩
  haveI : IsProbabilityMeasure ν := trial_probability hs hc hn hm
  obtain ⟨C,hC,hd⟩ := trial_dominated hs hc hb hsup
  have hma : Measurable A := (hp.comp (measurable_fst.sub measurable_snd)).lintegral_prod_right'
  have hmb : Measurable B := (hq.comp (measurable_fst.sub measurable_snd)).lintegral_prod_right'
  obtain ⟨hia,ha⟩ := finite_trial_integral hd hma hA
  obtain ⟨hib,hb1⟩ := finite_trial_integral hd hmb hB
  have hu : ∀ᵐ x ∂ν, U x = ENNReal.ofReal (exp (-H x)) := by
    filter_upwards [ha,hb1] with x h1 h2 using finite_factor h1 h2
  obtain ⟨M,_,hM⟩ := targetKernel_bounded hs hc
  have hd' : τ ≤ ENNReal.ofReal M • volume := by
    rw [← withDensity_const]
    apply withDensity_mono
    exact ae_of_all _ fun x => ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hM x))
  obtain ⟨hi1,he1⟩ := finite_trial_integral hd' hp hip
  obtain ⟨hi2,he2⟩ := finite_trial_integral hd' hq hiq
  have hdiff := trial_difference hs hc hn
  have hv : Integrable v τ := hi1.sub hi2
  have hsym (a b : Space d) : V (a,b) = V (b,a) := by
    change v (a-b) = v (b-a)
    rw [show b-a = -(a-b) from (neg_sub a b).symm]
    simp only [v,hep,heq]
  have hw : ∀ᵐ y ∂ν.prod ν, W y.1 y.2 = ENNReal.ofReal (exp (-V y)) := by
    filter_upwards [hdiff.quasiMeasurePreserving.ae he1,hdiff.quasiMeasurePreserving.ae he2]
      with y h1 h2 using finite_factor h1 h2
  have hz' := ENNReal.toReal_pos hz hzt
  have hzν := trial_partition_le hC hz' hd U W
  rw [ENNReal.ofReal_toReal hzt] at hzν
  obtain ⟨hV,hmean⟩ := pull_expectation hdiff hv
  have hE := trial_energy_nonneg (div_pos hz' hC) hsym hV (hia.sub hib) hu hw
    (ne_top_of_le_ne_top hZ hzν)
  change 0 ≤ ∫ y, v (y.1-y.2) ∂(trial k).prod (trial k) at hE
  rw [hmean,trial,integral_withDensity_eq_integral_toReal_smul
    (targetKernel_continuous hs hc).measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hE
  simpa only [v,smul_eq_mul,ENNReal.toReal_ofReal (targetKernel_nonneg hn _),mul_comm] using hE

#print axioms finite_factor
#print axioms jensen_energy_nonneg
end Paper2.WindowGNZ
end
