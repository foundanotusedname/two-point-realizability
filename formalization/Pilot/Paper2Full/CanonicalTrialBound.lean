import Pilot.Paper2Full.CanonicalJensenCount
import Pilot.Paper2Full.JensenEnergy
import Pilot.Paper2Full.RealPotential

/-! A trial with bounded density supported in the window gives a lower
bound at each allowed count. Only the positive exterior field enters the
bound, and the same comparison constant can be used for all larger boxes. -/
open MeasureTheory Set Real Paper3.PoissonMarked Paper2.PairProcess Paper2.FiniteGNZ Paper2.Insertion Paper2.WindowGNZ
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Canonical
set_option maxHeartbeats 1900000
variable {d : ℕ} {k : Space d → ℝ} {p q : Space d → ℝ≥0∞}

theorem count_trial_bound (hs : Continuous k) (hc : HasCompactSupport k)
    (hn : ∀ x, 0 ≤ k x) (hm : (∫ x, k x) = 1)
    {s : Set (Space d)} (hb' : volume s < ∞)
    {C : ℝ} (hC : 0 < C) (hd : trial k ≤ ENNReal.ofReal C • volume.restrict s)
    (hp : Measurable p) (hq : Measurable q) (hep : ∀ x, p (-x) = p x) (heq : ∀ x, q (-x) = q x)
    (hip : (∫⁻ x, p x) ≠ ∞) (hiq : (∫⁻ x, q x) ≠ ∞)
    (η : Measure (Space d)) [SFinite η]
    (hA : (∫⁻ x in s, ∫⁻ y, p (x-y) ∂η) ≠ ∞) (hB : (∫⁻ x in s, ∫⁻ y, q (x-y) ∂η) ≠ ∞)
    (n : ℕ) (ht : countZ (volume.restrict s) (field (diff p) (diff q) η)
      (interaction (diff p) (diff q)) n ≠ ∞) :
    exp (-((n:ℝ)*(n-1)/2 * (∫ u, signedPotential p q u * targetKernel k u) +
      n * (∫ x, (energySum p x η).toReal ∂trial k))) ≤
      C^n * (countZ (volume.restrict s) (field (diff p) (diff q) η)
        (interaction (diff p) (diff q)) n).toReal := by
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
  obtain ⟨hV,hmean⟩ := pull_expectation hdiff hv
  have he : (∫ y, V y ∂ν.prod ν) = ∫ u, signedPotential p q u * targetKernel k u := by
    change (∫ y, v (y.1-y.2) ∂(trial k).prod (trial k)) = _
    rw [hmean,trial,integral_withDensity_eq_integral_toReal_smul
      (targetKernel_continuous hs hc).measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [v,signedPotential,smul_eq_mul,ENNReal.toReal_ofReal (targetKernel_nonneg hn _),mul_comm]
  have hsub : Integrable H ν := hia.sub hib
  have hle : (∫ x, H x ∂ν) ≤ ∫ x, (energySum p x η).toReal ∂trial k :=
    integral_mono hsub hia (fun _ => sub_le_self _ ENNReal.toReal_nonneg)
  have hbound := jensen_count (u:=U) (K:=W) hC hd hsym hV hsub hu hw n ht
  rw [he] at hbound
  exact le_trans (Real.exp_le_exp.mpr (neg_le_neg (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg n))))) hbound

#print axioms count_trial_bound
end Paper2.Canonical
end
