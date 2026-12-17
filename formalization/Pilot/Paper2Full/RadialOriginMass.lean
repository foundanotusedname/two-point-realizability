import Pilot.Paper2Full.RadialFirstTest
import Pilot.Paper2Full.RadialAveraged

/-! For every interior point, averaging a normalized test over all
possible origins retains its full mass. The same inequality passes to
the observation law by Tonelli without assuming a particle density. -/
open Set MeasureTheory Paper3.PoissonMarked Paper2.FiniteGNZ Paper2.WindowGNZ
open scoped Classical ENNReal Topology
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 2300000
variable {d : ℕ}

theorem origin_mass_eq {S : Set (Space d)} (hs : MeasurableSet S) {f : Space d → ℝ≥0∞} (hf : Measurable f)
    (hf1 : (∫⁻ x, f x) = 1) (x : Space d) (h : ∀ z, f z ≠ 0 → -z+x ∈ S) :
    (∫⁻ y in S, f (x-y)) = 1 := by
  have he : S.indicator (fun y => f (x-y)) = fun y => f (x-y) := by
    funext y
    by_cases hy : y ∈ S
    · exact indicator_of_mem hy _
    · rw [indicator_of_not_mem hy]
      by_contra hne
      apply hy
      simpa only [neg_sub,sub_add_cancel] using h (x-y) (Ne.symm hne)
  rw [← lintegral_indicator hs,he]
  have hp : MeasurePreserving (fun y : Space d => x-y) volume volume := by
    have hn : MeasurePreserving (fun y : Space d => -y) volume volume :=
      (LinearIsometryEquiv.neg ℝ).measurePreserving
    simpa only [Function.comp_def,sub_eq_add_neg] using (measurePreserving_add_left volume x).comp hn
  exact (hp.lintegral_comp hf).trans hf1

theorem interior_particle_mass {S G : Set (Space d)} (hs : MeasurableSet S)
    {f : Space d → ℝ≥0∞} (hf : Measurable f) (hf1 : (∫⁻ x, f x) = 1)
    (h : ∀ x ∈ G, ∀ z, f z ≠ 0 → -z+x ∈ S) (x : Box (Space d)) :
    (localN G x.2:ℝ≥0∞) ≤ ∫⁻ y in S, ∫⁻ p, f p ∂fromOrigin y x := by
  have he (y : Space d) : (∫⁻ p, f p ∂fromOrigin y x) = ∑ i, f (x.2 i-y) := by
    rw [fromOrigin,fill,zero_add,lintegral_finset_sum_measure]
    simp only [lintegral_dirac]
  simp_rw [he]
  have hg (i : Fin x.1) : Measurable (fun y => f (x.2 i-y)) :=
    hf.comp (measurable_const.sub measurable_id)
  rw [lintegral_finset_sum _ (fun i _ => hg i)]
  unfold localN
  rw [Nat.cast_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : x.2 i ∈ G
  · rw [if_pos hi,Nat.cast_one,origin_mass_eq hs hf hf1 (x.2 i) (h _ hi)]
  · rw [if_neg hi,Nat.cast_zero]
    exact zero_le _

theorem observed_interior_mass (A : Matrix (Fin d) (Fin d) ℝ) (ha : IsUnit A.det)
    {M : ℕ} (hm : 0 < M) (P : Measure (Box (Space d))) [IsProbabilityMeasure P]
    {G : Set (Space d)} {f : Space d → ℝ≥0∞} (hf : Measurable f) (hf1 : (∫⁻ x, f x) = 1)
    (h : ∀ x ∈ G, ∀ z, f z ≠ 0 → -z+x ∈ latticeBox A M) :
    (volume (latticeBox A M))⁻¹ * (∫⁻ x, (localN G x.2:ℝ≥0∞) ∂P) ≤
      ∫⁻ ξ, ∫⁻ p, f p ∂ξ ∂observedLaw A M P := by
  haveI := uniformOrigin_probability A ha hm
  have hvol : volume (latticeBox A M) ≠ 0 := by
    have hdet := abs_pos.mpr ha.ne_zero
    rw [latticeBox_volume A ha]
    exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hF := Measure.measurable_lintegral hf
  have hG : Measurable (fun a : Space d × Box (Space d) => ∫⁻ p, f p ∂fromOrigin a.1 a.2) :=
    hF.comp fromOrigin_measurable
  rw [observedLaw,lintegral_map hF fromOrigin_measurable,
    lintegral_prod_symm _ hG.aemeasurable,
    ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hvol)]
  refine lintegral_mono fun x => ?_
  rw [uniformOrigin,lintegral_smul_measure,smul_eq_mul]
  exact mul_le_mul' le_rfl (interior_particle_mass (latticeBox_measurable A M) hf hf1 h x)

#print axioms origin_mass_eq
#print axioms interior_particle_mass
#print axioms observed_interior_mass
end Paper2.Selection
end
