import Pilot.Paper2Full.SaturationPacking
import Pilot.Paper2Full.SaturationMean
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.GiryMonad

/-! Intensity bound and saturation subsequence for a random counting measure.
The intensity is obtained from the mean measure using stationarity and Haar
uniqueness. No specific first or second moment formula is assumed. -/
open MeasureTheory Set Matrix Filter Metric
open scoped ENNReal Topology
noncomputable section
namespace Paper2.Saturation
set_option maxHeartbeats 1500000
variable {d m : ℕ} {V : Matrix (Fin d) (Fin d ⊕ Fin m) ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : Ω → Measure (Fin d → ℝ)}

def empirical (Z : Ω → Measure (Fin d → ℝ)) (n : ℕ) (ω : Ω) :=
  (Z ω (cube d n)).toReal / (2 * radius n)^d

def intensity (P : Measure Ω) (Z : Ω → Measure (Fin d → ℝ)) : ℝ :=
  (P.bind Z).real (Icc (0 : Fin d → ℝ) 1)

omit [IsProbabilityMeasure P] in
theorem stationary_invariant (hZ : Measurable Z)
    (hs : ∀ v : Fin d → ℝ, P.map (fun ω => (Z ω).map (v + ·)) = P.map Z) :
    Measure.IsAddLeftInvariant (P.bind Z) := by
  constructor
  intro v
  have hm : Measurable (v + ·) := measurable_const.add measurable_id
  rw [Measure.bind,← Measure.join_map_map hm,Measure.map_map (Measure.measurable_map _ hm) hZ]
  exact congrArg Measure.join (hs v)

theorem first_finite [Nonempty (Fin d)] (hv : generic V) (hZ : Measurable Z)
    (hsupp : ∀ᵐ ω ∂P, ∃ X, Z ω = Measure.count.restrict X ∧ supported V X) :
    IsFiniteMeasureOnCompacts (P.bind Z) := by
  obtain ⟨C,hC,H⟩ := packing hv
  constructor
  intro K hK
  obtain ⟨r,hr⟩ := hK.isBounded.subset_closedBall (0 : Fin d → ℝ)
  obtain ⟨n,hn⟩ := (radius_top.eventually (eventually_ge_atTop r)).exists
  have hsub : K ⊆ cube d n := hr.trans (closedBall_subset_closedBall hn)
  refine lt_of_le_of_lt (measure_mono hsub) ?_
  rw [Measure.bind_apply (show MeasurableSet (cube d n) from measurableSet_closedBall)
    hZ.aemeasurable]
  refine lt_of_le_of_lt (lintegral_mono_ae (g := fun _ => ENNReal.ofReal
    (C * (2 * radius n)^d)) ?_) (by simp)
  filter_upwards [hsupp] with ω hω
  obtain ⟨X,hX,hD⟩ := hω
  obtain ⟨hf,hb⟩ := H X hD n
  rw [hX,counting_cube hf]
  simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hb

theorem stationary_first [Nonempty (Fin d)] (hv : generic V) (hZ : Measurable Z)
    (hs : ∀ v : Fin d → ℝ, P.map (fun ω => (Z ω).map (v + ·)) = P.map Z)
    (hsupp : ∀ᵐ ω ∂P, ∃ X, Z ω = Measure.count.restrict X ∧ supported V X) :
    P.bind Z = ENNReal.ofReal (intensity P Z) • volume := by
  haveI := first_finite hv hZ hsupp
  haveI := stationary_invariant hZ hs
  let c := Measure.addHaarScalarFactor (P.bind Z) volume
  have hc : P.bind Z = (c : ℝ≥0∞) • volume := Measure.isAddLeftInvariant_eq_smul _ _
  have he : intensity P Z = (c : ℝ) := by
    rw [intensity,measureReal_def,hc,Measure.smul_apply,smul_eq_mul,Period.unit_cube_mass,
      mul_one,ENNReal.coe_toReal]
  rw [he,ENNReal.ofReal_coe_nnreal]
  exact hc

theorem empirical_mean [Nonempty (Fin d)] (hv : generic V) (hZ : Measurable Z)
    (hs : ∀ v : Fin d → ℝ, P.map (fun ω => (Z ω).map (v + ·)) = P.map Z)
    (hsupp : ∀ᵐ ω ∂P, ∃ X, Z ω = Measure.count.restrict X ∧ supported V X) (n : ℕ) :
    Integrable (empirical Z n) P ∧ (∫ ω, empirical Z n ω ∂P) = intensity P Z := by
  have hm : MeasurableSet (cube d n) := measurableSet_closedBall
  have hi : AEMeasurable (fun ω => Z ω (cube d n)) P :=
    ((Measure.measurable_coe hm).comp hZ).aemeasurable
  haveI := first_finite hv hZ hsupp
  have hf : (∫⁻ ω, Z ω (cube d n) ∂P) < ∞ := by
    rw [← Measure.bind_apply hm hZ.aemeasurable]
    exact (isCompact_closedBall _ _).measure_lt_top
  refine ⟨(integrable_toReal_of_lintegral_ne_top hi hf.ne).div_const _,?_⟩
  have hr := radius_pos n
  have hp : 0 ≤ intensity P Z := measureReal_nonneg
  unfold empirical
  rw [integral_div,integral_toReal hi (ae_lt_top' hi hf.ne),← Measure.bind_apply hm hZ.aemeasurable,
    stationary_first hv hZ hs hsupp,Measure.smul_apply,smul_eq_mul,cube,
    Real.volume_pi_closedBall _ hr.le,Fintype.card_fin,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hp,ENNReal.toReal_ofReal (by positivity),mul_div_cancel_right₀ _ (by positivity)]

theorem saturation_intensity [Nonempty (Fin d)] [Nonempty (Fin m)]
    (hv : generic V) (hZ : Measurable Z)
    (hs : ∀ v : Fin d → ℝ, P.map (fun ω => (Z ω).map (v + ·)) = P.map Z)
    (hsupp : ∀ᵐ ω ∂P, ∃ X, Z ω = Measure.count.restrict X ∧ supported V X) :
    intensity P Z ≤ density V ∧ (intensity P Z = density V →
      Tendsto (fun n => ∫ ω, |empirical Z n ω - density V| ∂P) atTop (𝓝 0) ∧
      ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ᵐ ω ∂P,
        Tendsto (fun i => empirical Z (k i) ω) atTop (𝓝 (density V))) := by
  obtain ⟨C,_,H⟩ := packing hv
  have hi := empirical_mean hv hZ hs hsupp
  refine mean_le_and_eq_subsequence (C := C) (fun n => (hi n).1) (fun n => (hi n).2) ?_ ?_
  · filter_upwards [hsupp] with ω hω
    obtain ⟨X,hX,hD⟩ := hω
    intro n
    obtain ⟨hf,hb⟩ := H X hD n
    have := radius_pos n
    rw [empirical,hX,counting_cube hf,ENNReal.toReal_natCast]
    exact (div_le_iff₀ (by positivity)).mpr hb
  · filter_upwards [hsupp] with ω hω
    obtain ⟨X,hX,hD⟩ := hω
    have hf := fun n => (H X hD n).1
    have he : (fun n => empirical Z n ω) = proportion X := by
      funext n
      rw [empirical,hX,counting_cube (hf n),ENNReal.toReal_natCast,proportion]
    rw [he]
    exact sample_limsup hv hf hD

#print axioms stationary_invariant
#print axioms first_finite
#print axioms stationary_first
#print axioms empirical_mean
#print axioms saturation_intensity
end Paper2.Saturation
end
