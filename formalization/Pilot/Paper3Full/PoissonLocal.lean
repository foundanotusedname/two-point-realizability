import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Pilot.Paper3Full.PoissonProjection
import Pilot.Paper3Full.PoissonRetention

/-! Projection through the entire time axis. The local finiteness event is
simultaneous over bounded sets and does not require a deterministic time cutoff. -/
open MeasureTheory Paper3.PoissonSweep Paper3.PoissonSimple Paper3.PoissonPartition
open Paper3.PoissonExponent Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Paper3.PoissonMarked
attribute [local instance] PoissonEdges.law_prob
variable {d : ℕ} {p : ℝ → ℝ} {b : EuclideanSpace ℝ (Fin d) → ℝ}

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

def output (p : ℝ → ℝ) (b : Space d → ℝ) (z : Sample (SpaceTime d)) : Measure (Space d) :=
  projected Prod.fst (fun a => p a.2) (escape b) z

def mass (p : ℝ → ℝ) (L : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ici (0:ℝ), ENNReal.ofReal (p t) * ENNReal.ofReal (Real.exp (-(t * L)))

theorem output_meas (hp : Measurable p) (hm : Measurable b) {A : Set (Space d)}
    (hA : MeasurableSet A) : Measurable (fun z => output p b z A) :=
  projected_meas measurable_fst (hp.comp measurable_snd) (escape_meas hm) hA

theorem output_simple (hd : 0 < d) (p : ℝ → ℝ) (b : Space d → ℝ) :
    ∀ᵐ z ∂sampleLaw (intensity d), ∀ a, output p b z {a} = 0 ∨ output p b z {a} = 1 := by
  have h : Measure.QuasiMeasurePreserving Prod.fst (sampleLaw (intensity d)) (processLaw (intensity d)) :=
    Measure.quasiMeasurePreserving_fst
  filter_upwards [h.ae (ae_simple d hd)] with z hz a
  exact projected_singleton (π:=Prod.fst) z hz.1 a

theorem mean_window (hp : Measurable p) (bp : ∀ t, p t ∈ Icc 0 1)
    (hm : Measurable b) (hi : Integrable b) (hb : ∀ x, b x ∈ Icc (0:ℝ) 1)
    {A : Set (Space d)} (hA : MeasurableSet A) :
    (∫⁻ z, output p b z A ∂sampleLaw (intensity d)) = volume A * mass p (∫ x, b x) := by
  let f := A.indicator (fun _ => (1:ℝ≥0∞))
  let g := fun t : ℝ => ENNReal.ofReal (p t) * ENNReal.ofReal (Real.exp (-(t * ∫ x, b x)))
  have hf : Measurable f := measurable_const.indicator hA
  have hg : Measurable g := hp.ennreal_ofReal.mul
    ((measurable_id.mul_const (∫ x, b x)).neg.exp.ennreal_ofReal)
  unfold output
  simp_rw [projected_apply _ _ _ _ hA]
  refine (retained_one (p:=fun a : SpaceTime d => p a.2) (hp.comp measurable_snd)
    (fun a => bp a.2) hm hi hb (w:=fun a => f a.1) (hf.comp measurable_fst)).trans ?_
  have h : (∫⁻ x, f x) = volume A := by
    unfold f
    rw [lintegral_indicator hA,setLIntegral_one]
  simp only [mul_assoc]
  change (∫⁻ a, f a.1 * g a.2 ∂(volume : Measure (Space d)).prod (volume.restrict (Ici (0:ℝ)))) = _
  rw [lintegral_prod_mul hf.aemeasurable hg.aemeasurable,h]
  rfl

theorem bounded_output (hp : Measurable p) (bp : ∀ t, p t ∈ Icc 0 1)
    (hm : Measurable b) (hi : Integrable b) (hb : ∀ x, b x ∈ Icc (0:ℝ) 1)
    (hfin : mass p (∫ x, b x) < ∞) :
    ∀ᵐ z ∂sampleLaw (intensity d), ∀ A : Set (Space d), Bornology.IsBounded A → output p b z A < ∞ := by
  have hall : ∀ᵐ z ∂sampleLaw (intensity d), ∀ n : ℕ,
      output p b z (Metric.closedBall 0 (n:ℝ)) < ∞ := by
    apply ae_all_iff.mpr
    intro n
    apply ae_lt_top (output_meas hp hm Metric.isClosed_closedBall.measurableSet)
    rw [mean_window hp bp hm hi hb Metric.isClosed_closedBall.measurableSet]
    exact ENNReal.mul_ne_top (isCompact_closedBall (0:Space d) (n:ℝ)).measure_lt_top.ne hfin.ne
  filter_upwards [hall] with z hz A hA
  obtain ⟨r,hr⟩ := (Metric.isBounded_iff_subset_closedBall (0:Space d)).mp hA
  obtain ⟨n,hn⟩ := exists_nat_ge r
  exact (measure_mono (hr.trans (Metric.closedBall_subset_closedBall hn))).trans_lt (hz n)

theorem local_finite (hp : Measurable p) (bp : ∀ t, p t ∈ Icc 0 1)
    (hm : Measurable b) (hi : Integrable b) (hb : ∀ x, b x ∈ Icc (0:ℝ) 1)
    (hfin : mass p (∫ x, b x) < ∞) :
    ∀ᵐ z ∂sampleLaw (intensity d), IsLocallyFiniteMeasure (output p b z) := by
  filter_upwards [bounded_output hp bp hm hi hb hfin] with z hz
  exact ⟨fun a => ⟨Metric.ball a 1,Metric.ball_mem_nhds _ zero_lt_one,hz _ Metric.isBounded_ball⟩⟩

theorem mass_finite (bp : ∀ t, p t ∈ Icc 0 1) {L : ℝ} (hL : 0 < L) : mass p L < ∞ := by
  have hi : Integrable (fun t : ℝ => Real.exp (-(t * L))) (volume.restrict (Ici 0)) := by
    rw [Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
    simpa only [IntegrableOn,neg_mul,mul_comm L] using integrableOn_exp_mul_Ioi (neg_neg_of_pos hL) 0
  have h : (∫⁻ t in Ici (0:ℝ), ENNReal.ofReal (Real.exp (-(t * L)))) < ∞ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun t => (Real.exp_pos _).le)]
    exact ENNReal.ofReal_lt_top
  unfold mass
  refine lt_of_le_of_lt (lintegral_mono ?_) h
  intro t
  have hp : ENNReal.ofReal (p t) ≤ 1 := by simpa using ENNReal.ofReal_le_ofReal (bp t).2
  exact (mul_le_mul_of_nonneg_right hp (zero_le (ENNReal.ofReal (Real.exp (-(t * L)))))).trans (by simp)

theorem local_finite_pos (hp : Measurable p) (bp : ∀ t, p t ∈ Icc 0 1)
    (hm : Measurable b) (hi : Integrable b) (hb : ∀ x, b x ∈ Icc (0:ℝ) 1)
    (hL : 0 < ∫ x, b x) :
    ∀ᵐ z ∂sampleLaw (intensity d), IsLocallyFiniteMeasure (output p b z) :=
  local_finite hp bp hm hi hb (mass_finite bp hL)

#print axioms mass_finite
#print axioms local_finite_pos
#print axioms output_meas
#print axioms output_simple
#print axioms mean_window
#print axioms bounded_output
#print axioms local_finite
end Paper3.PoissonMarked
end
