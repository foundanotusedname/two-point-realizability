import Pilot.Paper1Phase.RankPhaseSlices
import Pilot.Paper1Closure.BinaryLimit

/-! A common uniform phase is sampled for the whole lattice. Its averaged
pushforward is an explicit probability measure on the binary field. -/
open MeasureTheory Paper1Full.Resampling Paper1Full.Conservation Paper1.Closure Finset
open scoped ENNReal
noncomputable section
namespace Paper1.RankPhase
set_option maxHeartbeats 1400000
variable {d m : ℕ} {φ : ℝ} {D : Grid d → ℝ} {μ : Measure (Paper1.Closure.Field d)}

def replicateAt (i : Fin d) (a : Fin m) (w : Paper1.Closure.Field d) : Paper1.Closure.Field d :=
  fun x => w (coarse i a x)

def liftLaw (i : Fin d) (m : ℕ) (μ : Measure (Paper1.Closure.Field d)) :=
  (m:ℝ≥0∞)⁻¹ • ∑ a : Fin m, μ.map (replicateAt i a)

def liftKernel (i : Fin d) (m : ℕ) (D : Grid d → ℝ) (x : Grid d) :=
  (m:ℝ)⁻¹ * ∑ a : Fin m, D (coarse i a x)

theorem replicate_meas (i : Fin d) (a : Fin m) : Measurable (replicateAt i a) :=
  measurable_pi_lambda _ (fun x => measurable_pi_apply (coarse i a x))

theorem lift_apply (i : Fin d) (m : ℕ) (μ : Measure (Paper1.Closure.Field d))
    {S : Set (Paper1.Closure.Field d)} (hs : MeasurableSet S) :
    liftLaw i m μ S = (m:ℝ≥0∞)⁻¹ * ∑ a : Fin m, μ (replicateAt i a ⁻¹' S) := by
  simp only [liftLaw,Measure.smul_apply,smul_eq_mul,Measure.finset_sum_apply,
    Measure.map_apply (replicate_meas _ _) hs]

theorem lift_prob (i : Fin d) (hm : 0 < m) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (liftLaw i m μ) := by
  constructor
  rw [lift_apply _ _ _ MeasurableSet.univ]
  simp [nsmul_eq_mul,ENNReal.inv_mul_cancel,hm.ne']

theorem lift_stationary (i : Fin d) (m : ℕ) (hμ : BinaryLaw φ D μ) (x : Grid d) :
    MeasurePreserving (shift x) (liftLaw i m μ) (liftLaw i m μ) := by
  refine ⟨shift_meas x,?_⟩
  ext S hs
  rw [Measure.map_apply (shift_meas x) hs,lift_apply _ _ _ (hs.preimage (shift_meas _)),
    lift_apply _ _ _ hs]
  congr 1
  apply Fintype.sum_equiv (rotatePhase i x m)
  intro a
  have he : shift x ∘ replicateAt i a = replicateAt i (rotatePhase i x m a) ∘ shift (coarse i a x) := by
    funext w y
    exact congrArg w (coarse_add i a x y)
  rw [← Set.preimage_comp,he,Set.preimage_comp]
  exact (hμ.2.1 _).measure_preimage (hs.preimage (replicate_meas _ _)).nullMeasurableSet

theorem lift_integral (i : Fin d) (m : ℕ) [IsProbabilityMeasure μ]
    {f : Paper1.Closure.Field d → ℝ} (hf : Continuous f) :
    (∫ w, f w ∂liftLaw i m μ) = (m:ℝ)⁻¹ * ∑ a : Fin m, ∫ w, f (replicateAt i a w) ∂μ := by
  have hi (a : Fin m) : Integrable f (μ.map (replicateAt i a)) := by
    letI := isProbabilityMeasure_map (μ:=μ) (replicate_meas i a).aemeasurable
    exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [liftLaw,integral_smul_measure,integral_finset_sum_measure (fun a _ => hi a),
    ENNReal.toReal_inv,ENNReal.toReal_natCast,smul_eq_mul]
  congr 1
  exact sum_congr rfl fun a _ => integral_map (replicate_meas i a).aemeasurable hf.aestronglyMeasurable

theorem lift_binary (i : Fin d) (hm : 0 < m) (hμ : BinaryLaw φ D μ) :
    BinaryLaw φ (liftKernel i m D) (liftLaw i m μ) := by
  letI := hμ.1
  have hM : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  refine ⟨lift_prob i hm,lift_stationary i m hμ,?_,?_⟩
  · intro x
    rw [lift_integral i m (read_continuous x)]
    change (m:ℝ)⁻¹ * (∑ a : Fin m, ∫ w, readAt (coarse i a x) w ∂μ) = φ
    simp only [hμ.2.2.1,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,inv_mul_cancel_left₀ hM]
  · intro x y
    rw [lift_integral i m ((read_continuous x).mul (read_continuous y))]
    have he (a : Fin m) : (∫ w, readAt x (replicateAt i a w) * readAt y (replicateAt i a w) ∂μ) =
        D (coarse i (rotatePhase i x m a) (y-x)) + φ^2 := by
      have hz := coarse_add i a x (y-x)
      rw [add_sub_cancel] at hz
      have hr : coarse i a y - coarse i a x = coarse i (rotatePhase i x m a) (y-x) := by
        rw [hz,add_sub_cancel_left]; rfl
      rw [← hr]
      exact sub_eq_iff_eq_add.mp (hμ.2.2.2 _ _)
    simp only [he,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      mul_add,inv_mul_cancel_left₀ hM,add_sub_cancel_right,liftKernel]
    exact congrArg ((m:ℝ)⁻¹ * ·) (Equiv.sum_comp (rotatePhase i x m) (fun b => D (coarse i b (y-x))))

#print axioms replicate_meas
#print axioms lift_apply
#print axioms lift_prob
#print axioms lift_stationary
#print axioms lift_integral
#print axioms lift_binary
end Paper1.RankPhase
end
