import Pilot.Paper2Full.SaturationTranslate
import Pilot.Paper2Full.PeriodStationary

/-! Spatial and phase averages commute by Fubini. Bounded periodic tests
have a limit independent of the fixed phase of a template copy. -/
open Set MeasureTheory Metric Filter Matrix Paper2.Period
open scoped Topology
noncomputable section
namespace Paper2.Saturation
set_option maxHeartbeats 1600000
variable {d : ℕ} {M a : ℝ}

theorem spatial_expectation {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {g : Ω → (Fin d → ℝ) → ℝ}
    (hg : Measurable (Function.uncurry g)) (hb : ∀ u x, |g u x| ≤ M)
    (he : ∀ x, (∫ u, g u x ∂P) = a) (n : ℕ) :
    Integrable (fun u => spatial (g u) n) P ∧ (∫ u, spatial (g u) n ∂P) = a := by
  let ν := (volume : Measure (Fin d → ℝ)).restrict (cube d n)
  haveI : IsFiniteMeasure ν := by
    constructor
    rw [show ν = volume.restrict (cube d n) from rfl,Measure.restrict_apply_univ]
    exact (isCompact_closedBall _ _).measure_lt_top
  have hi : Integrable (Function.uncurry g) (P.prod ν) := by
    refine (integrable_const M).mono' hg.aestronglyMeasurable ?_
    exact ae_of_all _ fun p => (Real.norm_eq_abs _).trans_le (hb p.1 p.2)
  refine ⟨hi.integral_prod_left.div_const _,?_⟩
  have hr := radius_pos n
  unfold spatial
  rw [integral_div,integral_integral_swap hi]
  simp only [he,ν,integral_const,smul_eq_mul,Measure.real,Measure.restrict_apply_univ,
    cube,Real.volume_pi_closedBall _ hr.le,Fintype.card_fin,ENNReal.toReal_ofReal
    (by positivity : 0 ≤ (2*radius n)^d)]
  exact mul_div_cancel_left₀ _ (by positivity)

theorem periodic_spatial (A : Matrix (Fin d) (Fin d) ℝ) (ha : IsUnit A.det)
    {f : (Fin d → ℝ) → ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ M)
    (hp : ∀ (z : Fin d → ℤ) x, f (A *ᵥ (fun i => (z i : ℝ)) + x) = f x) :
    Tendsto (spatial f) atTop (𝓝 (∫ u in Icc (0 : Fin d → ℝ) 1, f (A *ᵥ u))) := by
  let P := (volume : Measure (Fin d → ℝ)).restrict (Icc 0 1)
  haveI : IsProbabilityMeasure P := ⟨by
    rw [show P = volume.restrict (Icc 0 1) from rfl,Measure.restrict_apply_univ,unit_cube_mass]⟩
  let g := fun u x => f (A *ᵥ u + x)
  have hg : Measurable (Function.uncurry g) :=
    hf.comp ((continuous_const.matrix_mulVec continuous_fst).add continuous_snd).measurable
  let a := ∫ u, f (A *ᵥ u) ∂P
  have he (x : Fin d → ℝ) : (∫ u, g u x ∂P) = a := by
    have h := periodic_cube_integral (fun u => f (A *ᵥ u))
      (fun z u => by simp only [mulVec_add,hp]) (A⁻¹ *ᵥ x)
    simp only [mulVec_add,mulVec_mulVec,mul_nonsing_inv _ ha,one_mulVec] at h
    refine Eq.trans (integral_congr_ae (μ := P) (ae_of_all _ fun u =>
      show g u x = f (x + A *ᵥ u) by simp only [g,add_comm])) h
  have hi := spatial_expectation hg (fun u x => hb (A *ᵥ u + x)) he
  let F := fun n u => spatial (g u) n - spatial f n
  have hfi (n : ℕ) : Integrable (F n) P := (hi n).1.sub (integrable_const _)
  have hd := tendsto_integral_of_dominated_convergence (μ := P) (F := F)
    (f := fun _ => (0:ℝ)) (fun _ => M+M) (fun n => (hfi n).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ fun u => by
      exact (norm_sub_le _ _).trans (add_le_add
        ((Real.norm_eq_abs _).trans_le (spatial_abs n (fun x => hb (A *ᵥ u + x))))
        ((Real.norm_eq_abs _).trans_le (spatial_abs n hb))))
    (ae_of_all _ fun u => translated_spatial hf hb (A *ᵥ u))
  rw [integral_zero] at hd
  have h0 : Tendsto (fun n => a - ∫ u, F n u ∂P) atTop (𝓝 a) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := a)).sub hd
  refine h0.congr' (Eventually.of_forall fun n => ?_)
  rw [show (∫ u, F n u ∂P) = a - spatial f n by
    unfold F
    rw [integral_sub (hi n).1 (integrable_const _),(hi n).2,integral_const]
    simp,sub_sub_cancel]

#print axioms spatial_expectation
#print axioms periodic_spatial
end Paper2.Saturation
end
