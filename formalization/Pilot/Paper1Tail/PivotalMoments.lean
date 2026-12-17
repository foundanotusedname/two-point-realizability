import Pilot.Paper1Tail.PivotalIntegral

/-! Fresh uniform marks for every update in a finite cell. The first mark
is split from the product distribution before applying the induction hypothesis. -/
open MeasureTheory Paper1Phase.FluxReal
noncomputable section
namespace Paper1Tail.Pivotal
attribute [local instance] Paper1Phase.FluxReal.uniform_prob

abbrev tape (n : ℕ) := Measure.pi (fun _ : Fin n => uniform)

variable {I : Type} [Fintype I] [DecidableEq I] {x : I → ℝ}

theorem bounded_integrable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → ℝ} (hf : Measurable f) (h : ∀ ω, 0 ≤ f ω ∧ f ω ≤ 1) : Integrable f μ := by
  refine (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable ?_
  exact ae_of_all _ fun ω => by simpa only [Real.norm_eq_abs,abs_of_nonneg (h ω).1] using (h ω).2

theorem split_run (hx : ∀ k, 0 ≤ x k ∧ x k ≤ 1) (n : ℕ) {F : (I → ℝ) → ℝ}
    (hf : Measurable F) (hb : ∀ y, (∀ k, 0 ≤ y k ∧ y k ≤ 1) → 0 ≤ F y ∧ F y ≤ 1) :
    (∫ t, F (run (n+1) x t) ∂tape (n+1)) =
      ∫ u, ∫ t, F (run n (step x u) t) ∂tape n ∂uniform := by
  let f := fun p : ℝ × (Fin n → ℝ) => F (run n (step x p.1) p.2)
  have hi : Integrable f (uniform.prod (tape n)) := by
    refine bounded_integrable (hf.comp (run_measurable n
      (step_measurable (measurable_const (a:=x)) measurable_fst) measurable_snd)) ?_
    exact fun p => hb _ (run_spec (step_spec hx p.1).1 n p.2).1
  have hp := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => uniform) 0
  exact (hp.integral_comp' f).trans (integral_prod f hi)

theorem run_mean (hx : ∀ k, 0 ≤ x k ∧ x k ≤ 1) (n : ℕ) (k : I) :
    (∫ t, run n x t k ∂tape n) = x k := by
  induction n generalizing x with
  | zero => simp [run]
  | succ n ih =>
    refine (split_run hx n (measurable_pi_apply k) (fun _ h => h k)).trans ?_
    refine Eq.trans ?_ (step_mean x k)
    exact integral_congr_ae (ae_of_all _ fun u => ih (step_spec hx u).1)

omit [Fintype I] [DecidableEq I] in
theorem pair_range (y : I → ℝ) (h : ∀ k, 0 ≤ y k ∧ y k ≤ 1) (k l : I) :
    0 ≤ y k * y l ∧ y k * y l ≤ 1 :=
  ⟨mul_nonneg (h k).1 (h l).1,(mul_le_of_le_one_right (h k).1 (h l).2).trans (h k).2⟩

theorem run_product (hx : ∀ k, 0 ≤ x k ∧ x k ≤ 1) (n : ℕ) {k l : I} (hkl : k ≠ l) :
    (∫ t, run n x t k * run n x t l ∂tape n) ≤ x k * x l := by
  induction n generalizing x with
  | zero => simp [run]
  | succ n ih =>
    have hm : Measurable (fun y : I → ℝ => y k * y l) := (measurable_pi_apply k).mul (measurable_pi_apply l)
    refine (split_run hx n hm (fun y h => pair_range y h k l)).trans_le ?_
    refine le_trans ?_ (step_product x hkl)
    have hi : Integrable (fun u => step x u k * step x u l) uniform :=
      bounded_integrable (hm.comp (step_measurable measurable_const measurable_id))
        (fun u => pair_range _ (step_spec hx u).1 k l)
    refine integral_mono_of_nonneg ?_ hi (ae_of_all _ fun u => ih (step_spec hx u).1)
    exact ae_of_all _ fun u => integral_nonneg fun t =>
      (pair_range _ (run_spec (step_spec hx u).1 n t).1 k l).1

#print axioms bounded_integrable
#print axioms split_run
#print axioms run_mean
#print axioms pair_range
#print axioms run_product
end Paper1Tail.Pivotal
end
