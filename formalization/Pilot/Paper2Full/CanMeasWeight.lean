import Pilot.Paper2Full.CanonicalDelete

/-! Fixed-count deletion with a jointly measurable exterior weight. The
reference product on tuples is fixed even as the exterior configuration varies. -/
open MeasureTheory Set Paper2.FiniteGNZ Paper2.WindowGNZ
open scoped ENNReal
noncomputable section
namespace Paper2.Canonical
set_option maxHeartbeats 1400000
variable {E T : Type} [MeasurableSpace E] [MeasurableSpace T]
  {U : Measure E → E → ℝ≥0∞} {K : E → E → ℝ≥0∞}

theorem weight_family_meas (hu : Measurable (Function.uncurry U))
    (hK : Measurable (Function.uncurry K)) (n : ℕ) :
    Measurable (fun z : Measure E × (Fin n → E) => weight (U z.1) K z.2) := by
  have hp : Measurable (fun x : Fin n → E => pairs K x) := by
    simpa only [weight,Finset.prod_const_one,one_mul] using
      (weight_meas (u:=fun _ => 1) measurable_const hK n)
  unfold weight
  refine Measurable.mul ?_ (hp.comp measurable_snd)
  exact Finset.measurable_prod _ fun i _ => hu.comp
    (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))

theorem fill_family_meas (n : ℕ) :
    Measurable (fun z : Measure E × (Fin n → E) => fill z.1 z.2) := by
  unfold fill
  exact measurable_fst.add (Finset.measurable_sum _ fun i _ =>
    Measure.measurable_dirac.comp ((measurable_pi_apply i).comp measurable_snd))

variable (μ : Measure E) [SigmaFinite μ]

theorem countZ_family_meas (hu : Measurable (Function.uncurry U))
    (hK : Measurable (Function.uncurry K)) (n : ℕ) :
    Measurable (fun η => countZ μ (U η) K n) :=
  (weight_family_meas hu hK n).lintegral_prod_right' (ν:=tuples μ n)

/-- The first parameter of the test is arbitrary. This also allows a
constant parameter when testing the mass of a measurable set. -/
theorem deleteSigma_joint (hu : Measurable (Function.uncurry U))
    (hK : Measurable (Function.uncurry K)) (n : ℕ) {F : T × Measure E → ℝ≥0∞} (hF : Measurable F) :
    Measurable (fun z : T × Measure E => ∫⁻ ξ, F (z.1,ξ) ∂deleteSigma μ (U z.2) K z.2 n) := by
  have ht (z : T × Measure E) : (∫⁻ ξ, F (z.1,ξ) ∂deleteSigma μ (U z.2) K z.2 n) =
      ((countZ μ (U z.2) K (n+1))⁻¹ * (↑(n+1) : ℝ≥0∞)) *
        ∫⁻ x, weight (U z.2) K x * F (z.1,fill z.2 x) ∂tuples μ n := by
    have hu' : Measurable (U z.2) := hu.comp (measurable_const.prodMk measurable_id)
    exact deleteSigma_test hu' hK z.2 n (g:=fun ξ => F (z.1,ξ))
      (hF.comp (measurable_const.prodMk measurable_id))
  simp_rw [ht]
  have hp : Measurable (fun t : (T × Measure E) × (Fin n → E) => (t.1.2,t.2)) :=
    measurable_fst.snd.prodMk measurable_snd
  have hi : Measurable (fun t : (T × Measure E) × (Fin n → E) =>
      weight (U t.1.2) K t.2 * F (t.1.1,fill t.1.2 t.2)) :=
    ((weight_family_meas hu hK n).comp hp).mul
      (hF.comp (measurable_fst.fst.prodMk ((fill_family_meas n).comp hp)))
  exact ((((countZ_family_meas μ hu hK (n+1)).comp measurable_snd).inv).mul measurable_const).mul
    (hi.lintegral_prod_right' (ν:=tuples μ n))

private theorem measurable_from_joint_tests {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (D : A → Measure B)
    (h : ∀ F : Unit × B → ℝ≥0∞, Measurable F →
      Measurable (fun z : Unit × A => ∫⁻ ξ, F (z.1,ξ) ∂D z.2)) : Measurable D := by
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  let F : Unit × B → ℝ≥0∞ := fun z => S.indicator (fun _ => (1 : ℝ≥0∞)) z.2
  have hf : Measurable F := (measurable_const.indicator hS).comp measurable_snd
  have hc : Measurable (fun a : A => ((),a)) := measurable_const.prodMk measurable_id
  have hm := (h F hf).comp hc
  have he : (fun a => D a S) = (fun z : Unit × A => ∫⁻ ξ, F (z.1,ξ) ∂D z.2) ∘ (fun a => ((),a)) := by
    funext a
    exact (lintegral_indicator_one (μ:=D a) hS).symm
  rw [he]
  exact hm

theorem deleteSigma_family_meas (hu : Measurable (Function.uncurry U))
    (hK : Measurable (Function.uncurry K)) (n : ℕ) :
    Measurable (fun η => deleteSigma μ (U η) K η n) := by
  refine measurable_from_joint_tests (fun η => deleteSigma μ (U η) K η n) ?_
  intro F hF
  exact deleteSigma_joint μ hu hK n hF

#print axioms weight_family_meas
#print axioms fill_family_meas
#print axioms countZ_family_meas
#print axioms deleteSigma_joint
#print axioms deleteSigma_family_meas
end Paper2.Canonical
end
