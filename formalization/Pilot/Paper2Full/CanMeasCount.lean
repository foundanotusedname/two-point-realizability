import Pilot.Paper2Full.CanMeasWeight
import Pilot.Paper2Full.BoltzmannCampbell

/-! Use a measurable version of the Boltzmann field. Counts enter before
deletion. An empty window produces the zero measure. -/
open MeasureTheory Set Paper2.FiniteGNZ Paper2.WindowGNZ Paper3.PoissonMarked
open scoped ENNReal
noncomputable section
namespace Paper2.Canonical
set_option maxHeartbeats 1500000
variable {E T Ω : Type} [MeasurableSpace E] [MeasurableSpace T] [MeasurableSpace Ω]
  {U : Measure E → E → ℝ≥0∞} {K : E → E → ℝ≥0∞}

def countDelete (μ : Measure E) (U : Measure E → E → ℝ≥0∞) (K : E → E → ℝ≥0∞)
    (η : Measure E) : ℕ → Measure (Measure E)
  | 0 => 0
  | n+1 => deleteSigma μ (U η) K η n

variable (μ : Measure E) [SigmaFinite μ]

theorem countDelete_meas (hu : Measurable (Function.uncurry U))
    (hK : Measurable (Function.uncurry K)) :
    Measurable (fun t : Measure E × ℕ => countDelete μ U K t.1 t.2) := by
  apply measurable_from_prod_countable
  intro m
  cases m with
  | zero => exact measurable_const
  | succ n => exact deleteSigma_family_meas μ hu hK n

theorem countDelete_joint (hu : Measurable (Function.uncurry U))
    (hK : Measurable (Function.uncurry K)) {F : T × Measure E → ℝ≥0∞} (hF : Measurable F) :
    Measurable (fun t : (T × Measure E) × ℕ =>
      ∫⁻ ξ, F (t.1.1,ξ) ∂countDelete μ U K t.1.2 t.2) := by
  apply measurable_from_prod_countable
  intro m
  cases m with
  | zero => simp only [countDelete,lintegral_zero_measure]; exact measurable_const
  | succ n => exact deleteSigma_joint μ hu hK n hF

theorem random_delete_joint (hu : Measurable (Function.uncurry U))
    (hK : Measurable (Function.uncurry K)) {Y : Ω → Measure E} (hy : Measurable Y)
    {N : Ω → ℕ} (hN : Measurable N) {F : T × Measure E → ℝ≥0∞} (hF : Measurable F) :
    Measurable (fun z : T × Ω => ∫⁻ ξ, F (z.1,ξ) ∂countDelete μ U K (Y z.2) (N z.2)) :=
  (countDelete_joint μ hu hK hF).comp
    ((measurable_fst.prodMk (hy.comp measurable_snd)).prodMk (hN.comp measurable_snd))

variable {d : ℕ} {p q : Space d → Space d → ℝ≥0∞}

theorem deleteSigma_version (m : Measure (Space d)) [SigmaFinite m]
    (hp : Measurable (Function.uncurry p)) (hq : Measurable (Function.uncurry q)) (n : ℕ) :
    ∃ D : Measure (Space d) → Measure (Measure (Space d)), Measurable D ∧
      (∀ η, IsLocallyFiniteMeasure η → D η = deleteSigma m (field p q η) (interaction p q) η n) ∧
      ∀ F : Space d × Measure (Space d) → ℝ≥0∞, Measurable F →
        Measurable (fun z : Space d × Measure (Space d) => ∫⁻ ξ, F (z.1,ξ) ∂D z.2) := by
  obtain ⟨V,hV,eV⟩ := field_version hp hq
  let U := fun η a => V (η,a)
  have hu : Measurable (Function.uncurry U) := hV
  have hK : Measurable (Function.uncurry (interaction p q)) := factor_meas.comp (hp.prodMk hq)
  refine ⟨fun η => deleteSigma m (U η) (interaction p q) η n,
    deleteSigma_family_meas m hu hK n,?_,fun _ hF => deleteSigma_joint m hu hK n hF⟩
  intro η hη
  change deleteSigma m (U η) (interaction p q) η n = _
  rw [show U η = field p q η from funext (eV η hη)]

theorem random_delete_version (m : Measure (Space d)) [SigmaFinite m]
    (hp : Measurable (Function.uncurry p)) (hq : Measurable (Function.uncurry q))
    {Y : Ω → Measure (Space d)} (hy : Measurable Y) {N : Ω → ℕ} (hN : Measurable N) :
    ∃ D : Ω → Measure (Measure (Space d)), Measurable D ∧
      (∀ ω, IsLocallyFiniteMeasure (Y ω) → D ω = countDelete m (field p q) (interaction p q) (Y ω) (N ω)) ∧
      ∀ F : Space d × Measure (Space d) → ℝ≥0∞, Measurable F →
        Measurable (fun z : Space d × Ω => ∫⁻ ξ, F (z.1,ξ) ∂D z.2) := by
  obtain ⟨V,hV,eV⟩ := field_version hp hq
  let U := fun η a => V (η,a)
  have hu : Measurable (Function.uncurry U) := hV
  have hK : Measurable (Function.uncurry (interaction p q)) := factor_meas.comp (hp.prodMk hq)
  refine ⟨fun ω => countDelete m U (interaction p q) (Y ω) (N ω),
    (countDelete_meas m hu hK).comp (hy.prodMk hN),?_,fun _ hF => random_delete_joint m hu hK hy hN hF⟩
  intro ω hω
  change countDelete m U (interaction p q) (Y ω) (N ω) = _
  cases N ω with
  | zero => rfl
  | succ n =>
    simp only [countDelete,show U (Y ω) = field p q (Y ω) from funext (eV _ hω)]

#print axioms countDelete_meas
#print axioms countDelete_joint
#print axioms random_delete_joint
#print axioms deleteSigma_version
#print axioms random_delete_version
end Paper2.Canonical
end
