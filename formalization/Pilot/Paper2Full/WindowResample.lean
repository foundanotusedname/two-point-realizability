import Pilot.Paper2Full.WindowAverage

/-! A Gibbs update keeps the exterior measure and resamples an unordered
interior using the normalized grand canonical weights. -/
open MeasureTheory Set Paper2.FiniteGNZ
open scoped ENNReal
noncomputable section
namespace Paper2.WindowGNZ
variable {E Ω : Type} [MeasurableSpace E] [MeasurableSpace Ω]

/-- The integrated resampling equation at one window. The reference measure
is volume restricted to the window in the continuum application. -/
def Resamples (P : Measure Ω) (Z : Ω → Measure E) (s : Set E) (μ : Measure E)
    (z : ℝ≥0∞) (U : Measure E → E → ℝ≥0∞) (K : E → E → ℝ≥0∞) : Prop :=
  (∀ᵐ ω ∂P, partition μ z (U ((Z ω).restrict sᶜ)) K ≠ ∞) ∧
  ∀ H : Measure E → ℝ≥0∞, Measurable H → (∫⁻ ω, H (Z ω) ∂P) =
    ∫⁻ ω, average μ z (U ((Z ω).restrict sᶜ)) K
      (fun _ x => H (fill ((Z ω).restrict sᶜ) x)) ∂P

/-- In a finite volume with zero interaction this is satisfied by the
actual grand canonical probability law on random ordered tuples. -/
theorem free_update (μ : Measure E) [IsFiniteMeasure μ] {z : ℝ≥0∞} (hz : z ≠ ∞) :
    IsProbabilityMeasure (law μ z (fun _ => 1) (fun _ _ => 1)) ∧
    Resamples (law μ z (fun _ => 1) (fun _ _ => 1)) (fun p => fill 0 p.2) univ μ z
      (fun _ _ => 1) (fun _ _ => 1) := by
  haveI := free_probability μ hz
  refine ⟨inferInstance,ae_of_all _ fun _ => partition_ne_top μ hz (fun _ => le_rfl)
    (fun _ _ => le_rfl),?_⟩
  intro H hH
  simp only [compl_univ,Measure.restrict_empty,lintegral_const,measure_univ,mul_one,one_mul]
  exact law_integral μ z measurable_const measurable_const (G:=fun _ x => H (fill 0 x))
    (fun n => hH.comp (fill_meas _ n))

/-- Forward Campbell identity. The two representative equations only identify
the same full-configuration observations on the resampled strata. -/
theorem resample_test {P : Measure Ω} {Z : Ω → Measure E} {s : Set E} (hs : MeasurableSet s)
    {μ : Measure E} [SigmaFinite μ] {z : ℝ≥0∞} {U : Measure E → E → ℝ≥0∞}
    {K : E → E → ℝ≥0∞} (hd : Resamples P Z s μ z U K)
    (hu : ∀ᵐ ω ∂P, Measurable (U ((Z ω).restrict sᶜ)))
    (hk : Measurable (Function.uncurry K)) (hsym : ∀ a b, K a b = K b a)
    {G : E → Measure E → ℝ≥0∞} (hg : Measurable (Function.uncurry G))
    (h0 : ∀ a ∉ s, ∀ ξ, G a ξ = 0)
    {A B : Measure E → ℝ≥0∞} (ha : Measurable A) (hb : Measurable B)
    (hr : ∀ᵐ ω ∂P, ∀ n (x : Fin n → E), let η := (Z ω).restrict sᶜ
      A (fill η x) = (∫⁻ a, G a (fill η x) ∂fill η x) ∧
      B (fill η x) = ∫⁻ a, z * insertion (U η) K a x * G a (fill η x + Measure.dirac a) ∂μ) :
    (∫⁻ ω, A (Z ω) ∂P) = ∫⁻ ω, B (Z ω) ∂P := by
  rw [hd.2 A ha,hd.2 B hb]
  apply lintegral_congr_ae
  filter_upwards [hd.1,hu,hr] with ω hp hm he
  let η := (Z ω).restrict sᶜ
  have he0 : ∀ᵐ a ∂η, ∀ ξ, G a ξ = 0 := by
    filter_upwards [ae_restrict_mem hs.compl] with a ha using h0 a ha
  have eA : (fun n (x : Fin n → E) => A (fill η x)) =
      fun _ x => ∫⁻ a, G a (fill η x) ∂fill η x := funext fun n => funext fun x => (he n x).1
  have eB : (fun n (x : Fin n → E) => B (fill η x)) =
      fun _ x => ∫⁻ a, z * insertion (U η) K a x * G a (fill η x + Measure.dirac a) ∂μ :=
    funext fun n => funext fun x => (he n x).2
  change average μ z (U η) K (fun _ x => A (fill η x)) = average μ z (U η) K (fun _ x => B (fill η x))
  rw [eA,eB]
  exact window_identity μ η hp hm hk hsym hg he0

#print axioms free_update
#print axioms resample_test
end Paper2.WindowGNZ
end
