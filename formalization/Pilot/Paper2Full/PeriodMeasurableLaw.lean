import Pilot.Paper2Full.PeriodRawLaw
import Pilot.Paper2Full.PeriodMeasurableLocal
import Pilot.Paper2Full.PeriodCountingLaw
import Pilot.Paper2Full.PeriodOneSupport

/-!
# Measurability of a random configuration by one-point tests

Inducing countably many coordinates is used both for convergence of laws
and measurability. The construction requires no measurable ordering of all
the points of an infinite configuration.
-/

open Set MeasureTheory Filter Topology Paper2.WindowGNZ Paper3.PoissonMarked
noncomputable section
namespace Paper2.Period

set_option maxHeartbeats 2400000
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
  [MeasurableSpace (LocalConfig d)] [BorelSpace (LocalConfig d)]

omit [MeasurableSpace (LocalConfig d)] [BorelSpace (LocalConfig d)] in
theorem coordinate_kernel {f : Space d → ℝ} (hc : Continuous f) (hs : HasCompactSupport f) :
    Continuous (fun y : Fin 1 → Fin d → ℝ => f ((EuclideanSpace.equiv (Fin d) ℝ).symm (y 0))) ∧
    HasCompactSupport (fun y : Fin 1 → Fin d → ℝ => f ((EuclideanSpace.equiv (Fin d) ℝ).symm (y 0))) := by
  let e := EuclideanSpace.equiv (Fin d) ℝ
  exact ⟨hc.comp (e.symm.continuous.comp (continuous_apply 0)),
    one_support (hs.comp_homeomorph e.symm.toHomeomorph)⟩

theorem measurable_coordinate_config (X : Ω → Set (Fin d → ℝ))
    (hx : ∀ x, ∀ K : Set (Fin d → ℝ), IsCompact K → (X x ∩ K).Finite)
    (h : ∀ f : (Fin 1 → Fin d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
      Measurable (fun x => observable f (X x))) :
    Measurable (fun x => coordinateConfig (X x) (hx x)) := by
  apply measurable_local_config
  intro f hc hs _
  simp only [coordinate_integral _ _ hc hs]
  exact h _ (coordinate_kernel hc hs).1 (coordinate_kernel hc hs).2

theorem coordinate_weak_limit {Ξ : ℕ → Type} [∀ n, MeasurableSpace (Ξ n)]
    (P : ProbabilityMeasure Ω) (Q : ∀ n, ProbabilityMeasure (Ξ n))
    (X : Ω → Set (Fin d → ℝ)) (Y : ∀ n, Ξ n → Set (Fin d → ℝ))
    (hx : ∀ x, ∀ K : Set (Fin d → ℝ), IsCompact K → (X x ∩ K).Finite)
    (hy : ∀ n z, ∀ K : Set (Fin d → ℝ), IsCompact K → (Y n z ∩ K).Finite)
    (hX : ∀ f : (Fin 1 → Fin d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
      Measurable (fun x => observable f (X x)))
    (hY : ∀ n, ∀ f : (Fin 1 → Fin d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
      Measurable (fun z => observable f (Y n z)))
    (hlim : ∀ f : (Fin 1 → Fin d → ℝ) → ℝ, Continuous f → HasCompactSupport f → (∀ y, 0 ≤ f y) →
      Tendsto (fun n => ∫ z, Real.exp (-observable f (Y n z)) ∂(Q n : Measure (Ξ n))) atTop
        (𝓝 (∫ x, Real.exp (-observable f (X x)) ∂(P : Measure Ω)))) :
    Tendsto (fun n => (Q n).map (measurable_coordinate_config (Y n) (hy n) (hY n)).aemeasurable)
      atTop (𝓝 (P.map (measurable_coordinate_config X hx hX).aemeasurable)) := by
  apply weak_from_random_configurations P Q _ _ (measurable_coordinate_config X hx hX)
    (fun n => measurable_coordinate_config (Y n) (hy n) (hY n))
  intro f hc hs hn
  simp only [coordinate_integral _ _ hc hs]
  exact hlim _ (coordinate_kernel hc hs).1 (coordinate_kernel hc hs).2 (fun _ => hn _)

#print axioms coordinate_kernel
#print axioms measurable_coordinate_config
#print axioms coordinate_weak_limit

end Paper2.Period
