import Pilot.Paper2Full.PeriodRepulsiveSelection
import Pilot.Paper2Full.PeriodErgodicCandidate

/-!
# Radial Gibbs closure for a stationary simple field on a probability space

The Gibbs states, their ergodic actions, the potentials and activities are
all witnesses. The target field need not itself be ergodic or isotropic.
-/
open Paper2.Selection Metric
open scoped ENNReal ContDiff
open Set MeasureTheory Filter Topology Paper2.WindowGNZ Paper3.PoissonMarked Paper2.Saturation
noncomputable section
namespace Paper2.Period

set_option maxHeartbeats 9400000
variable {d : ℕ} [Nonempty (Fin d)] {Ω : Type} [MeasurableSpace Ω]
  [MeasurableSpace (Orientation (Fin d))] [BorelSpace (Orientation (Fin d))]
  [MeasurableSpace (LocalConfig d)] [BorelSpace (LocalConfig d)]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem closure_from_action (X : Ω → Set (Fin d → ℝ))
    (hx : ∀ z, ∀ C : Set (Fin d → ℝ), IsCompact C → (X z ∩ C).Finite)
    (T : (Fin d → ℝ) → Ω → Ω) (hp : ∀ v, MeasurePreserving (T v) μ μ)
    (hmeas : Measurable T.uncurry)
    (ht : ∀ v x y, y ∈ X (T v x) ↔ (fun i => v i + y i) ∈ X x)
    (hi : ∀ r, 0 < r → Integrable (fun z => massAt X hx r z ^ 2) μ)
    (h1 : ∀ f : (Fin 1 → Fin d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
      Measurable (fun z => observable f (X z)))
    (h2 : ∀ f : (Fin 2 → Fin d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
      Measurable (fun z => observable f (X z)))
    {ρ : ℝ} (hρ : 0 < ρ) (hmean : ∀ h : (Fin d → ℝ) → ℝ, Continuous h → HasCompactSupport h →
      (∫ z, observable (fun y : Fin 1 → Fin d → ℝ => h (y 0)) (X z) ∂μ) = ρ * ∫ y, h y ∂volume) :
    ∃ (ν : Measure (Orientation (Fin d))) (hν : IsProbabilityMeasure ν)
      (P : ℕ → ProbabilityMeasure (SimpleSpace d)) (Y : ℕ → SimpleSpace d → Set (Fin d → ℝ))
      (hy : ∀ n u, ∀ C : Set (Fin d → ℝ), IsCompact C → (Y n u ∩ C).Finite)
      (hm : ∀ n, Measurable (fun u => coordinateConfig (Y n u) (hy n u))),
      (∀ Q, MeasurePreserving (orientProduct Q) ν ν) ∧
      (∀ n, ∀ g : (Fin d → ℝ) → ℝ, Continuous g → HasCompactSupport g →
        (∫ z, observable (fun y : Fin 1 → Fin d → ℝ => g (y 0)) (Y n z)
          ∂(P n : Measure (SimpleSpace d))) = ρ * ∫ y, g y ∂volume) ∧
      Tendsto (fun n => (P n).map (hm n).aemeasurable) atTop
        (𝓝 (ProbabilityMeasure.map (⟨ν.prod μ,by letI := hν; infer_instance⟩ : ProbabilityMeasure (Orientation (Fin d) × Ω))
          (measurable_coordinate_config (orientedSet X) (orientedSet_finite X hx)
            (fun _ h s => oriented_test_measurable X hx h1 h s)).aemeasurable)) ∧
      (∃ (α : Measure (Fin 2 → Fin d → ℝ)) (β : ℕ → Measure (Fin 2 → Fin d → ℝ)),
        IsLocallyFiniteMeasure α ∧ (∀ n, IsLocallyFiniteMeasure (β n)) ∧
        (∀ f : (Fin 2 → Fin d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
          (∫ y, f y ∂α) = ∫ uSample, observable f (orientedSet X uSample) ∂ν.prod μ) ∧
        (∀ n, ∀ f : (Fin 2 → Fin d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
          (∫ y, f y ∂β n) = ∫ uSample, observable f (Y n uSample) ∂(P n : Measure (SimpleSpace d))) ∧
        Tendsto (fun n => momentCoordinates (β n)) atTop (𝓝 (momentCoordinates α))) ∧
      ∀ n, ∃ S : (Fin d → ℝ) → SimpleSpace d → SimpleSpace d,
        Measurable S.uncurry ∧
        (∀ x, MeasurePreserving (S x) (P n : Measure (SimpleSpace d)) (P n : Measure (SimpleSpace d))) ∧
        (∀ x uSample y, y ∈ Y n (S x uSample) ↔ x + y ∈ Y n uSample) ∧
        (∀ A : Set (SimpleSpace d), MeasurableSet A →
          (∀ x, S x ⁻¹' A =ᵐ[(P n : Measure (SimpleSpace d))] A) →
          (P n : Measure (SimpleSpace d)) A = 0 ∨ (P n : Measure (SimpleSpace d)) Aᶜ = 0) ∧
        ∃ (z : ℝ≥0∞) (w : Space d → ℝ) (M : ℝ), 0 < z ∧ z ≠ ∞ ∧ ContDiff ℝ ∞ w ∧
          HasCompactSupport w ∧ (∀ x, w x ∈ Icc 0 M) ∧ (∀ x y, ‖x‖ = ‖y‖ → w x = w y) ∧
          ∀ t : Set (Space d), MeasurableSet t → Bornology.IsBounded t →
            Resamples (P n : Measure (SimpleSpace d)) (fun uSample => (coordinateConfig (Y n uSample)
              (hy n uSample)).val) t (volume.restrict t) z (rateField w) (repulsion w) := by
  obtain ⟨ν,m,W,hν,hleft,hW,sel⟩ := repulsive_gibbs_selection (Ξ:=fun _ => SimpleSpace d)
    X hx T hp hmeas ht hi h1 h2 hρ hmean
  haveI : ∀ l, Nonempty (Fin (m l)) := fun l => ⟨⟨0,by have := (hW l).1; omega⟩⟩
  choose aidx v B R hat hnear hbad hv hs hb hr hstat herg hd hlo hmeanY using
    fun l => simple_candidates (hW l).2.1
  let M (l k : ℕ) := 10*(aidx l k:ℝ)^2
  obtain ⟨j,a,ha,N,_,_,_,hfirst,hweak,hpair,hall⟩ := sel (fun _ _ => simpleRead) B R
    (fun _ _ => simpleRead_finite) (fun _ _ => simpleRead_measurable)
    (fun _ _ => simpleShift) aidx v M (fun _ _ => simpleShift_measurable d) hstat
    (fun _ _ => simpleShift_action) herg hat hnear hbad hv hs hb hr hd hlo hmeanY
  let P (n : ℕ) := B (n+N) (j (n+N))
  let Y (n : ℕ) (u : SimpleSpace d) := dilatedSet (a (n+N)) (simpleRead u)
  have hy (n : ℕ) (u : SimpleSpace d) : ∀ C : Set (Fin d → ℝ), IsCompact C → (Y n u ∩ C).Finite :=
    dilated_finite (ha (n+N)).ne' _ (simpleRead_finite u)
  have hm (n : ℕ) : Measurable (fun u => coordinateConfig (Y n u) (hy n u)) :=
    measurable_coordinate_config _ _ (dilated_measurable (ha (n+N)).ne' _
      (measurable_from_counts simpleRead simpleRead_finite simpleRead_measurable).1)
  refine ⟨ν,hν,P,Y,hy,hm,hleft,hfirst,hweak,hpair,?_⟩
  intro n
  obtain ⟨hm',hp',ha',he',z,w,_,hz,hfin,_,hc,hk,hb',hr',hd'⟩ := hall n
  exact ⟨fun x => simpleShift ((a (n+N))⁻¹ • x),hm',hp',ha',he',z,w,M (n+N) (j (n+N)),
    hz,hfin,hc,hk,hb',hr',hd'⟩

#print axioms closure_from_action
end Paper2.Period
