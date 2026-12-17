import Pilot.Paper2Full.PeriodCompactFourth
import Pilot.Paper2Full.PeriodWeakSelection
import Pilot.Paper2Full.PeriodDLRClusters

/-!
# Diagonal selection for repulsive specifications

The fourth moments and the support of all cluster points are deduced from
the resampling equations and the repulsion profile. The remaining inputs
are the existence, ergodicity and density lower bound of the chosen components.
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
  {Ξ : ℕ → Type} [∀ l, MeasurableSpace (Ξ l)] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem repulsive_gibbs_selection (X : Ω → Set (Fin d → ℝ))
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
    ∃ (ν : Measure (Orientation (Fin d))) (m : ℕ → ℕ) (W : ∀ l, Matrix (Fin d) (Fin d ⊕ Fin (m l)) ℝ)
      (hν : IsProbabilityMeasure ν), (∀ Q, MeasurePreserving (orientProduct Q) ν ν) ∧
      (∀ l, 3 ≤ m l ∧ generic (W l) ∧ IsUnit (basis (W l)).det) ∧
      ∀ (Y : ∀ l, ℕ → Ξ l → Set (Fin d → ℝ)) (P : ∀ l, ℕ → ProbabilityMeasure (Ξ l))
        (R : ℕ → ℕ → ℝ)
        (hy : ∀ l j z, ∀ C : Set (Fin d → ℝ), IsCompact C → (Y l j z ∩ C).Finite)
        (hm : ∀ l k, Measurable (fun z => (coordinateConfig (Y l k z) (hy l k z)).val))
        (U : ∀ l, ℕ → (Fin d → ℝ) → Ξ l → Ξ l)
        (aidx : ℕ → ℕ → ℕ) (v : ℕ → ℕ → Space d → ℝ) (M : ℕ → ℕ → ℝ),
        (∀ l k, Measurable (U l k).uncurry) →
        (∀ l k x, MeasurePreserving (U l k x) (P l k : Measure (Ξ l)) (P l k : Measure (Ξ l))) →
        (∀ l k x uSample y, y ∈ Y l k (U l k x uSample) ↔ x + y ∈ Y l k uSample) →
        (∀ l k, ∀ A : Set (Ξ l), MeasurableSet A →
          (∀ x, U l k x ⁻¹' A =ᵐ[(P l k : Measure (Ξ l))] A) →
          (P l k : Measure (Ξ l)) A = 0 ∨ (P l k : Measure (Ξ l)) Aᶜ = 0) →
        (∀ l, Tendsto (aidx l) atTop atTop) →
        (∀ l, ∃ b : ℝ, 0 < b ∧ ∀ k x, ‖x‖ ≤ b/3 → v l k x = 10*(aidx l k:ℝ)^2) →
        (∀ l k x, ‖x‖ ≤ (aidx l k:ℝ) → (aidx l k:ℝ)⁻¹ ≤ infDist ‖x‖ (DistSet (W l)) →
          v l k x = 10*(aidx l k:ℝ)^2) →
        (∀ l k, ContDiff ℝ ∞ (v l k)) → (∀ l k, HasCompactSupport (v l k)) →
        (∀ l k x, v l k x ∈ Icc 0 (M l k)) → (∀ l k x y, ‖x‖ = ‖y‖ → v l k x = v l k y) →
        (∀ l k, ∀ t : Set (Space d), MeasurableSet t → Bornology.IsBounded t →
          Resamples (P l k : Measure (Ξ l)) (fun uSample => (coordinateConfig (Y l k uSample) (hy l k uSample)).val)
            t (volume.restrict t) (ENNReal.ofReal (Real.exp ((aidx l k:ℝ)^2)))
            (field (fun x y => ENNReal.ofReal (v l k (x-y))) (fun _ _ => 0))
            (interaction (fun x y => ENNReal.ofReal (v l k (x-y))) (fun _ _ => 0))) →
        (∀ l, ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, density (W l) - ε ≤ R l k) →
        (∀ l j, ∀ g : (Fin d → ℝ) → ℝ, Continuous g → HasCompactSupport g →
          (∫ z, observable (fun y : Fin 1 → Fin d → ℝ => g (y 0)) (Y l j z)
            ∂(P l j : Measure (Ξ l))) = R l j * ∫ y, g y ∂volume) →
        ∃ (j : ℕ → ℕ) (a : ℕ → ℝ) (ha : ∀ n, 0 < a n) (N : ℕ),
          (∀ l, l ≤ j l) ∧ Tendsto (fun l => R l (j l)) atTop (𝓝 ρ) ∧ Tendsto a atTop (𝓝 1) ∧
          (∀ n : ℕ, ∀ g : (Fin d → ℝ) → ℝ, Continuous g → HasCompactSupport g →
            (∫ z, observable (fun y : Fin 1 → Fin d → ℝ => g (y 0))
              (dilatedSet (a (n+N)) (Y (n+N) (j (n+N)) z)) ∂(P (n+N) (j (n+N)) : Measure (Ξ (n+N)))) =
              ρ * ∫ y, g y ∂volume) ∧
          Tendsto (fun n => (P (n+N) (j (n+N))).map (measurable_coordinate_config
            (fun z => dilatedSet (a (n+N)) (Y (n+N) (j (n+N)) z))
            (fun z => dilated_finite (ha (n+N)).ne' _ (hy (n+N) (j (n+N)) z))
            (dilated_measurable (ha (n+N)).ne' _ (measurable_from_counts (Y (n+N) (j (n+N))) (hy (n+N) (j (n+N))) (hm (n+N) (j (n+N)))).1)).aemeasurable) atTop
            (𝓝 (ProbabilityMeasure.map (⟨ν.prod μ,by letI := hν; infer_instance⟩ : ProbabilityMeasure (Orientation (Fin d) × Ω))
              (measurable_coordinate_config (orientedSet X) (orientedSet_finite X hx)
                (fun _ h s => oriented_test_measurable X hx h1 h s)).aemeasurable)) ∧
          (∃ (α : Measure (Fin 2 → Fin d → ℝ)) (β : ℕ → Measure (Fin 2 → Fin d → ℝ)),
            IsLocallyFiniteMeasure α ∧ (∀ n, IsLocallyFiniteMeasure (β n)) ∧
            (∀ f : (Fin 2 → Fin d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
              (∫ y, f y ∂α) = ∫ uSample, observable f (orientedSet X uSample) ∂ν.prod μ) ∧
            (∀ n, ∀ f : (Fin 2 → Fin d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
              (∫ y, f y ∂β n) = ∫ uSample, observable f (dilatedSet (a (n+N)) (Y (n+N) (j (n+N)) uSample))
                ∂(P (n+N) (j (n+N)) : Measure (Ξ (n+N)))) ∧
            Tendsto (fun n => momentCoordinates (β n)) atTop (𝓝 (momentCoordinates α))) ∧
          ∀ n : ℕ,
            let i := n+N
            let S := fun x => U i (j i) ((a i)⁻¹ • x)
            let D := fun uSample => dilatedSet (a i) (Y i (j i) uSample)
            Measurable S.uncurry ∧
            (∀ x, MeasurePreserving (S x) (P i (j i) : Measure (Ξ i)) (P i (j i) : Measure (Ξ i))) ∧
            (∀ x uSample y, y ∈ D (S x uSample) ↔ x + y ∈ D uSample) ∧
            (∀ A : Set (Ξ i), MeasurableSet A → (∀ x, S x ⁻¹' A =ᵐ[(P i (j i) : Measure (Ξ i))] A) →
              (P i (j i) : Measure (Ξ i)) A = 0 ∨ (P i (j i) : Measure (Ξ i)) Aᶜ = 0) ∧
            ∃ (z' : ℝ≥0∞) (w : Space d → ℝ), z' = ENNReal.ofReal (Real.exp ((aidx i (j i):ℝ)^2)) * ENNReal.ofReal ((a i ^ d)⁻¹) ∧
              0 < z' ∧ z' ≠ ∞ ∧ (∀ x, w x = v i (j i) ((a i)⁻¹ • x)) ∧ ContDiff ℝ ∞ w ∧
              HasCompactSupport w ∧ (∀ x, w x ∈ Icc 0 (M i (j i))) ∧ (∀ x y, ‖x‖ = ‖y‖ → w x = w y) ∧
              ∀ t : Set (Space d), MeasurableSet t → Bornology.IsBounded t →
                Resamples (P i (j i) : Measure (Ξ i)) (fun uSample => (coordinateConfig (D uSample)
                  (dilated_finite (ha i).ne' _ (hy i (j i) uSample))).val) t (volume.restrict t) z'
                  (field (fun x y => ENNReal.ofReal (w (x-y))) (fun _ _ => 0))
                  (interaction (fun x y => ENNReal.ofReal (w (x-y))) (fun _ _ => 0)) := by
  obtain ⟨ν,m,W,hν,hleft,hw,sel⟩ := weak_gibbs_selection (Ξ := Ξ) (Λ := Listings d)
    X hx T hp hmeas ht hi h1 h2 hρ hmean
  refine ⟨ν,m,W,hν,hleft,hw,?_⟩
  intro Y P R hy hm U aidx v M hUm hUp hU hE ha hnear hbad hv hvc hvb hvr hD hlo hmeanY
  let z (l k : ℕ) := ENNReal.ofReal (Real.exp ((aidx l k:ℝ)^2))
  let D (l k : ℕ) (uSample : Ξ l) := (coordinateConfig (Y l k uSample) (hy l k uSample)).val
  have hloc (l k : ℕ) : ∀ᵐ uSample ∂(P l k : Measure (Ξ l)), IsLocallyFiniteMeasure (D l k uSample) :=
    ae_of_all _ fun uSample => (coordinateConfig (Y l k uSample) (hy l k uSample)).property
  have h4 (l : ℕ) (K : Set (Space d)) (hk : IsCompact K) : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ k,
      (∫⁻ ξ, (ξ K)^4 ∂(P l k : Measure (Ξ l)).map (D l k)) ≤ C := by
    obtain ⟨b,hb,hpen⟩ := hnear l
    have hn (n : ℕ) (a : Space d) : ∀ x ∈ ball a (b/6), ∀ y ∈ ball a (b/6),
        v l n (x-y) = 10*(aidx l n:ℝ)^2 := by
      intro x hx' y hy'
      apply hpen
      rw [← dist_eq_norm]
      exact (dist_triangle_right x y a).trans (by linarith [mem_ball.mp hx',mem_ball.mp hy'])
    exact dlr_compact_fourth (fun n => (P l n : Measure (Ξ l))) (D l) (hm l) (hloc l)
      (v l) (fun n => (hv l n).continuous) (hvr l) (fun n => (aidx l n:ℝ)^2)
      (fun _ => sq_nonneg _) (show 0 < b/6 by positivity) hn (hD l) K hk
  refine sel Y P R hy hm U z v M hUm hUp hU hE
    (fun _ _ => ENNReal.ofReal_pos.mpr (Real.exp_pos _)) (fun _ _ => ENNReal.ofReal_ne_top)
    hv hvc hvb hvr hD hlo hmeanY h4 ?_
  intro l i hi'
  letI : Nonempty (Fin (m l)) := ⟨⟨0,lt_of_lt_of_le (by decide : 0 < 3) (hw l).1⟩⟩
  refine dlr_supported_subsequence (hw l).2.1 (fun n => (P l (i n) : Measure (Ξ l)))
    (fun n => D l (i n)) (fun n => hm l (i n)) (fun n => hloc l (i n))
    (fun n => aidx l (i n)) ((ha l).comp hi'.tendsto_atTop) (fun n => v l (i n))
    (fun n => (hv l (i n)).continuous) (fun n => hvr l (i n)) (fun n => hbad l (i n))
    (fun n => hD l (i n)) ?_
  intro K hk
  obtain ⟨C,hC,h⟩ := h4 l K hk
  exact ⟨C,hC,fun n => h (i n)⟩

#print axioms repulsive_gibbs_selection
end Paper2.Period
