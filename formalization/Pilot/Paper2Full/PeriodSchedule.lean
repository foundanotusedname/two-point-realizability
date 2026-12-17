import Pilot.Paper2Full.PeriodSeries

/-!
# Simultaneous approximation for an arbitrary countable list

A distinguished test controls intensity. The remaining indices may use a
sum type so that different orders can be sampled together.
-/

open MeasureTheory Filter Topology Set
noncomputable section
namespace Paper2.Period

set_option maxHeartbeats 2400000
variable {d Ω ι : Type} [Fintype d] [DecidableEq d] [Nonempty d] [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [Encodable ι]

theorem scheduled_templates {n : ι → ℕ}
    (X : Ω → Set (d → ℝ))
    (hx : ∀ x, ∀ C : Set (d → ℝ), IsCompact C → (X x ∩ C).Finite)
    (T : (d → ℝ) → Ω → Ω) (hp : ∀ v, MeasurePreserving (T v) μ μ)
    (hmeas : Measurable T.uncurry)
    (ht : ∀ v x y, y ∈ X (T v x) ↔ (fun i => v i + y i) ∈ X x)
    (hm : ∀ r, 0 < r → Measurable (massAt X hx r))
    (hi : ∀ r, 0 < r → Integrable (fun x => massAt X hx r x ^ 2) μ)
    (f : ∀ i, (Fin (n i) → d → ℝ) → ℝ) (g : ι → ℝ → ℝ)
    (hn : ∀ i, n i ≤ 2) (hf : ∀ i, Continuous (f i)) (hfc : ∀ i, HasCompactSupport (f i))
    (hg : ∀ i, g i = id ∨ ((∀ y, 0 ≤ f i y) ∧ g i = fun t => Real.exp (-t)))
    (hobs : ∀ i, Measurable (fun x => g i (observable (f i) (X x))))
    (i : ι) (j : Fin (n i)) (he : n i = 1)
    {φ : (d → ℝ) → ℝ} (hc : Continuous φ) (hφs : HasCompactSupport φ)
    (hu : (∫ x, φ x ∂volume) = 1) (hφ : ∀ y, f i y = φ (y j)) (hid : g i = id)
    (hpos : 0 < ∫ x, g i (observable (f i) (X x)) ∂μ) :
    ∃ (m : ℕ → ℕ) (W : ∀ l, Matrix d (d ⊕ Fin (m l)) ℝ),
      (∀ l, 3 ≤ m l ∧ generic (W l) ∧ IsUnit (basis (W l)).det) ∧
      ∀ q, Tendsto (fun l => average (f q) (g q) (W l)) atTop
        (𝓝 (∫ x, g q (observable (f q) (X x)) ∂μ)) := by
  let a : ℕ → ι := fun l => Nat.casesOn l i (fun l => (Encodable.decode l : Option ι).getD i)
  have ha (q : ι) : a (Encodable.encode q + 1) = q := by
    change (Encodable.decode (Encodable.encode q) : Option ι).getD i = q
    simp
  obtain ⟨m,W,hw,hl⟩ := series_templates (n := fun l => n (a l)) X hx T hp hmeas ht hm hi
    (fun l => f (a l)) (fun l => g (a l)) (fun l => hn (a l)) (fun l => hf (a l))
    (fun l => hfc (a l)) (fun l => hg (a l)) (fun l => hobs (a l))
    j he hc hφs hu hφ hid hpos
  refine ⟨m,W,hw,fun q => ?_⟩
  rw [← ha q]
  exact hl (Encodable.encode q + 1)

#print axioms scheduled_templates

end Paper2.Period
