import Pilot.Paper2Full.CanonicalUpdate

/-! The joint equation keeps the exterior configuration and the actual count
as arguments of every test. The update only replaces the interior tuple. -/
open MeasureTheory Set Paper2.FiniteGNZ Paper2.WindowGNZ Paper3.PoissonMarked
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Canonical
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {Z : Ω → Measure (Space d)} {p q : Space d → ℝ≥0∞} {s : Set (Space d)} {N : Ω → ℕ}

def Specification (P : Measure Ω) (Z : Ω → Measure (Space d)) (p q : Space d → ℝ≥0∞)
    (s : Set (Space d)) (N : Ω → ℕ) : Prop :=
  let η := fun ω => (Z ω).restrict sᶜ
  let U := fun ω => field (fun a b => p (a-b)) (fun a b => q (a-b)) (η ω)
  let K := interaction (fun a b => p (a-b)) (fun a b => q (a-b))
  Measurable N ∧ (∀ᵐ ω ∂P, Z ω s = ↑(N ω) ∧ 0 < countZ (volume.restrict s) (U ω) K (N ω) ∧
    countZ (volume.restrict s) (U ω) K (N ω) ≠ ∞) ∧
  ∀ F : Measure (Space d) × ℕ × Measure (Space d) → ℝ≥0∞, Measurable F →
    (∫⁻ ω, F (η ω,N ω,(Z ω).restrict s) ∂P) =
    ∫⁻ ω, ∫⁻ x, F (η ω,N ω,fill 0 x) ∂countLaw (volume.restrict s) (U ω) K (N ω) ∂P

theorem Specification.update (h : Specification P Z p q s N) : CanonicalUpdate P Z p q s N := by
  refine ⟨h.1,h.2.1,?_⟩
  intro F hF
  exact h.2.2 (fun y => F y.2.2) (hF.comp measurable_snd.snd)

theorem Specification.full (h : Specification P Z p q s N) (hs : MeasurableSet s)
    {H : Measure (Space d) → ℕ → Measure (Space d) → ℝ≥0∞}
    (hH : Measurable (fun z : Measure (Space d) × ℕ × Measure (Space d) => H z.1 z.2.1 z.2.2)) :
    (∫⁻ ω, H (Z ω) (N ω) ((Z ω).restrict s) ∂P) =
    ∫⁻ ω, ∫⁻ x, H (fill ((Z ω).restrict sᶜ) x) (N ω) (fill 0 x)
      ∂countLaw (volume.restrict s)
        (field (fun a b => p (a-b)) (fun a b => q (a-b)) ((Z ω).restrict sᶜ))
        (interaction (fun a b => p (a-b)) (fun a b => q (a-b))) (N ω) ∂P := by
  have he := h.2.2 (fun z => H (z.2.2 + z.1) z.2.1 z.2.2)
    (hH.comp ((measurable_snd.snd.add measurable_fst).prodMk measurable_snd))
  have hh (η : Measure (Space d)) (n : ℕ) (x : Fin n → Space d) : fill 0 x + η = fill η x := by
    rw [fill,fill,zero_add,add_comm]
  simpa only [Measure.restrict_add_restrict_compl hs,hh] using he

#print axioms Specification.update
#print axioms Specification.full
end Paper2.Canonical
end
