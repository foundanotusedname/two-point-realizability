import Pilot.Paper3.Line1D

open MeasureTheory
noncomputable section
namespace Paper3.Line

/-- Densities tested against all interval-count moment identities. -/
def admissible : Set ℝ :=
  {ρ | ∃ (Ω : Type) (_m : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
    (Y : Ω → ℝ → ℝ → ℕ), ∀ D : ℝ, 0 ≤ D → StepLaw μ Y ρ D}

theorem empty_process (D : ℝ) :
    StepLaw (Measure.dirac ()) (fun (_ : Unit) (_ _ : ℝ) => (0:ℕ)) 0 D := by
  constructor <;> intros <;> simp [HasMean]

theorem admissible_zero : 0 ∈ admissible := by
  exact ⟨Unit, inferInstance, Measure.dirac (), inferInstance, fun _ _ _ => 0,
    fun D _ => empty_process D⟩

/-- The normalized density on the line is twice the intensity. -/
theorem supremum_line :
    sSup admissible ≤ (1-delta_star)/2 ∧
    (1-delta_star)/2 < 498248833196225 / 10^15 ∧
    sSup ((fun x : ℝ => 2*x) '' admissible) ≤ 1-delta_star ∧
    1-delta_star < 99649766639245 / 10^14 := by
  have hρ {x : ℝ} (hx : x ∈ admissible) : delta_star ≤ 1 - 2*x := by
    obtain ⟨Ω, m, μ, hp, Y, hY⟩ := hx
    letI : MeasurableSpace Ω := m
    letI : IsProbabilityMeasure μ := hp
    exact (rho_strict_upper_1d hY).2.1
  have ht := delta_star_gt
  have hn : admissible.Nonempty := ⟨0,admissible_zero⟩
  refine ⟨csSup_le hn ?_, by linarith, csSup_le (hn.image _) ?_, by linarith⟩
  · intro x hx
    linarith [hρ hx]
  · rintro _ ⟨x,hx,rfl⟩
    change 2*x ≤ 1-delta_star
    linarith [hρ hx]

#print axioms empty_process
#print axioms admissible_zero
#print axioms supremum_line
end Paper3.Line
