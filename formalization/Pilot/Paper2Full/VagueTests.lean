import Pilot.Paper2Full.ShotProduct

/-! Vague coordinates of a locally finite measure. Weak convergence against
bounded continuous functions in the product topology implies convergence
of all the exponential tests used below. -/
open MeasureTheory Set Filter Real Paper3.PoissonMarked Paper2.PairProcess Paper2.Rare
open scoped Topology
noncomputable section
namespace Paper2.WindowGNZ
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {Z : Ω → Measure (Space d)}

abbrev PositiveTest (d : ℕ) := {f : Space d → ℝ // Continuous f ∧ HasCompactSupport f ∧ ∀ x, 0 ≤ f x}

def coordinates (ξ : Measure (Space d)) (f : PositiveTest d) : ℝ :=
  (∫⁻ x, ENNReal.ofReal (f.val x) ∂ξ).toReal

theorem coordinates_zero (d : ℕ) : coordinates (0 : Measure (Space d)) = 0 := by
  funext f
  simp [coordinates]

theorem vague_tests {Ξ : ℕ → Type} [∀ n, MeasurableSpace (Ξ n)] (Q : ∀ n, Measure (Ξ n))
    (Y : ∀ n, Ξ n → Measure (Space d))
    (hw : ∀ F : (PositiveTest d → ℝ) → ℝ, Continuous F → (∃ B, ∀ u, |F u| ≤ B) →
      Tendsto (fun n => ∫ y, F (coordinates (Y n y)) ∂Q n) atTop
        (𝓝 (∫ y, F (coordinates (Z y)) ∂P)))
    (f : Space d → ℝ) (hf : Continuous f) (hc : HasCompactSupport f) (hn : ∀ x, 0 ≤ f x)
    (F : ℝ → ℝ) (hF : Continuous F) (hb : ∃ B, ∀ x, 0 ≤ x → |F x| ≤ B) :
    Tendsto (fun n => ∫ y, F (shot (Y n) f y) ∂Q n) atTop (𝓝 (∫ y, F (shot Z f y) ∂P)) := by
  let φ : PositiveTest d := ⟨f,hf,hc,hn⟩
  obtain ⟨B,hB⟩ := hb
  have ht := hw (fun u => F (max (u φ) 0)) (hF.comp ((continuous_apply φ).max continuous_const))
    ⟨B,fun u => hB _ (le_max_right _ _)⟩
  have he (ξ : Measure (Space d)) : max (coordinates ξ φ) 0 = coordinates ξ φ :=
    max_eq_left ENNReal.toReal_nonneg
  simp only [he] at ht
  exact ht

#print axioms coordinates_zero
#print axioms vague_tests
end Paper2.WindowGNZ
end
