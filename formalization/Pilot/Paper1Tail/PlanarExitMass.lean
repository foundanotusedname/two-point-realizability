import Pilot.Paper1Tail.PlanarSlots
import Pilot.Paper1Tail.PlanarWeights

/-! Differentiate the survival probabilities at adjacent levels. This
counts each bottom representative directly, including shared parents. -/
open MeasureTheory Finset Paper1Phase.FluxReal Paper1Full.Resampling
open scoped ENNReal
noncomputable section
namespace Paper1Tail.Planar
attribute [local instance] Paper1Phase.FluxReal.uniform_prob
variable {P I : Type} (p : ℕ → P) (i : ℕ → I) (s : ℕ → Finset I) (w : ℕ → I → ℝ)

def leaves (c : Fin 4) (j : ℕ) : Set (Pool P) :=
  readLine p c ⁻¹' (survives i s w j \ survives i s w (j+1))

theorem leaves_iff (c : Fin 4) (j : ℕ) (u : Pool P) :
    u ∈ leaves p i s w c j ↔ slot p i s w c u = j ∧ ∃ n, fails i s w n (readLine p c u) := by
  constructor
  · rintro ⟨hp,hn⟩
    have h : fails i s w j (readLine p c u) := by
      intro h'
      apply hn
      intro k hk
      rcases Nat.lt_succ_iff.mp (mem_range.mp hk) |>.eq_or_lt with he|hl
      · subst k; exact h'
      · exact hp _ (mem_range.mpr hl)
    refine ⟨le_antisymm (firstExit_le i s w h) (le_of_not_gt ?_),j,h⟩
    intro hlt
    exact firstExit_spec i s w ⟨j,h⟩ (hp _ (mem_range.mpr hlt))
  · rintro ⟨he,hn⟩
    change firstExit i s w (readLine p c u) = j at he
    refine ⟨exit_subset i s w j (show readLine p c u ∈ {ω | j ≤ firstExit i s w ω} from he.ge),?_⟩
    intro hu
    have h := firstExit_spec i s w hn
    rw [he] at h
    exact h (hu _ (mem_range.mpr (Nat.lt_succ_self _)))

variable [MeasurableSpace I] [MeasurableSingletonClass I]

theorem leaves_meas (c : Fin 4) (j : ℕ) : MeasurableSet (leaves p i s w c j) :=
  (line_law p c).measurable ((survives_meas i s w j).diff (survives_meas i s w (j+1)))

variable [DecidableEq I] (a : ℕ → ℝ) (ha : ∀ k, 0 < a k) (hi : ∀ k, i k ∈ s k)
  (hw : ∀ k, ∀ l ∈ s k, 0 ≤ w k l) (hx : ∀ k, w k (i k) = a k)
  (ht : ∀ k, ∑ l ∈ s k, w k l = a (k+1))
include ha hi hw hx ht

theorem leaves_real (c : Fin 4) (j : ℕ) :
    (poolLaw P).real (leaves p i s w c j) = a 0/a j - a 0/a (j+1) := by
  have h : survives i s w (j+1) ⊆ survives i s w j := fun _ hu _ hk =>
    hu _ (mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp hk)))
  rw [leaves,measureReal_def,(line_law p c).measure_preimage
    ((survives_meas i s w j).diff (survives_meas i s w (j+1))).nullMeasurableSet,
    ← measureReal_def,measureReal_diff h (survives_meas i s w (j+1)),
    survives_law i s w a ha hi hw hx ht,survives_law i s w a ha hi hw hx ht]

theorem leaves_weight (c : Fin 4) (j : ℕ) (hb : 2*a j ≤ a (j+1)) :
    poolLaw P (leaves p i s w c j) * ENNReal.ofReal (exitWeight (a j) (a (j+1))) =
      ENNReal.ofReal (a 0) := by
  have h : a 0/a j - a 0/a (j+1) = a 0 * ((1-a j/a (j+1))*(a j)⁻¹) := by
    have h₀ := ha j
    have h₁ := ha (j+1)
    field_simp
    ring
  have he : (poolLaw P).real (leaves p i s w c j) * exitWeight (a j) (a (j+1)) = a 0 := by
    rw [leaves_real p i s w a ha hi hw hx ht,h]
    linear_combination a 0 * exitWeight_cancel (ha j) hb
  have hh := congrArg ENNReal.ofReal he
  rw [ENNReal.ofReal_mul measureReal_nonneg,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at hh
  exact hh

#print axioms leaves_iff
#print axioms leaves_meas
#print axioms leaves_real
#print axioms leaves_weight
end Paper1Tail.Planar
end
