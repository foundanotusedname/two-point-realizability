import Pilot.Paper2Full.CanonicalBox
import Pilot.Paper2Full.CanonicalClipped
import Pilot.Paper2Full.CanonicalSite

/-! Fixed-count resampling. An interior observable is integrated with the
ordered law at the observed count. No prior on that count is specified. -/
open MeasureTheory Set Paper2.FiniteGNZ Paper2.WindowGNZ Paper3.PoissonMarked Paper2.PairProcess
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Canonical
set_option maxHeartbeats 2100000
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : Ω → Measure (Space d)} {ρ α : ℝ} {k g : Space d → ℝ} {p q : Space d → ℝ≥0∞}
  {s : Set (Space d)} {N : Ω → ℕ}

def CanonicalUpdate (P : Measure Ω) (Z : Ω → Measure (Space d)) (p q : Space d → ℝ≥0∞)
    (s : Set (Space d)) (N : Ω → ℕ) : Prop :=
  let U := fun ω => field (fun a b => p (a-b)) (fun a b => q (a-b)) ((Z ω).restrict sᶜ)
  let K := interaction (fun a b => p (a-b)) (fun a b => q (a-b))
  Measurable N ∧ (∀ᵐ ω ∂P, Z ω s = ↑(N ω) ∧ 0 < countZ (volume.restrict s) (U ω) K (N ω) ∧
    countZ (volume.restrict s) (U ω) K (N ω) ≠ ∞) ∧
  ∀ F : Measure (Space d) → ℝ≥0∞, Measurable F →
    (∫⁻ ω, F ((Z ω).restrict s) ∂P) =
    ∫⁻ ω, ∫⁻ x, F (fill 0 x) ∂countLaw (volume.restrict s) (U ω) K (N ω) ∂P

theorem clipped_of_update (hr : 0 < ρ) (ha : 0 ≤ α) (hs : Continuous k) (hc : HasCompactSupport k)
    (hn : ∀ u, 0 ≤ k u) (hk : (∫ u, k u) = 1)
    (h : IsPair P Z ρ (fun u => 1+α*targetKernel k u)) (hp : Measurable p)
    (hS : MeasurableSet s) (hv : volume s < ∞) (hv0 : 0 < volume s)
    (hu : CanonicalUpdate P Z p q s N) : (∫⁻ u, min (p u) 1) ≠ ∞ := by
  refine clipped_integrable hr ha hs hc hn hk h hp q hS hv hv0 ?_
  filter_upwards [hu.2.1] with ω hω
  intro hne
  obtain ⟨he,hz,_⟩ := hω
  cases heN : N ω with
  | zero =>
    rw [heN,Nat.cast_zero] at he
    exact (hne he).elim
  | succ n =>
    rw [heN] at he hz
    exact ⟨n,he,hz⟩

theorem free_empty_update (d : ℕ) (s : Set (Space d)) :
    CanonicalUpdate (Measure.dirac ()) (fun _ => 0) (fun _ => 0) (fun _ => 0) s (fun _ => 0) := by
  let U : Space d → ℝ≥0∞ := fun _ => 1
  let K : Space d → Space d → ℝ≥0∞ := fun _ _ => 1
  have he : field (fun _ _ : Space d => 0) (fun _ _ : Space d => 0) 0 = U := by
    funext x
    simp [Paper2.WindowGNZ.field,factor,U]
  have he' : interaction (fun _ _ : Space d => 0) (fun _ _ : Space d => 0) = K := by
    funext x y
    simp [interaction,factor,K]
  have hz : countZ (volume.restrict s) U K 0 = 1 := by
    simp [U,K,countZ,free_weight,tuples,Measure.pi_univ]
  unfold CanonicalUpdate
  simp only [Measure.restrict_zero,he,he',hz]
  refine ⟨measurable_const,ae_of_all _ (fun _ => by simp),?_⟩
  intro F _
  haveI : IsProbabilityMeasure (countLaw (volume.restrict s) U K 0) :=
    count_probability (by rw [hz]; exact zero_lt_one) (by rw [hz]; exact ENNReal.one_ne_top)
  simp [fill]

#print axioms clipped_of_update
#print axioms free_empty_update
end Paper2.Canonical
end
