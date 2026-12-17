import Pilot.Paper2Full.CanonicalObserved
import Pilot.Paper2Full.CanonicalCompensation
import Pilot.Paper2Full.CanonicalMarked

/-! Disintegrating the marked configuration at the observed count. -/
open MeasureTheory Set Paper2.FiniteGNZ Paper2.WindowGNZ Paper3.PoissonMarked Paper2.PairProcess Paper2.Rare
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Canonical
set_option maxHeartbeats 2600000
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : Ω → Measure (Space d)} {ρ α : ℝ} {k : Space d → ℝ} {p q : Space d → ℝ≥0∞}
  {s : Set (Space d)} {N : Ω → ℕ}

def slice (s : Set (Space d)) (p q : Space d → ℝ≥0∞) (η : Measure (Space d)) :
    ℕ → Measure (Measure (Space d))
  | 0 => 0
  | n+1 => deleteSigma (volume.restrict s)
      (field (fun a b => p (a-b)) (fun a b => q (a-b)) η)
      (interaction (fun a b => p (a-b)) (fun a b => q (a-b))) η n

theorem disintegrate_marks (hr : 0 < ρ) (ha : 0 ≤ α) (hs : Continuous k) (hc : HasCompactSupport k)
    (hn : ∀ u, 0 ≤ k u) (hk : (∫ u, k u) = 1)
    (h : IsPair P Z ρ (fun u => 1+α*targetKernel k u))
    (hp : Measurable p) (hq : Measurable q) (hsym : ∀ a, p (-a) = p a)
    (hsymq : ∀ a, q (-a) = q a) (hneg : (∫⁻ u, q u) ≠ ∞)
    (hu : ∀ R : ℝ, 0 < R → ∃ M, Specification P Z p q (cube d R) M)
    (hS : MeasurableSet s) (hN : Specification P Z p q s N)
    {F G : Space d × Measure (Space d) → ℝ≥0∞} (hF : Measurable F) (hG : Measurable G)
    (eG : ∀ a ξ, IsLocallyFiniteMeasure ξ → G (a,ξ + Measure.dirac a) =
      ENNReal.ofReal (Real.exp (deleteEnergy (fun x y => p (x-y)) (fun x y => q (x-y)) a ξ)) * F (a,ξ)) :
    (∫⁻ ω, ∫⁻ a in s, G (a,Z ω) ∂Z ω ∂P) =
      ∫⁻ ω, ∫⁻ a in s, ∫⁻ ξ, F (a,ξ) ∂slice s p q ((Z ω).restrict sᶜ) (N ω) ∂volume ∂P := by
  have hu' : ∀ R : ℝ, 0 < R → ∃ M, CanonicalUpdate P Z p q (cube d R) M := by
    intro R hR
    obtain ⟨M,hM⟩ := hu R hR
    exact ⟨M,hM.update⟩
  have hd := observed_deletion hr ha hs hc hn hk h hp hq hsym hsymq hneg hu' hS hN.update hF
  rw [marked_specification hN hS h.locallyFinite hG]
  apply lintegral_congr_ae
  filter_upwards [hd,h.locallyFinite] with ω hω hl
  haveI : IsLocallyFiniteMeasure (Z ω) := hl
  cases he : N ω with
  | zero => simp [slice]
  | succ n =>
    refine Eq.trans ?_ (hω n he)
    apply lintegral_congr
    intro x
    refine Finset.sum_congr rfl fun i _ => ?_
    let η := (Z ω).restrict sᶜ
    have hh := eG (x i) (fill η (rest i x)) (fill_finite (η:=η) (Measure.isLocallyFiniteMeasure_of_le Measure.restrict_le_self) _)
    rw [fill_rest] at hh
    exact hh

#print axioms disintegrate_marks
end Paper2.Canonical
end
