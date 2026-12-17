import Pilot.Paper1Boxes.Reference
import Pilot.Paper1Boxes.RandomFilling
import Pilot.Paper1Full.Conservation

/-! Conditional mean and pair moment of a single independently filled layer. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1Full.Conservation
open Paper1.Boxes.RandomFilling
open scoped Classical
noncomputable section
namespace Paper1.Boxes.Reference
variable {d k : ℕ} {Ω W S : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  [Fintype S] [DecidableEq S] [Fintype W]
  [MeasurableSpace (Finset S)] [MeasurableSingletonClass (Finset S)]
  {B : Ω → Option (W × S)} {τ : Disp d → Ω → Ω} {a : W → S → Disp d}
  {φ : ℝ} {p : Finset S → ℝ}

def moment (a : W → S → Disp d) (p : Finset S → ℝ) (φ : ℝ) (h : Disp d) (w : W) (i : S) :=
  ∑ l, if a w l - a w i = h then avg p (fun X => occ i X * occ l X) - φ^2 else 0

omit [Fintype W] in
theorem pair_at (r : S) (h : Disp d) (w u : W) (i j : S) (hr : Reroot B a τ μ)
    (hp : MeasurePreserving (τ h) μ μ) (hs : ∀ z x, τ z (τ h x) = τ (h+z) x)
    (ha : Legal k φ p) :
    ∀ᵐ x ∂μ, B x = some (w,i) → B (τ h x) = some (u,j) →
      (∫ t, occ i (t (anchor a r w i)) * occ j (t (h + anchor a r u j))
        ∂iid (law ha) (Grid d)) - φ^2 = moment a p φ h w i := by
  filter_upwards [same_iff r h w u i j hr hp hs,
    determine h w i hr (fun l => avg p (fun X => occ i X * occ l X) - φ^2)] with x hx ht
  intro hi hj
  rw [two_sites, hx hi hj, moment, ht hi]
  simp only [hj, Option.some.injEq, Prod.mk.injEq]
  rw [sum_eq_single j]
  · by_cases e : w = u
    · subst u; simp
    · simp [e,Ne.symm e]
  · intro l _ hlj
    simp [Ne.symm hlj]
  · simp

omit [Fintype W] [MeasurableSpace (Finset S)] [MeasurableSingletonClass (Finset S)] in
theorem absent_at (h : Disp d) (w : W) (i : S) (hr : Reroot B a τ μ)
    (p : Finset S → ℝ) (φ : ℝ) :
    ∀ᵐ x ∂μ, B x = some (w,i) → B (τ h x) = none → moment a p φ h w i = 0 := by
  filter_upwards [determine h w i hr (fun l => avg p (fun X => occ i X * occ l X) - φ^2)] with x ht
  intro hi hj
  rw [moment,ht hi]
  simp [hj]

#print axioms moment
#print axioms pair_at
#print axioms absent_at
end Paper1.Boxes.Reference
end
