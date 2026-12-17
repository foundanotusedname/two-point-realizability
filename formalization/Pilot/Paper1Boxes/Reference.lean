import Pilot.Paper1Boxes.Rooted

/-! A reference must belong to the group. Distinct translated shapes can have
identical lower corners. Taking the first occupied position in each shape
makes coincident references equivalent to being in the same class. -/
open MeasureTheory Finset
open scoped Classical
noncomputable section
namespace Paper1.Boxes.Reference
variable {d : ℕ} {Ω W S : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {B : Ω → Option (W × S)} {τ : Disp d → Ω → Ω} {a : W → S → Disp d}

def anchor (a : W → S → Disp d) (r : S) (w : W) (i : S) := a w r - a w i

theorem same_iff (r : S) (h : Disp d) (w u : W) (i l : S) (hr : Reroot B a τ μ)
    (hp : MeasurePreserving (τ h) μ μ) (hs : ∀ z x, τ z (τ h x) = τ (h+z) x) :
    ∀ᵐ x ∂μ, B x = some (w,i) → B (τ h x) = some (u,l) →
      (anchor a r w i = h + anchor a r u l ↔ w = u ∧ a w l - a w i = h) := by
  filter_upwards [hr w i r,hp.quasiMeasurePreserving.ae (hr u l r)] with x hx hy
  intro hi hl
  constructor
  · intro he
    have h1 := hx.mp hi
    have h2 := hy.mp hl
    change B (τ (anchor a r w i) x) = some (w,r) at h1
    change B (τ (anchor a r u l) (τ h x)) = some (u,r) at h2
    rw [he,← hs,h2] at h1
    have hu : u = w := congrArg Prod.fst (Option.some.inj h1)
    subst u
    refine ⟨rfl,?_⟩
    unfold anchor at he
    exact add_right_cancel (show a w l-a w i+(a w r-a w l) = h+(a w r-a w l) by rw [← he]; abel)
  · rintro ⟨rfl,hdisp⟩
    rw [← hdisp]
    unfold anchor
    abel

theorem determine [Fintype S] (h : Disp d) (w : W) (i : S) (hr : Reroot B a τ μ)
    (F : S → ℝ) :
    ∀ᵐ x ∂μ, B x = some (w,i) →
      (∑ l, if a w l-a w i = h then F l else 0) =
      ∑ l, if a w l-a w i = h ∧ B (τ h x) = some (w,l) then F l else 0 := by
  filter_upwards [ae_all_iff.mpr (fun l => hr w i l)] with x hx
  intro hb
  apply sum_congr rfl
  intro l _
  by_cases he : a w l-a w i = h
  · have hl := (hx l).mp hb
    rw [he] at hl
    simp [he,hl]
  · simp [he]

#print axioms anchor
#print axioms same_iff
#print axioms determine
end Paper1.Boxes.Reference
end
