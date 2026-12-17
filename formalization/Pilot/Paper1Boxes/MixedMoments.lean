import Pilot.Paper1Boxes.MixedRule

/-! Pair moments conditional on the geometric field. A pair crossing between
layers contributes exactly the product of its two means. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1Full.Conservation
open Paper1.Boxes.Reference Paper1.Boxes.RandomFilling
open scoped Classical
noncomputable section
namespace Paper1.Boxes.Mixed
set_option maxHeartbeats 1800000
variable {d k l : ℕ} {A W S V T : Type} [MeasurableSpace A]
  [Fintype W] [Fintype V] [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]
  [MeasurableSpace (Finset S)] [MeasurableSingletonClass (Finset S)]
  [MeasurableSpace (Finset T)] [MeasurableSingletonClass (Finset T)]
  {μ : Measure A} [IsProbabilityMeasure μ]
  {B : (Grid d → A) → Option (W × S)} {E : (Grid d → A) → Option (V × T)}
  {a : W → S → Disp d} {b : V → T → Disp d}
  {φ : ℝ} {P : Finset S → ℝ} {Q : Finset T → ℝ}

def score (f : W → S → ℝ) : Option (W × S) → ℝ
  | none => 0
  | some (w,i) => f w i

omit [Fintype W] [Fintype V] in
theorem first (a : W → S → Disp d) (b : V → T → Disp d) (r : S) (s : T)
    (hp : Legal k φ P) (hq : Legal l φ Q) (u : Option (W × S)) (v : Option (V × T))
    (hc : v ≠ none ↔ u = none) :
    (∫ x, ∫ y, value a b r s u v x y ∂iid (law hq) (Grid d) ∂iid (law hp) (Grid d)) = φ := by
  rcases u with (_|⟨w,i⟩)
  · rcases v with (_|⟨v,j⟩)
    · exact (hc.mpr rfl rfl).elim
    · simp only [value_right,one_site,integral_const,measureReal_univ_eq_one,one_smul]
  · simp only [value_left,integral_const,measureReal_univ_eq_one,one_smul,one_site]

theorem second (r : S) (s : T) (h : Disp d) (hp : Legal k φ P) (hq : Legal l φ Q)
    (hr : Reroot B a shift (iid μ (Grid d))) (ht : Reroot E b shift (iid μ (Grid d)))
    (hc : ∀ᵐ z ∂iid μ (Grid d), E z ≠ none ↔ B z = none) :
    ∀ᵐ z ∂iid μ (Grid d),
      (∫ x, ∫ y, value a b r s (B z) (E z) x y *
        value a b r s (B (shift h z)) (E (shift h z)) (shift h x) (shift h y)
        ∂iid (law hq) (Grid d) ∂iid (law hp) (Grid d)) - φ^2 =
          score (moment a P φ h) (B z) + score (moment b Q φ h) (E z) := by
  have hm : MeasurePreserving (shift h) (iid μ (Grid d)) (iid μ (Grid d)) :=
    ⟨shift_meas _,injective_law μ _ (fun _ _ e => add_left_cancel e)⟩
  have hs (u : Grid d) (z : Grid d → A) : shift u (shift h z) = shift (h+u) z := by
    funext i
    simp [shift,add_assoc]
  filter_upwards [hc,hm.quasiMeasurePreserving.ae hc,
    ae_all_iff.mpr (fun w => ae_all_iff.mpr (fun u => ae_all_iff.mpr (fun i =>
      ae_all_iff.mpr (fun j => pair_at r h w u i j hr hm hs hp)))),
    ae_all_iff.mpr (fun w => ae_all_iff.mpr (fun u => ae_all_iff.mpr (fun i =>
      ae_all_iff.mpr (fun j => pair_at s h w u i j ht hm hs hq)))),
    ae_all_iff.mpr (fun w => ae_all_iff.mpr (fun i => absent_at h w i hr P φ)),
    ae_all_iff.mpr (fun w => ae_all_iff.mpr (fun i => absent_at h w i ht Q φ))]
    with z h0 hh hBB hEE hBE hEB
  change E (shift h z) ≠ none ↔ B (shift h z) = none at hh
  have hz : E z = none ↔ B z ≠ none := by simp [← h0]
  have hz' : E (shift h z) = none ↔ B (shift h z) ≠ none := by simp [← hh]
  rcases hb : B z with (_|⟨w,i⟩)
  · rcases he : E z with (_|⟨v,j⟩)
    · exact (h0.mpr hb he).elim
    rcases hb' : B (shift h z) with (_|⟨u,l'⟩)
    · rcases he' : E (shift h z) with (_|⟨w',i'⟩)
      · exact (hh.mpr hb' he').elim
      simp only [value_right,score,integral_const,measureReal_univ_eq_one,one_smul,zero_add]
      exact hEE v w' j i' he he'
    · have hn := hz'.mpr (by simp [hb'])
      simp only [value_right,value_left,score,hEB v j he hn,zero_add,shift,
        integral_mul_const,integral_const_mul,one_site]
      ring
  · have hn := hz.mpr (by simp [hb])
    rw [hn]
    rcases hb' : B (shift h z) with (_|⟨u,j⟩)
    · rcases he' : E (shift h z) with (_|⟨v,l'⟩)
      · exact (hh.mpr hb' he').elim
      simp only [value_left,value_right,score,hBE w i hb hb',add_zero,shift,
        integral_const_mul,integral_mul_const,one_site]
      ring
    · simp only [value_left,score,integral_const,measureReal_univ_eq_one,one_smul,add_zero]
      exact hBB w u i j hb hb'

#print axioms score
#print axioms first
#print axioms second
end Paper1.Boxes.Mixed
end
