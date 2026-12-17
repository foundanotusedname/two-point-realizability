import Pilot.Paper1Tail.PlanarBridgeBounded
import Pilot.Paper1Tail.PlanarBridgeLift

/-! Fubini for the original finite-list algorithm on two independent iid
fields. No integrability assumption on the output counts is required. -/
open MeasureTheory Finset Paper1Phase.FluxReal Paper1Full.Resampling
open Paper1Tail.PlanarFill (CountMarks countLaw)
noncomputable section
namespace Paper1Tail.Planar.Bridge
attribute [local instance] Paper1Phase.FluxReal.uniform_prob
variable {I J : Type} [MeasurableSpace J] [Countable J] [MeasurableSingletonClass J]
  (k : ℕ) (d : J) (Λ : ℝ) (L : I → ℕ) (P : I → Finset I)
  (β : I → J → I → ℝ) (b : I → ℝ) (T : I → Finset J) (W : I → J → ℝ)
set_option maxHeartbeats 1400000
local notation "M" => raw k d Λ L P β b T W

omit [MeasurableSpace J] [Countable J] [MeasurableSingletonClass J] in
theorem raw_abs_sub (A : Finset I) (x : ℝ) (u : CountMarks I) :
    |M A u.1 u.2 - x| ≤ envelope k d P β b T A + |x| :=
  (abs_sub _ _).trans (add_le_add (raw_bound k d Λ L P β b T W A u.1 u.2) le_rfl)

theorem raw_integrable (A : Finset I) (x : ℝ) :
    Integrable (fun u : CountMarks I => M A u.1 u.2 - x) (countLaw I) := by
  have hm := raw_meas k d Λ (L:=L) (P:=P) (β:=β) (b:=b) (T:=T) (W:=W) A
  apply (integrable_const (envelope k d P β b T A + |x|)).mono'
    (hm.sub measurable_const).aestronglyMeasurable
  exact ae_of_all _ fun u => by simpa only [Real.norm_eq_abs] using raw_abs_sub k d Λ L P β b T W A x u

theorem raw_integrable_mul (A B : Finset I) (x y : ℝ) :
    Integrable (fun u : CountMarks I => (M A u.1 u.2 - x) * (M B u.1 u.2 - y)) (countLaw I) := by
  have hm := raw_meas k d Λ (L:=L) (P:=P) (β:=β) (b:=b) (T:=T) (W:=W)
  apply (integrable_const ((envelope k d P β b T A + |x|) * (envelope k d P β b T B + |y|))).mono'
    (((hm A).sub measurable_const).mul ((hm B).sub measurable_const)).aestronglyMeasurable
  refine ae_of_all _ fun u => ?_
  simp only [Real.norm_eq_abs,abs_mul]
  have h := raw_abs_sub k d Λ L P β b T W A x u
  exact mul_le_mul h (raw_abs_sub k d Λ L P β b T W B y u) (abs_nonneg _) ((abs_nonneg _).trans h)

theorem raw_joint (A B : Finset I) (x y : ℝ) :
    (∫ u, (M A u.1 u.2 - x) * (M B u.1 u.2 - y) ∂countLaw I) =
      ∫ ω, ∫ u, (M A ω u - x) * (M B ω u - y) ∂iid uniform I ∂iid uniform I :=
  integral_prod _ (raw_integrable_mul k d Λ L P β b T W A B x y)

#print axioms raw_abs_sub
#print axioms raw_integrable
#print axioms raw_integrable_mul
#print axioms raw_joint
end Paper1Tail.Planar.Bridge
end
