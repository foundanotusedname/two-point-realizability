import Pilot.Paper1Closure.TicketMoments

/-! The uncentered form of the cross-piece moment for independent fillings.
All integrability claims follow from bounded tickets on the entire sample space. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1.Boxes Paper1.Boxes.OldGroups
open Paper1.Closure.Flow
noncomputable section
namespace Paper1.Closure.FlowInput
variable {d : ℕ} {φ : ℝ} {A B : Finset (Grid d)}
local instance : IsProbabilityMeasure Paper1Phase.FluxReal.uniform := Paper1Phase.FluxReal.uniform_prob

theorem share_bound (φ : ℝ) (A : Finset (Grid d)) (p : Grid d → Mark) :
    |share φ A p| ≤ 1 := by
  unfold share
  rw [abs_of_nonneg (by positivity)]
  by_cases ha : A.card = 0
  · simp [ha]
  apply (div_le_iff₀ (by positivity : (0:ℝ) < A.card)).mpr
  rw [one_mul]
  exact_mod_cast (Nat.le_of_lt_succ (ticket φ A p).isLt)

theorem share_meas (φ : ℝ) (A : Finset (Grid d)) (w : Grid d → Bool) :
    Measurable (fun U => share φ A (Layers.join (w,U))) := by
  let f (k : ℕ) := (↑(min k A.card):ℝ) / A.card
  exact (measurable_of_countable f).comp (flux_meas (axis d 0) (axis d 1) φ w A).nat_floor

theorem uncenter {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hb : ∀ z, |f z| ≤ 1) (hc : ∀ z, |g z| ≤ 1)
    (hm : (∫ z, f z ∂μ) = φ) (hn : (∫ z, g z ∂μ) = φ) :
    (∫ z, f z*g z ∂μ) - φ^2 = ∫ z, (f z-φ) * (g z-φ) ∂μ := by
  have h1 : Integrable f μ := (integrable_const (1:ℝ)).mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hb z)
  have h2 : Integrable g μ := (integrable_const (1:ℝ)).mono' hg.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hc z)
  have h3 : Integrable (fun z => f z*g z) μ := by
    apply (integrable_const (1:ℝ)).mono' (hf.mul hg).aestronglyMeasurable
    refine Filter.Eventually.of_forall fun z => ?_
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_one₀ (hb z) (abs_nonneg _) (hc z)
  have he (z) : (f z-φ)*(g z-φ) = (f z*g z - f z*φ) - (g z*φ - φ^2) := by ring
  simp_rw [he]
  have hl : Integrable (fun z => f z*g z - f z*φ) μ := h3.sub (h1.mul_const φ)
  have hr : Integrable (fun z => g z*φ - φ^2) μ := (h2.mul_const φ).sub (integrable_const _)
  rw [integral_sub hl hr,
    integral_sub h3 (h1.mul_const φ),integral_sub (h2.mul_const φ) (integrable_const _),
    integral_mul_const,integral_mul_const,hm,hn]
  rw [show (∫ _z : Ω, φ^2 ∂μ) = φ^2 by simp]
  ring

theorem share_raw (hd : 2 ≤ d) (ha : feasible φ A) (hb : feasible φ B)
    (hna : A.Nonempty) (hnb : B.Nonempty) (hab : Disjoint A B) :
    ∀ᵐ w ∂Arrow.law d,
      (∫ U, share φ A (Layers.join (w,U)) * share φ B (Layers.join (w,U))
        ∂iid Paper1Phase.FluxReal.uniform (Grid d)) - φ^2 =
        -((between (axis d 0) (axis d 1) A B).card:ℝ)/(12*A.card*B.card) := by
  filter_upwards [share_mean hd ha hna,share_mean hd hb hnb,share_cross hd ha hb hna hnb hab]
    with w h1 h2 h3
  exact (uncenter (share_meas φ A w) (share_meas φ B w)
    (fun _ => share_bound _ _ _) (fun _ => share_bound _ _ _) h1 h2).trans h3

#print axioms share_bound
#print axioms share_meas
#print axioms uncenter
#print axioms share_raw
end Paper1.Closure.FlowInput
end
