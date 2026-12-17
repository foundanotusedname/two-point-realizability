import Pilot.Paper1Tail.PlanarFillRows
import Pilot.Paper1Tail.PlanarFillMoments

/-! The site formula at a fixed geometry. The hypotheses concern the
count process only, before the uniform filling marks are sampled. -/
open MeasureTheory Finset Paper1Full.Resampling
noncomputable section
namespace Paper1Tail.PlanarFill
set_option maxHeartbeats 2000000
variable {d : ℕ} {owner : Grid d → Grid d} {cell : Grid d → Finset (Grid d)}
  {H : Grid d → Grid d → ℝ} {φ : ℝ} {x y : Grid d}
  {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {M : Ω → Grid d → ℝ}

def filled (owner : Grid d → Grid d) (cell : Grid d → Finset (Grid d))
    (M : Ω → Grid d → ℝ) (x : Grid d) (ω : Ω) (w : Marks d) : ℝ :=
  value (owner x) (cell (owner x)) (M ω (owner x)) x w

theorem filled_mean (hc : ∀ u b, u ∈ cell b ↔ owner u = b)
    (hm : ∀ a, Measurable (fun ω => M ω a))
    (hf : ∀ a, (cell a).Nonempty → ∀ᵐ ω ∂μ, Feasible (cell a).card (M ω a))
    (hz : ∀ a, (cell a).Nonempty → (∫ ω, M ω a - φ*(cell a).card ∂μ) = 0) (x : Grid d) :
    (∫ ω, ∫ w, filled owner cell M x ω w ∂law d ∂μ) = φ := by
  have hx := (hc x _).mpr rfl
  exact site_mean (owner x) hx (hm _) (hf _ ⟨x,hx⟩) (hz _ ⟨x,hx⟩)

theorem filled_covariance (hc : ∀ u b, u ∈ cell b ↔ owner u = b)
    (hm : ∀ a, Measurable (fun ω => M ω a))
    (hf : ∀ a, (cell a).Nonempty → ∀ᵐ ω ∂μ, Feasible (cell a).card (M ω a))
    (hz : ∀ a, (cell a).Nonempty → (∫ ω, M ω a - φ*(cell a).card ∂μ) = 0)
    (hp : ∀ a b, (cell a).Nonempty → (cell b).Nonempty →
      (∫ ω, (M ω a - φ*(cell a).card) * (M ω b - φ*(cell b).card) ∂μ) = H a b)
    (x y : Grid d) :
    (∫ ω, ∫ w, filled owner cell M x ω w * filled owner cell M y ω w ∂law d ∂μ) - φ^2 =
      entry φ owner cell H x y := by
  have hx := (hc x _).mpr rfl
  have hy := (hc y _).mpr rfl
  have ha : (cell (owner x)).Nonempty := ⟨x,hx⟩
  have hb : (cell (owner y)).Nonempty := ⟨y,hy⟩
  by_cases he : x = y
  · subst y
    simp only [entry,if_true]
    exact site_diagonal (owner x) hx (hm _) (hf _ ha) (hz _ ha)
  by_cases h : owner x = owner y
  · simp only [entry,if_neg he,filled,← h,if_true]
    exact site_same (owner x) hx ((hc y _).mpr h.symm) he (hm _) (hf _ ha) (hz _ ha) (hp _ _ ha ha)
  · simp only [entry,if_neg he,if_neg h]
    exact site_distinct h hx hy (hm _) (hm _) (hf _ ha) (hf _ hb) (hz _ ha) (hz _ hb) (hp _ _ ha hb)

theorem variance_bound {M : Ω → ℝ} {n : ℕ} {R : ℝ} (hm : Measurable M)
    (hf : ∀ᵐ ω ∂μ, |M ω - φ*n| ≤ R) :
    (∫ ω, (M ω - φ*n) * (M ω - φ*n) ∂μ) ≤ R^2 := by
  have h (ω : Ω) (hh : |M ω - φ*n| ≤ R) : (M ω - φ*n) * (M ω - φ*n) ≤ R^2 := by
    rw [← sq,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hh _
  have hi : Integrable (fun ω => (M ω - φ*n) * (M ω - φ*n)) μ := by
    apply (integrable_const (R^2)).mono' ((hm.sub measurable_const).mul (hm.sub measurable_const)).aestronglyMeasurable
    filter_upwards [hf] with ω hh
    rw [Real.norm_of_nonneg (mul_self_nonneg _)]
    exact h ω hh
  simpa [Measure.real] using integral_mono_ae hi (integrable_const (R^2)) (hf.mono h)

theorem same_strict (hc : ∀ u b, u ∈ cell b ↔ owner u = b)
    (he : x ≠ y) (ha : owner x = owner y)
    (hv : H (owner x) (owner x) < (cell (owner x)).card * (φ*(1-φ))) :
    entry φ owner cell H x y < 0 := by
  have hn : (1:ℝ) < (cell (owner x)).card := by
    exact_mod_cast one_lt_card.mpr ⟨x,(hc x _).mpr rfl,y,(hc y _).mpr ha.symm,he⟩
  simp only [entry,if_neg he,if_pos ha]
  exact div_neg_of_neg_of_pos (sub_neg.mpr hv) (mul_pos (zero_lt_one.trans hn) (sub_pos.mpr hn))

theorem off_nonpos (hc : ∀ u b, u ∈ cell b ↔ owner u = b) (he : x ≠ y)
    (hv : H (owner x) (owner x) < (cell (owner x)).card * (φ*(1-φ)))
    (ho : owner x ≠ owner y → H (owner x) (owner y) ≤ 0) : entry φ owner cell H x y ≤ 0 := by
  by_cases ha : owner x = owner y
  · exact (same_strict hc he ha hv).le
  · simp only [entry,if_neg he,if_neg ha]
    exact div_nonpos_of_nonpos_of_nonneg (ho ha) (by positivity)

#print axioms filled_mean
#print axioms filled_covariance
#print axioms variance_bound
#print axioms same_strict
#print axioms off_nonpos
end Paper1Tail.PlanarFill
end
