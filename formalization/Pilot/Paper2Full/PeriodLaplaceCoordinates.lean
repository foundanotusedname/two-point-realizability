import Pilot.Paper2Full.PeriodLocalTest
import Pilot.Paper2Full.PeriodCoordinates

/-! Countably many positive tests induce the full vague topology. -/
open Set MeasureTheory Filter Topology Paper2.WindowGNZ Paper3.PoissonMarked
noncomputable section
namespace Paper2.Period
set_option maxHeartbeats 3500000
variable {d : ℕ}

theorem signed_from_positive (ξ : LocalConfig d) (t : Filter (LocalConfig d))
    (h : ∀ f : Space d → ℝ, Continuous f → HasCompactSupport f → (∀ y, 0 ≤ f y) →
      Tendsto (fun z => localIntegral z f) t (𝓝 (localIntegral ξ f))) : t ≤ 𝓝 ξ := by
  have he : Topology.IsInducing (signedCoordinates (d := d)) := ⟨rfl⟩
  rw [he.nhds_eq_comap]
  apply tendsto_iff_comap.mp
  apply tendsto_pi_nhds.mpr
  intro f
  let p (x : Space d) := max (f.val x) 0
  let q (x : Space d) := max (-f.val x) 0
  have hp : Continuous p := f.property.1.max continuous_const
  have hq : Continuous q := f.property.1.neg.max continuous_const
  have sp : HasCompactSupport p := by
    apply f.property.2.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    apply subset_tsupport f.val
    intro hz
    exact hx (by simp [p,hz])
  have sq : HasCompactSupport q := by
    apply f.property.2.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    apply subset_tsupport f.val
    intro hz
    exact hx (by simp [q,hz])
  have hd (z : LocalConfig d) : signedCoordinates z f = localIntegral z p - localIntegral z q := by
    unfold signedCoordinates localIntegral
    rw [← integral_sub (local_test_integrable z hp sp) (local_test_integrable z hq sq)]
    apply integral_congr_ae
    filter_upwards with a
    unfold p q
    rcases le_total 0 (f.val a) with ha | ha
    · rw [max_eq_left ha,max_eq_right (neg_nonpos.mpr ha),sub_zero]
    · rw [max_eq_right ha,max_eq_left (neg_nonneg.mpr ha),zero_sub,neg_neg]
  simpa only [hd] using (h p hp sp (fun _ => le_max_right _ _)).sub
    (h q hq sq (fun _ => le_max_right _ _))

theorem local_integral_difference (f g H : Space d → ℝ) (hf : Continuous f)
    (sf : HasCompactSupport f) (hg : Continuous g) (sg : HasCompactSupport g)
    (hh : Continuous H) (sh : HasCompactSupport H) (δ : ℝ) (_ : 0 < δ)
    (h : ∀ y, |f y - g y| ≤ H y * δ) (ξ : LocalConfig d) :
    |localIntegral ξ f - localIntegral ξ g| ≤ localIntegral ξ H * δ := by
  unfold localIntegral
  rw [← integral_sub (local_test_integrable ξ hf sf) (local_test_integrable ξ hg sg),
    ← Real.norm_eq_abs,← integral_mul_const]
  apply norm_integral_le_of_norm_le ((local_test_integrable ξ hh sh).mul_const δ)
  filter_upwards with y
  rw [Real.norm_eq_abs]
  exact h y

theorem laplace_inducing (d : ℕ) :
    ∃ (F : CoordinateIndex → Space d → ℝ) (e : LocalConfig d → CompactCube CoordinateIndex),
      (∀ i, Continuous (F i) ∧ HasCompactSupport (F i) ∧ ∀ y, 0 ≤ F i y) ∧
      (∀ x i, (e x i).val = Real.exp (-localIntegral x (F i))) ∧ Topology.IsInducing e := by
  have he : Continuous (signedCoordinates (d := d)) := continuous_induced_dom
  exact inducing_coordinates (localIntegral (d := d))
    (fun f hf hs _ => (continuous_apply (⟨f,hf,hs⟩ : SignedTest d)).comp he)
    (fun f _ _ hn ξ => integral_nonneg hn) signed_from_positive local_integral_difference

#print axioms signed_from_positive
#print axioms local_integral_difference
#print axioms laplace_inducing
end Paper2.Period
