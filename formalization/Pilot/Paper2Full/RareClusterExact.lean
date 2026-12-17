import Pilot.Paper2Full.RareClusterTranslation
import Pilot.Paper2Full.RareClusterSymmetry

/-! Realization clause of Paper 2, th:exact. The process witnessing the
factorial moments also witnesses the independence and mixing statements. -/
open MeasureTheory ProbabilityTheory Set Filter Paper3.PoissonMarked Paper2.PairProcess
open scoped ENNReal Classical Topology
noncomputable section
namespace Paper2.Rare.Cox
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 20000
variable {d : ℕ} {k : Space d → ℝ} {ρ α : ℝ}

theorem support_radius (hc : HasCompactSupport k) :
    ∃ r : ℝ, 0 < r ∧ ∀ x, r ≤ ‖x‖ → k x = 0 := by
  obtain ⟨r,hr,hsub⟩ := hc.isBounded.subset_ball_lt 0 (0 : Space d)
  refine ⟨r,hr,?_⟩
  intro x hx
  by_contra h
  have ht : x ∈ tsupport k := subset_closure (show x ∈ Function.support k from h)
  have he := Metric.mem_ball.mp (hsub ht)
  rw [dist_zero_right] at he
  exact (not_le_of_gt he) hx

theorem exact_realization (hd : 0 < d) (hs : Continuous k) (hc : HasCompactSupport k)
    (hn : ∀ x, 0 ≤ k x) (hm : (∫ x, k x) = 1) (hr : 0 < ρ) (ha : 0 < α)
    (hrad : ∀ x y, ‖x‖ = ‖y‖ → k x = k y) :
    ∃ Y : Noise d × Noise d → Measure (Space d),
      IsPair ((law d).prod (law d)) Y ρ (fun x => 1 + α * targetKernel k x) ∧
      (∀ e : Space d ≃ᵢ Space d, ((law d).prod (law d)).map (fun p => (Y p).map e) =
        ((law d).prod (law d)).map Y) ∧
      (∀ a : ℝ, 0 < a → ¬ ∀ᵐ p ∂(law d).prod (law d), ∀ y w : Space d,
        0 < Y p {y} → 0 < Y p {w} → y ≠ w → a ≤ dist y w) ∧
      (∃ r : ℝ, 0 < r ∧ ∀ (ι : Type) (D : ι → Set (Space d)), (∀ i, MeasurableSet (D i)) →
        Pairwise (fun i j => ∀ x ∈ D i, ∀ y ∈ D j, 2*r < dist x y) →
        iIndepFun (fun i p => (Y p).restrict (D i)) ((law d).prod (law d))) ∧
      ∀ (ι : Type) [Fintype ι] (v : ℕ → ι → Space d),
        Pairwise (fun i j => Tendsto (fun n => dist (v n i) (v n j)) atTop atTop) →
        ∀ A : ι → Set (Measure (Space d)), (∀ i, MeasurableSet (A i)) →
        Tendsto (fun n => ((law d).prod (law d)).real (⋂ i, (shiftMeasure (v n i) ∘ Y) ⁻¹' A i))
          atTop (𝓝 (∏ i, (((law d).prod (law d)).map Y).real (A i))) := by
  have hp := parent_pair hd (show 0 ≤ 1/α by positivity)
  have hb : 1/α*(ρ*α) ≤ ρ := by field_simp
  have hq : 1/α*(ρ*α)^2 = ρ^2*α := by field_simp; ring
  obtain ⟨R,hR,he,h⟩ := prescribed hd hp hs hc hn hm hr ha (mul_pos hr ha).le hb hq
  obtain ⟨r,hr',hk⟩ := support_radius hc
  refine ⟨_,h,?_,?_,⟨r,hr',?_⟩,?_⟩
  · intro e
    exact isotropic hd hp hR e (fixed_isometry hd _ e) (field_isometry hs.measurable hrad he e)
  · intro a ha'
    exact no_hard_core h hr (fun x => le_add_of_nonneg_right
      (mul_nonneg ha.le (targetKernel_nonneg hn x))) 0 ha'
  · intro ι D hD hsep
    exact finite_dependence hd hr' hk hR he hD hsep
  · intro ι hι v hdiv A hA
    exact all_orders (r:=r) h.measurable h.stationary
      (fun _ hD hsep => finite_dependence hd hr' hk hR he hD hsep) v hdiv A hA

#print axioms support_radius
#print axioms exact_realization
end Paper2.Rare.Cox
end
