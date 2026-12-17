import Pilot.Paper1Tail.PivotalBudget
import Pilot.Paper1Tail.PivotalStage
import Pilot.Paper1Full.CellVariance

/-! At fixed marks and previous loads the independent tapes give a product
law across anchors. No invariance of the previous loads is needed here. -/
open MeasureTheory ProbabilityTheory Finset Paper1Full.Resampling Paper1Full.AnchorDensity
open Paper1Full.CellVariance Paper1Phase.FluxReal
noncomputable section
namespace Paper1Tail.Pivotal
attribute [local instance] Paper1Phase.FluxReal.uniform_prob
variable {d l : ℕ}

abbrev tapes (d l : ℕ) := iid (tape (Fintype.card (cube d l))) (Grid d)

theorem independent_integral {I A : Type} [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
    {i j : I} (hij : i ≠ j) {F G : A → ℝ} (hF : Measurable F) (hG : Measurable G) :
    (∫ ω, F (ω i) * G (ω j) ∂iid μ I) = (∫ x, F x ∂μ) * ∫ x, G x ∂μ := by
  have he := (indepFun_iff_map_prod_eq_prod_map_map (μ:=iid μ I)
    (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable).mp
    ((independent_labels μ I).indepFun hij)
  rw [eval_law,eval_law] at he
  have hm : Measurable (fun p : A × A => F p.1 * G p.2) :=
    (hF.comp measurable_fst).mul (hG.comp measurable_snd)
  have hh := integral_map (μ:=iid μ I) ((measurable_pi_apply i).prodMk (measurable_pi_apply j)).aemeasurable
    hm.aestronglyMeasurable
  rw [he] at hh
  exact hh.symm.trans (integral_prod_mul F G)

theorem stage_mean (hl : 0 < l) (w : Grid d → ℝ) {y : Grid d → ℝ}
    (hy : ∀ a, 0 ≤ y a ∧ y a ≤ 1) (a : Grid d) :
    (∫ t, stage hl w y t a ∂tapes d l) = y a := by
  unfold stage
  exact (coordinate_integral _ _ (coordinate_measurable _ _ _) _).trans
    ((run_mean (padded_range hl w hy _) _ _).trans (padded_read hl w y a))

theorem cross_mean (hl : 0 < l) (w : Grid d → ℝ) {y : Grid d → ℝ}
    (hy : ∀ a, 0 ≤ y a ∧ y a ≤ 1) {a b : Grid d} (hne : anchor hl a w ≠ anchor hl b w) :
    (∫ t, stage hl w y t a * stage hl w y t b ∂tapes d l) = y a * y b := by
  let n := Fintype.card (cube d l)
  have hm (x : Grid d) := coordinate_measurable n (padded hl w y (anchor hl x w)) (offset hl w x)
  refine (independent_integral (tape n) hne (hm a) (hm b)).trans ?_
  rw [run_mean (padded_range hl w hy _),run_mean (padded_range hl w hy _),padded_read,padded_read]

theorem same_mean (hl : 0 < l) (w y : Grid d → ℝ) {a b : Grid d}
    (he : anchor hl a w = anchor hl b w) :
    y a * y b - (∫ t, stage hl w y t a * stage hl w y t b ∂tapes d l) =
      loss (Fintype.card (cube d l)) (padded hl w y (anchor hl a w)) (offset hl w a) (offset hl w b) := by
  let n := Fintype.card (cube d l)
  let z := anchor hl a w
  have hm (x : Grid d) := coordinate_measurable n (padded hl w y z) (offset hl w x)
  have hb : padded hl w y (anchor hl a w) (offset hl w b) = y b := by rw [he,padded_read]
  unfold loss
  rw [hb,padded_read]
  congr 1
  unfold stage
  simp_rw [← he]
  exact coordinate_integral (tape n) _ ((hm a).mul (hm b)) z

theorem stage_product (hl : 0 < l) (w : Grid d → ℝ) {y : Grid d → ℝ}
    (hy : ∀ a, 0 ≤ y a ∧ y a ≤ 1) {a b : Grid d} (hne : a ≠ b) :
    (∫ t, stage hl w y t a * stage hl w y t b ∂tapes d l) ≤ y a * y b := by
  by_cases he : anchor hl a w = anchor hl b w
  · apply sub_nonneg.mp
    rw [same_mean hl w y he]
    apply loss_nonneg (padded_range hl w hy _)
    intro h
    have hx := congrArg Subtype.val h
    change a-anchor hl a w = b-anchor hl b w at hx
    rw [he,sub_eq_add_neg,sub_eq_add_neg] at hx
    exact hne (add_right_cancel hx)
  · exact (cross_mean hl w hy he).le

#print axioms independent_integral
#print axioms stage_mean
#print axioms cross_mean
#print axioms same_mean
#print axioms stage_product
end Paper1Tail.Pivotal
end
