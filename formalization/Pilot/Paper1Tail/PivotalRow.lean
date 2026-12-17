import Pilot.Paper1Tail.PivotalLaw
import Pilot.Paper1Tail.PivotalLocal

/-! A box containing the origin cell captures the whole covariance change.
Sites padded by zero contribute nothing even if their actual value is positive. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1Full.AnchorDensity Paper1Phase.FluxReal
noncomputable section
namespace Paper1Tail.Pivotal
attribute [local instance] Paper1Phase.FluxReal.uniform_prob
variable {d l : ℕ}

theorem zero_loss {I : Type} [Fintype I] [DecidableEq I] {x : I → ℝ}
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (n : ℕ) (i j : I) (hj : x j = 0) : loss n x i j = 0 := by
  have h (t : Fin n → ℝ) : run n x t j = 0 :=
    ((run_spec hx n t).2.2.1 j (by simp [fractional,hj])).trans hj
  simp [loss,hj,h]

def gap (hl : 0 < l) (w y : Grid d → ℝ) (b : Grid d) :=
  y 0 * y b - ∫ t, stage hl w y t 0 * stage hl w y t b ∂tapes d l

theorem gap_entry (hl : 0 < l) (w : Grid d → ℝ) {y : Grid d → ℝ}
    (hy : ∀ a, 0 ≤ y a ∧ y a ≤ 1) (i : cube d l) :
    gap hl w y (anchor hl 0 w + i.val) =
      loss (Fintype.card (cube d l)) (padded hl w y (anchor hl 0 w)) (offset hl w 0) i := by
  by_cases he : anchor hl (anchor hl 0 w+i.val) w = anchor hl 0 w
  · have h : offset hl w (anchor hl 0 w+i.val) = i := by
      apply Subtype.ext
      simp only [offset,he,add_sub_cancel_left]
    rw [gap,same_mean hl w y he.symm,h]
  · rw [gap,cross_mean hl w hy (Ne.symm he),sub_self]
    exact (zero_loss (padded_range hl w hy _) _ _ i (by simp [padded,he])).symm

theorem gap_row (hl : 0 < l) (w : Grid d → ℝ) {y : Grid d → ℝ}
    (hy : ∀ a, 0 ≤ y a ∧ y a ≤ 1) (S : Finset (Grid d)) (hs : box d l ⊆ S) :
    ∑ b ∈ S, gap hl w y b = 0 := by
  let e : cube d l → Grid d := fun i => anchor hl 0 w + i.val
  have he : Function.Injective e := fun _ _ h => Subtype.ext (add_left_cancel h)
  have hsub : univ.image e ⊆ S := by
    intro b hb
    obtain ⟨i,_,rfl⟩ := mem_image.mp hb
    apply hs
    have h := cube_diff i (offset hl w 0)
    simpa only [e,offset,zero_sub,sub_neg_eq_add,add_comm] using h
  have hsum : ∑ b ∈ univ.image e, gap hl w y b = ∑ b ∈ S, gap hl w y b := by
    refine sum_subset hsub ?_
    intro b _ hb
    have hn : anchor hl 0 w ≠ anchor hl b w := by
      intro h
      apply hb
      refine mem_image.mpr ⟨offset hl w b,mem_univ _,?_⟩
      simp [e,offset,h]
    rw [gap,cross_mean hl w hy hn,sub_self]
  rw [← hsum,sum_image he.injOn]
  exact (sum_congr rfl (fun i _ => gap_entry hl w hy i)).trans
    (loss_row (padded_range hl w hy _) _ _)

theorem stage_row (hl : 0 < l) (w : Grid d → ℝ) {y : Grid d → ℝ}
    (hy : ∀ a, 0 ≤ y a ∧ y a ≤ 1) (S : Finset (Grid d)) (hs : box d l ⊆ S) :
    (∑ b ∈ S, ∫ t, stage hl w y t 0 * stage hl w y t b ∂tapes d l) =
      ∑ b ∈ S, y 0 * y b := by
  have h := gap_row hl w hy S hs
  unfold gap at h
  rw [sum_sub_distrib] at h
  exact (sub_eq_zero.mp h).symm

#print axioms zero_loss
#print axioms gap_entry
#print axioms gap_row
#print axioms stage_row
end Paper1Tail.Pivotal
end
