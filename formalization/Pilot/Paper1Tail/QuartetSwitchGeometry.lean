import Pilot.Paper1Tail.PivotalStream

/-! Two common candidates, one for each horizontal edge. The first-scale
windows have the convention x - Q₂. The candidates are outside all windows
of the opposite pair even when the separation has transverse length one. -/
open Finset Paper1Full.Resampling Paper1Full.AnchorDensity
open Paper1Tail.Pivotal (scale)
noncomputable section
namespace Paper1Tail.QuartetSwitch
variable {d : ℕ}

def unitVec (i : Fin d) : Grid d := fun j => if j = i then 1 else 0

theorem unit_ne (i : Fin d) : unitVec i ≠ 0 := by
  intro he
  have h := congrFun he i
  simp [unitVec] at h

def farCorner (i : Fin d) (h : Grid d) : Grid d :=
  fun j => if j ≠ i ∧ 0 < h j then -1 else 0

theorem shared (i : Fin d) (h x : Grid d) :
    x - (x+farCorner i h) ∈ cube d (scale 0) ∧
    x+unitVec i - (x+farCorner i h) ∈ cube d (scale 0) := by
  constructor <;> apply (cube_mem _ _).mpr <;> intro j <;>
    by_cases hj : j = i <;> by_cases hj' : 0 < h j <;>
      norm_num [Pi.sub_apply,Pi.add_apply,farCorner,unitVec,hj,hj',scale]

theorem horizontal (i : Fin d) (h z : Grid d) (hz : z = 0 ∨ z = unitVec i)
    (hm : h+z-farCorner i h ∈ cube d (scale 0)) :
    h = 0 ∨ h = unitVec i ∨ h = -unitVec i := by
  have hf (j : Fin d) (hj : j ≠ i) : h j = 0 := by
    have h₁ := (cube_mem _ _).mp hm j
    have h₂ : z j = 0 := by rcases hz with rfl|rfl <;> simp [unitVec,hj]
    norm_num [farCorner,hj,h₂,scale] at h₁
    split at h₁ <;> omega
  have h₁ := (cube_mem _ _).mp hm i
  have h₂ : z i = 0 ∨ z i = 1 := by rcases hz with rfl|rfl <;> simp [unitVec]
  norm_num [farCorner,scale] at h₁
  have h₃ : h i = 0 ∨ h i = 1 ∨ h i = -1 := by omega
  rcases h₃ with h₃|h₃|h₃
  · left; ext j; by_cases hj : j = i
    · simp [hj,h₃]
    · simp [hf j hj]
  · right; left; ext j; by_cases hj : j = i
    · simp [hj,h₃,unitVec]
    · simp [hf j hj,unitVec,hj]
  · right; right; ext j; by_cases hj : j = i
    · simp [hj,h₃,unitVec]
    · simp [hf j hj,unitVec,hj]

theorem separate (i : Fin d) (h : Grid d) (h₀ : h ≠ 0) (h₁ : h ≠ unitVec i)
    (h₂ : h ≠ -unitVec i) :
    ∃ a b : Grid d, a ≠ b ∧
      0-a ∈ cube d (scale 0) ∧ unitVec i-a ∈ cube d (scale 0) ∧
      h-b ∈ cube d (scale 0) ∧ h+unitVec i-b ∈ cube d (scale 0) ∧
      0-b ∉ cube d (scale 0) ∧ unitVec i-b ∉ cube d (scale 0) ∧
      h-a ∉ cube d (scale 0) ∧ h+unitVec i-a ∉ cube d (scale 0) := by
  have hpos (z) (hz : z = 0 ∨ z = unitVec i) : h+z-farCorner i h ∉ cube d (scale 0) := by
    intro hm
    exact (horizontal i h z hz hm).elim h₀ (fun h => h.elim h₁ h₂)
  have hneg (z) (hz : z = 0 ∨ z = unitVec i) : z-(h+farCorner i (-h)) ∉ cube d (scale 0) := by
    rw [show z-(h+farCorner i (-h)) = -h+z-farCorner i (-h) by abel]
    intro hm
    exact (horizontal i (-h) z hz hm).elim (neg_ne_zero.mpr h₀)
      (fun g => g.elim (fun e => h₂ (neg_eq_iff_eq_neg.mp e)) (fun e => h₁ (neg_inj.mp e)))
  have hA := shared i h 0
  simp only [zero_add] at hA
  have hB := shared i (-h) h
  have ha := hpos 0 (.inl rfl)
  rw [add_zero] at ha
  exact ⟨farCorner i h,h+farCorner i (-h),fun e => ha (by rw [e]; exact hB.1),hA.1,hA.2,hB.1,hB.2,
    hneg 0 (.inl rfl),hneg _ (.inr rfl),ha,hpos _ (.inr rfl)⟩

#print axioms unitVec
#print axioms unit_ne
#print axioms farCorner
#print axioms shared
#print axioms horizontal
#print axioms separate
end Paper1Tail.QuartetSwitch
end
