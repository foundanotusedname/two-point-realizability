import Pilot.Paper1Closure.InsideRow

/-! Uniform support radius for an arbitrary partition of bounded diameter. -/
open Finset Paper1Full.Resampling Paper1.Boxes.OldGroups
noncomputable section
namespace Paper1.Closure.Flow
variable {d r : ℕ} {P : Grid d → Finset (Grid d)} {x y : Grid d}

theorem weight_endpoint {u v : Grid d} {A : Finset (Grid d)} {e : Edge d}
    (he : e ∈ edges u v A) : e.1 ∈ A ∨ target u v e ∈ A := by
  obtain ⟨a,ha,he⟩ := mem_biUnion.mp he
  simp only [mem_insert,mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl <;> simp [target,direction,ha]

theorem adjacent_radius (e : Edge d) (i : Fin d) :
    -1 ≤ target (axis d 0) (axis d 1) e i - e.1 i ∧
    target (axis d 0) (axis d 1) e i - e.1 i ≤ 1 := by
  rcases e with ⟨z,b⟩
  cases b <;> simp [target,direction,axis] <;> split <;> omega

theorem touched_radius (hP : ∀ x y, y ∈ P x → y-x ∈ box d (2*r))
    {z : Grid d} (hz : z ∈ touched (axis d 0) (axis d 1) (P x)) :
    z-x ∈ box d (2*r+1) := by
  obtain ⟨e,he,hz⟩ := mem_biUnion.mp hz
  simp only [mem_insert,mem_singleton] at hz
  rw [box_mem]
  intro i
  have hh := adjacent_radius e i
  have hp (a) (ha : a ∈ P x) := (box_mem _).mp (hP x a ha) i
  rcases weight_endpoint he with ha | ha
  · have ht := hp _ ha
    rcases hz with rfl | rfl <;> simp only [Pi.sub_apply] at ht ⊢ <;> omega
  · have ht := hp _ ha
    rcases hz with rfl | rfl <;> simp only [Pi.sub_apply] at ht ⊢ <;> omega

theorem outside_range (hP : ∀ x, x ∈ P x) (hs : ∀ x y, y ∈ P x → P y = P x)
    (hr : ∀ x y, y ∈ P x → y-x ∈ box d (2*r)) (hfar : y-x ∉ box d (4*r+1)) :
    outside (axis d 0) (axis d 1) P x y = 0 := by
  apply remote_zero hs
  intro h
  obtain ⟨z,hz,he⟩ := mem_image.mp h
  have hy : y ∈ P z := he.symm ▸ hP y
  apply hfar
  rw [box_mem]
  intro i
  have h1 := (box_mem _).mp (touched_radius hr hz) i
  have h2 := (box_mem _).mp (hr z y hy) i
  simp only [Pi.sub_apply] at h1 h2 ⊢
  omega

theorem uniform_range (φ : ℝ) (hP : ∀ x, x ∈ P x) (hs : ∀ x y, y ∈ P x → P y = P x)
    (hr : ∀ x y, y ∈ P x → y-x ∈ box d (2*r)) (hfar : y-x ∉ box d (4*r+1)) :
    uniformRow (axis d 0) (axis d 1) φ P x y = 0 := by
  have hy : y ∉ P x := by
    intro h
    apply hfar
    rw [box_mem]
    intro i
    have := (box_mem _).mp (hr x y h) i
    omega
  rw [uniformRow,inside,if_neg hy,outside_range hP hs hr hfar,add_zero]

#print axioms weight_endpoint
#print axioms adjacent_radius
#print axioms touched_radius
#print axioms outside_range
#print axioms uniform_range
end Paper1.Closure.Flow
end
