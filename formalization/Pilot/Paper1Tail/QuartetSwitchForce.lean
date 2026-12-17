import Pilot.Paper1Tail.QuartetSwitchCylinder
import Pilot.Paper1Tail.QuartetSwitchGeometry
import Pilot.Paper1Tail.QuartetEdges
import Pilot.Paper1Tail.QuartetRead

/-! Force each desired first-round edge without constraining any later round. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1Full.AnchorDensity
open Paper1Tail.Reserve Paper1Tail.Pairing
open Paper1Tail.Pivotal (scale scale_pos offset)
noncomputable section
namespace Paper1Tail.QuartetSwitch
variable {d : ℕ} {i : Fin d} {D S B : Finset (Grid d)} {p : Grid d → Pick d (scale 0)}
  {ω : Sample d} {x y a : Grid d}
set_option maxHeartbeats 1300000

def checkSites (i : Fin d) (D : Finset (Grid d)) (x : Grid d) :=
  (cube d (scale 0)).image (x-·) ∪ (D.image (x-·) ∪ D.image (fun u => x-u-unitVec i))

theorem free_sites (h : ω ∈ Set.pi (↑S) (markSet i B p)) (hx : checkSites i D x ⊆ S) :
    free D ω x := by
  intro u hu hs
  let z := x-u
  have hm : z ∈ S := hx (mem_union_right _ (mem_union_left _ (mem_image_of_mem _ hu)))
  have hm' : z-unitVec i ∈ S := hx (mem_union_right _ (mem_union_right _ (mem_image_of_mem _ hu)))
  have hh : z-unitVec i ≠ z := by
    intro he
    have hh := congrFun he i
    simp [unitVec] at hh
  have hw : z-unitVec i ∈ window z 3 := by
    rw [window_mem,box_mem]
    intro j
    by_cases hj : j = i <;> simp [unitVec,hj]
  have hlt := hs (z-unitVec i) (mem_erase.mpr ⟨hh,hw⟩)
  have h₁ : band (z i) < seed ω z := (h (i:=z) hm).1.1
  have h₂ : seed ω (z-unitVec i) < band ((z-unitVec i) i+1) := (h (i:=z-unitVec i) hm').1.2
  rw [show (z-unitVec i) i+1 = z i by simp [unitVec]] at h₂
  exact (not_lt_of_ge (h₂.trans h₁).le) hlt

theorem force_anchor (h : ω ∈ Set.pi (↑S) (markSet i B p)) (hx : checkSites i D x ⊆ S)
    (ha : x-a ∈ cube d (scale 0)) (hb : a ∈ B)
    (hu : ∀ z ∈ B, x-z ∈ cube d (scale 0) → z = a) :
    anchor (scale_pos 0) x (ranking ω 0) = a ∧ nominees ω 0 a = p a := by
  let z := anchor (scale_pos 0) x (ranking ω 0)
  have hs (t : Grid d) (ht : x-t ∈ cube d (scale 0)) : t ∈ S :=
    hx (mem_union_left _ (mem_image.mpr ⟨x-t,ht,sub_sub_cancel _ _⟩))
  have hm := displacement_mem (scale_pos 0) x (ranking ω 0)
  refine ⟨hu z ?_ hm,(h (i:=a) (hs a ha)).2.2⟩
  by_contra hn
  have hw (t) (ht : t ∈ S) : ranking ω 0 t ∈ (if t ∈ B then Set.Ioo (0:ℝ) (1/2) else Set.Ioo (1/2) 1) :=
    (h (i:=t) ht).2.1
  have h₁ := hw z (hs z hm)
  have h₂ := hw a (hs a ha)
  rw [if_neg hn] at h₁
  rw [if_pos hb] at h₂
  exact (not_lt_of_ge (anchor_min (scale_pos 0) x a ha (ranking ω 0))) (h₂.2.trans h₁.1)

theorem forced_edge (h : ω ∈ Set.pi (↑S) (markSet i B p))
    (hx : checkSites i D x ⊆ S) (hy : checkSites i D y ⊆ S) (hn : x ≠ y)
    (ha : x-a ∈ cube d (scale 0)) (hb : y-a ∈ cube d (scale 0)) (hc : a ∈ B)
    (hu : ∀ z ∈ B, x-z ∈ cube d (scale 0) ∨ y-z ∈ cube d (scale 0) → z = a)
    (hp : p a = (⟨x-a,ha⟩,⟨y-a,hb⟩)) : nextMate D ω 0 x = y := by
  obtain ⟨ex,et⟩ := force_anchor h hx ha hc (fun z hz ht => hu z hz (.inl ht))
  have ey := (force_anchor h hy hb hc (fun z hz ht => hu z hz (.inr ht))).1
  have ha' := (active_zero D ω x).mpr (free_sites h hx)
  have hb' := (active_zero D ω y).mpr (free_sites h hy)
  refine mate_prescribed (scale_pos 0) (ranking ω 0) (active D ω 0) (nominees ω 0)
    x y (ex.trans ey.symm) ha' hb' hn ?_
  rw [ex,et,hp]
  exact Prod.ext (Subtype.ext (by simp [offset,ex])) (Subtype.ext (by simp [offset,ey]))

#print axioms checkSites
#print axioms free_sites
#print axioms force_anchor
#print axioms forced_edge
end Paper1Tail.QuartetSwitch
end
