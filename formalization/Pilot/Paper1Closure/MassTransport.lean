import Pilot.Paper1Closure.CellRead

/-! Bounded range mass transport on the priority tape. A finite set is
attached equivariantly to each potential center. Its expected size at zero
is the expected number of centers whose attached set contains zero. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1.Boxes.Greedy
open Paper1.Closure.Voronoi
noncomputable section
namespace Paper1.Closure.Tiling
variable {d r : ℕ}

def block (r : ℕ) (F : Grid d → Finset (Grid d) → Finset (Grid d)) (w : Tape d) (c : Grid d) :=
  F c (region r w c)

def bit (x : Grid d) (A : Finset (Grid d)) : ℝ := if x ∈ A then 1 else 0

theorem bit_meas (r : ℕ) (F : Grid d → Finset (Grid d) → Finset (Grid d)) (x c : Grid d) :
    Measurable (fun w : Tape d => bit x (block r F w c)) :=
  region_meas r c (fun A => bit x (F c A))

theorem bit_int (r : ℕ) (F : Grid d → Finset (Grid d) → Finset (Grid d)) (x c : Grid d) :
    Integrable (fun w : Tape d => bit x (block r F w c)) (tapeLaw d) := by
  refine (integrable_const (1:ℝ)).mono' (bit_meas r F x c).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun w => ?_
  unfold bit
  split <;> simp

variable {F : Grid d → Finset (Grid d) → Finset (Grid d)}

theorem count_block (hs : ∀ c A, F c A ⊆ A) (w : Tape d) (r : ℕ) :
    ((block r F w 0).card:ℝ) = ∑ x ∈ box d r, bit x (block r F w 0) := by
  have he : (box d r).filter (fun x => x ∈ block r F w 0) = block r F w 0 := by
    ext x
    rw [mem_filter]
    exact ⟨And.right,fun h => ⟨by simpa using region_radius r w 0 x (hs _ _ h),h⟩⟩
  unfold bit
  rw [sum_boole,he]

theorem count_block_int (hs : ∀ c A, F c A ⊆ A) (r : ℕ) :
    Integrable (fun w : Tape d => ((block r F w 0).card:ℝ)) (tapeLaw d) := by
  simp_rw [count_block hs]
  exact integrable_finset_sum _ (fun x _ => bit_int r F x 0)

def incoming (r : ℕ) (F : Grid d → Finset (Grid d) → Finset (Grid d)) (w : Tape d) :=
  ∑ x ∈ box d r, bit 0 (block r F w (-x))

theorem incoming_int (r : ℕ) (F : Grid d → Finset (Grid d) → Finset (Grid d)) :
    Integrable (incoming r F) (tapeLaw d) :=
  integrable_finset_sum _ fun x _ => bit_int r F 0 (-x)

theorem incoming_eq (r : ℕ) (hs : ∀ c A, F c A ⊆ A)
    (he : ∀ u c A, F (u+c) (tr u A) = tr u (F c A))
    (ht : ∀ u : Grid d, MeasurePreserving (fun w : Tape d => fun z => w (u+z)) (tapeLaw d) (tapeLaw d)) :
    (∫ w, incoming r F w ∂tapeLaw d) = ∫ w, ((block r F w 0).card:ℝ) ∂tapeLaw d := by
  simp_rw [count_block hs,incoming]
  rw [integral_finset_sum _ (fun x _ => bit_int r F 0 (-x)),
    integral_finset_sum _ (fun x _ => bit_int r F x 0)]
  apply sum_congr rfl
  intro x _
  let t (w : Tape d) := fun z => w (-x+z)
  have hm (w : Tape d) : bit 0 (block r F w (-x)) = bit x (block r F (t w) 0) := by
    have h : block r F w (-x) = tr (-x) (block r F (t w) 0) := by
      unfold block t
      rw [← he,← region_tr,add_zero]
    have hiff : 0 ∈ block r F w (-x) ↔ x ∈ block r F (t w) 0 := by
      rw [h]
      simpa only [neg_add_cancel] using mem_tr (-x) x (block r F (t w) 0)
    simp only [bit,hiff]
  simp_rw [hm]
  have ha := (bit_meas r F x 0).stronglyMeasurable
  have hmap := integral_map (μ := tapeLaw d) (ht (-x)).measurable.aemeasurable ha.aestronglyMeasurable
  rw [(ht (-x)).map_eq] at hmap
  exact hmap.symm

theorem incoming_cells {w : Tape d} (hw : ∀ q, (available r w q).Nonempty) :
    incoming r (fun _ A => A) w = 1 := by
  let c := cellOwner r w 0
  have hc : -c ∈ box d r := by simpa [c] using inside_box (ball_neg (cell_member (hw 0)).2)
  unfold incoming
  rw [sum_eq_single_of_mem (-c) hc]
  · simp [bit,block,in_region hw,c]
  · intro x _ hx
    have he : cellOwner r w 0 ≠ -x := fun h => hx (by unfold c;rw [h,neg_neg])
    simp [bit,block,in_region hw,he]

#print axioms block
#print axioms bit
#print axioms bit_meas
#print axioms bit_int
#print axioms count_block
#print axioms count_block_int
#print axioms incoming
#print axioms incoming_int
#print axioms incoming_eq
#print axioms incoming_cells
end Paper1.Closure.Tiling
end
