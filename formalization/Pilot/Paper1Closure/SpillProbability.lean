import Pilot.Paper1Closure.MassTransport

/-! Probability that the origin belongs to a remainder. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1.Boxes.Greedy
open Paper1.Closure.Voronoi
noncomputable section
namespace Paper1.Closure.Tiling
variable {d a n r : ℕ} {α η : ℝ}

theorem priority_stationary (u : Grid d) :
    MeasurePreserving (fun w : Tape d => fun z => w (u+z)) (tapeLaw d) (tapeLaw d) :=
  ⟨Paper1Full.Conservation.shift_meas _,Paper1Full.Conservation.injective_law (iid fair ℕ) _ (fun _ _ h => add_left_cancel h)⟩

theorem expected_cell_size (d r : ℕ) :
    (∫ w, ((region r w (0 : Grid d)).card:ℝ) ∂tapeLaw d) = 1 := by
  refine (incoming_eq (F:=fun _ A => A) r (fun _ _ => Subset.refl _) (fun _ _ _ => rfl)
    priority_stationary).symm.trans ?_
  have he : incoming r (fun _ A => A) =ᵐ[tapeLaw d] (fun _ => (1:ℝ)) := by
    filter_upwards [cell_local d r] with w hw
    exact incoming_cells (fun q => (hw q).1)
  rw [integral_congr_ae he]
  simp

theorem region_vacant {w : Tape d} (hw : ∀ q, (available r w q).Nonempty)
    {c : Grid d} (hc : ¬centers (Voronoi.ball d r) w c) : region r w c = ∅ := by
  apply Finset.eq_empty_iff_forall_not_mem.mpr
  intro x hx
  exact hc (((in_region hw).mp hx) ▸ (cell_member (hw x)).1)

def inSpill (α : ℝ) (n r : ℕ) (w : Tape d) : Prop :=
  let c := cellOwner r w 0
  0 ∈ leftover α n c (region r w c)

theorem spill_indicator (α : ℝ) (n : ℕ) {w : Tape d}
    (hw : ∀ q, (available r w q).Nonempty) :
    incoming r (leftover α n) w = Set.indicator {w : Tape d | inSpill α n r w} (fun _ => (1:ℝ)) w := by
  let c := cellOwner r w 0
  have hc : -c ∈ box d r := by simpa [c] using inside_box (ball_neg (cell_member (hw 0)).2)
  unfold incoming
  rw [sum_eq_single_of_mem (-c) hc]
  · rw [neg_neg]
    by_cases hh : 0 ∈ leftover α n c (region r w c)
    · rw [Set.indicator_of_mem (show w ∈ {w : Tape d | inSpill α n r w} from hh)]
      exact if_pos hh
    · rw [Set.indicator_of_not_mem (show w ∉ {w : Tape d | inSpill α n r w} from hh)]
      exact if_neg hh
  · intro x _ hx
    have he : cellOwner r w 0 ≠ -x := fun h => hx (by unfold c;rw [h,neg_neg])
    exact if_neg (fun h => he ((in_region hw).mp (leftover_sub _ _ _ _ h)))

theorem spill_meas (α : ℝ) (n r d : ℕ) : MeasurableSet {w : Tape d | inSpill α n r w} := by
  have he : {w : Tape d | inSpill α n r w} = ⋃ c : Grid d,
      {w : Tape d | cellOwner r w 0 = c} ∩ {w | bit 0 (block r (leftover α n) w c) = 1} := by
    ext w
    simp [inSpill,block,bit]
  rw [he]
  exact MeasurableSet.iUnion fun c => (measurableSet_eq_fun (cell_meas r 0) measurable_const).inter
    (measurableSet_eq_fun (bit_meas r (leftover α n) 0 c) measurable_const)

theorem spill_probability (hd : 2 ≤ d) (hα : 0 < α) (hη : 0 < η) (hn : 8/α ≤ (n:ℝ))
    (ha : 4*(d:ℤ)*(a:ℤ)^2 ≤ (r:ℤ)^2)
    (hb : (1+8/α)*(2*d*((n^d:ℕ):ℝ)*(2*(r:ℝ)+1)^(d-1)) + ((n^d:ℕ):ℝ) ≤
      min η (1/2)*(2*(a:ℝ)+1)^d) :
    (tapeLaw d).real {w | inSpill α n r w} ≤ η := by
  let F : Grid d → Finset (Grid d) → Finset (Grid d) := leftover α n
  have hs : ∀ c A, F c A ⊆ A := leftover_sub α n
  have ht : ∀ u c A, F (u+c) (tr u A) = tr u (F c A) := fun u c A => leftover_tr α u c n A
  have he : incoming r F =ᵐ[tapeLaw d] Set.indicator {w | inSpill α n r w} (fun _ => (1:ℝ)) := by
    filter_upwards [cell_local d r] with w hw
    exact spill_indicator α n (fun x => (hw x).1)
  have hμ : (∫ w, incoming r F w ∂tapeLaw d) = (tapeLaw d).real {w | inSpill α n r w} := by
    rw [integral_congr_ae he,integral_indicator (spill_meas α n r d)]
    simp
  have hi : Integrable (fun w => (↑(region r w (0 : Grid d)).card : ℝ)) (tapeLaw d) :=
    count_block_int (F:=fun _ A => A) (fun _ _ => Subset.refl _) r
  rw [← hμ,incoming_eq r hs ht priority_stationary]
  refine (integral_mono_ae (count_block_int hs r) (hi.const_mul η) ?_).trans_eq ?_
  · filter_upwards [cell_local d r] with w hw
    have h : ∀ q, (available r w q).Nonempty := fun q => (hw q).1
    by_cases hc : centers (Voronoi.ball d r) w 0
    · exact (leftover_control hd hα hη hn h hc ha hb).1
    · have h0 := region_vacant h hc
      have h1 : F 0 (region r w 0) = ∅ := by
        have ht := hs 0 (region r w 0)
        rw [h0] at ht ⊢
        simpa using ht
      change ((F 0 (region r w 0)).card:ℝ) ≤ η*(region r w 0).card
      rw [h1,h0]
      simp
  · rw [integral_const_mul,expected_cell_size,mul_one]

#print axioms priority_stationary
#print axioms expected_cell_size
#print axioms region_vacant
#print axioms inSpill
#print axioms spill_indicator
#print axioms spill_meas
#print axioms spill_probability
end Paper1.Closure.Tiling
end
