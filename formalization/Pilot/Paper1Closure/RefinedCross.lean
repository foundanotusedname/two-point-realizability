import Pilot.Paper1Closure.RefinedMean

/-! For two different pieces integrate both kinds of independent subset
marks first, keeping the common count field fixed. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1.Boxes Paper1.Boxes.Greedy Paper1.Boxes.Mixed
open Paper1.Closure.Voronoi Paper1.Closure.Tiling
open scoped Classical
noncomputable section
namespace Paper1.Closure.Refined
variable {d n : ℕ} {φ α : ℝ} {x y c c' : Grid d} {A B : Finset (Grid d)}
local instance refinedCrossValueSpace (N : ℕ) : MeasurableSpace (Finset (Fin N)) := AllMarks.valueSpace N
local instance refinedCrossSiteSpace (d n : ℕ) : MeasurableSpace (Finset (Site d n)) := ⊤
local instance refinedCrossSiteSingle (d n : ℕ) : MeasurableSingletonClass (Finset (Site d n)) := ⟨fun _ => trivial⟩
variable (μ : Measure (Field d)) [IsProbabilityMeasure μ] [NeZero n]
set_option maxHeartbeats 1900000

theorem patch_cross (hn : 0 < n) (hx : x ∈ A) (hy : y ∈ B) (φ α : ℝ)
    (hne : patch α n c A x ≠ patch α n c' B y) (hs : c = c' → A = B)
    (w : Tape d) (p : Grid d → FlowInput.Mark) :
    (∫ m, ∫ e, realBit (sample φ α hn c A x) (pack w p m e) * realBit (sample φ α hn c' B y) (pack w p m e)
      ∂iid (Marks.source (law_all_counts μ n)) (Grid d) ∂iid AllMarks.source (Grid d)) =
      FlowInput.share φ (patch α n c A x) p * FlowInput.share φ (patch α n c' B y) p := by
  by_cases h : corner n c x ∈ kept α n c A
  · by_cases h' : corner n c' y ∈ kept α n c' B
    · have hb : corner n c x ≠ corner n c' y := by
        intro he
        exact hne (by rw [patch,if_pos h,patch,if_pos h',he])
      rw [patch,if_pos h,patch,if_pos h']
      simp_rw [box_value hn h φ,box_value hn h' φ,box_mark_cross μ hb,FlowInput.cubeIndex_shift]
      simp only [integral_const,measureReal_univ_eq_one,one_smul,FlowInput.share,tile_card,Nat.cast_pow]
    · rw [patch,if_pos h,patch,if_neg h']
      simp_rw [box_value hn h φ,rest_value hn h' hy φ,integral_mul_const,box_mark_mean μ,
        FlowInput.cubeIndex_shift,integral_const_mul]
      rw [AllMarks.mean c' ⟨_,FlowInput.ticket φ (leftover α n c' B) p⟩ (JoinedInput.rank c' _ y ((in_leftover hn hy).mpr h'))]
      simp only [FlowInput.share,tile_card,Nat.cast_pow]
  · by_cases h' : corner n c' y ∈ kept α n c' B
    · rw [patch,if_neg h,patch,if_pos h']
      simp_rw [rest_value hn h hx φ,box_value hn h' φ,integral_const_mul,box_mark_mean μ,
        FlowInput.cubeIndex_shift,integral_mul_const]
      rw [AllMarks.mean c ⟨_,FlowInput.ticket φ (leftover α n c A) p⟩ (JoinedInput.rank c _ x ((in_leftover hn hx).mpr h))]
      simp only [FlowInput.share,tile_card,Nat.cast_pow]
    · have hh : c ≠ c' := by
        intro he
        exact hne (by rw [patch,if_neg h,patch,if_neg h',hs he,he])
      rw [patch,if_neg h,patch,if_neg h']
      simp_rw [rest_value hn h hx φ,rest_value hn h' hy φ]
      simp only [integral_const,measureReal_univ_eq_one,one_smul,FlowInput.share]
      exact AllMarks.distinct hh ⟨_,FlowInput.ticket φ (leftover α n c A) p⟩
        ⟨_,FlowInput.ticket φ (leftover α n c' B) p⟩ (JoinedInput.rank c _ x ((in_leftover hn hx).mpr h))
        (JoinedInput.rank c' _ y ((in_leftover hn hy).mpr h'))

theorem site_cross (hn : 0 < n) (r : ℕ) (φ α : ℝ) (w : Tape d)
    (hw : ∀ q, (available r w q).Nonempty) (x y : Grid d) (p : Grid d → FlowInput.Mark)
    (hne : piece α n r w x ≠ piece α n r w y) :
    (∫ m, ∫ e, realBit (output φ α hn r x) (pack w p m e) * realBit (output φ α hn r y) (pack w p m e)
      ∂iid (Marks.source (law_all_counts μ n)) (Grid d) ∂iid AllMarks.source (Grid d)) =
      FlowInput.share φ (piece α n r w x) p * FlowInput.share φ (piece α n r w y) p := by
  simp only [output_bit]
  exact patch_cross μ hn (c:=cellOwner r w x) (c':=cellOwner r w y) (x:=x) (y:=y)
    ((in_region hw).mpr rfl) ((in_region hw).mpr rfl) φ α hne (fun h => congrArg (region r w) h) w p

#print axioms patch_cross
#print axioms site_cross
end Paper1.Closure.Refined
end
