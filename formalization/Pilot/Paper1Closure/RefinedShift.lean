import Pilot.Paper1Closure.RefinedInput

/-! The single Boolean output rule commutes with all lattice translations.
This includes the long-range choice of a remaining piece, the ticket, and
the position of a site within the sampled full box. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1.Boxes Paper1.Boxes.Greedy
open Paper1Full.Conservation (shift)
open Paper1.Closure.Voronoi Paper1.Closure.Tiling
open scoped Classical
noncomputable section
namespace Paper1.Closure.Refined
variable {d n : ℕ}

theorem count_shift (φ : ℝ) (n : ℕ) (u b : Grid d) (w : Grid d → Label d n) :
    count φ n (u+b) w = count φ n b (shift u w) := by
  unfold count
  apply congrArg (FlowInput.cubeIndex φ n)
  funext z
  simp only [shift,add_assoc]

theorem sample_shift (φ α : ℝ) (hn : 0 < n) (u c : Grid d) (A : Finset (Grid d))
    (x : Grid d) (w : Grid d → Label d n) :
    sample φ α hn (u+c) (tr u A) (u+x) w = sample φ α hn c A x (shift u w) := by
  simp only [sample,corner_shift,kept_tr,mem_tr,relative_shift,count_shift,leftover_tr]
  split
  · rfl
  · exact JoinedInput.fill_shift φ u c x (leftover α n c A) (Prod.fst ∘ w)

theorem output_shift (φ α : ℝ) (hn : 0 < n) (r : ℕ) (u x : Grid d) (w : Grid d → Label d n) :
    output φ α hn r (u+x) w = output φ α hn r x (shift u w) := by
  let t := fun z => (w z).1.1.1
  let c := cellOwner r (fun z => t (u+z)) x
  change sample φ α hn (cellOwner r t (u+x)) (region r t (cellOwner r t (u+x))) (u+x) w =
    sample φ α hn c (region r (fun z => t (u+z)) c) x (shift u w)
  rw [← cell_shift r t u x,region_tr,sample_shift]

theorem output_process (φ α : ℝ) (hn : 0 < n) (r : ℕ) (x : Grid d) (w : Grid d → Label d n) :
    process (output φ α hn r 0) w x = output φ α hn r x w := by
  simpa [process] using (output_shift φ α hn r x 0 w).symm

#print axioms count_shift
#print axioms sample_shift
#print axioms output_shift
#print axioms output_process
end Paper1.Closure.Refined
end
