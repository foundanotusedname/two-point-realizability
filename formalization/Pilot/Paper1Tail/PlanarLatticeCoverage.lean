import Pilot.Paper1Tail.PlanarLatticeRows

/-! Conversely, every nonzero entry in the continuum product identity
is reached by one offset triple. This proves coverage before integration. -/
open MeasureTheory Metric Paper1Full.Resampling Paper1Tail.Kernel Finset
open scoped Real Classical
noncomputable section
namespace Paper1Tail.Planar.Lattice
set_option maxHeartbeats 2800000
variable {B J ε : ℝ} {r : Priorities} {z : Scene B r} (hr : regular B r) (hB : 100 ≤ B)
  (hc : completed B r z.1) (hm : ∀ n : Node B r, z.2 n ∈ cell B r n.2)
  (hJ : 0 < J) (he : 0 < ε) (hs : closedBall equilateral ε ⊆ {u | Good u})

include hr hB hc hm hJ he hs

theorem cover_row (j : ℕ) (c : Fin 4) (q : Fin 4 → Bottom B r)
    (hne : row B r z ε (J*B) j c q ≠ 0) : grade B r z (c,q c) = j ∧
    ∃ b ∈ choices B J r z (c,q c), values B J r z ε (c,q c) b ≠ 0 ∧
      ∀ t, target B r (c,q c) b t = (c.succAbove t,q (c.succAbove t)) := by
  have hg := row_grades hc hne
  have h₀ : grade B r z (c,q c) = j := by simpa only [Bridge.levels,ite_true] using hg c
  have hy (t : Fin 3) : grade B r z (c.succAbove t,q (c.succAbove t)) = grade B r z (c,q c)+1 := by
    rw [h₀,hg,Bridge.levels,if_neg (Fin.succAbove_ne _ _)]
  have hb : 0 < B := by linarith
  have hR : 0 < J*B*100^j := by positivity
  let y : Triangle := fun t => z.2 (c.succAbove t,q (c.succAbove t))
  have hp : 0 < candidate ε (J*B*100^j) (z.2 (c,q c)) y := by
    refine lt_of_le_of_ne (candidate_bounds ε hR _ _).1 fun h => hne ?_
    unfold row Bridge.rowMass
    exact mul_eq_zero_of_right _ h.symm
  have hd (t : Fin 3) : dist (z.2 (c.succAbove t,q (c.succAbove t))) (z.2 (c,q c)) ≤
      200*(J*(B*100^(grade B r z (c,q c)))) := by
    rw [h₀,← mul_assoc J B]
    convert candidate_near he hs hR hp t using 1
    norm_num [y]
  obtain ⟨b,hb',ht⟩ := encode hr hB hc hm (c,q c) (fun t => q (c.succAbove t)) hy hd
  refine ⟨h₀,b,hb',?_,ht⟩
  rw [mass_matching hr hB hc hb',h₀,Bridge.pack_eq ht]
  exact hne

#print axioms cover_row
end Paper1Tail.Planar.Lattice
end
