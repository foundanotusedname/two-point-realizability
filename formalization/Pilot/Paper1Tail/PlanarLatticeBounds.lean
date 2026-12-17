import Pilot.Paper1Tail.PlanarLatticeTargets

/-! Uniform row mass estimates for the actual finite offset tables. -/
open MeasureTheory Metric Paper1Full.Resampling Paper1Tail.Kernel Finset
open scoped Real Classical
noncomputable section
namespace Paper1Tail.Planar.Lattice
set_option maxHeartbeats 3100000
variable {B J δ ε : ℝ} {r : Priorities} {z : Scene B r} (hr : regular B r) (hB : 100 ≤ B)
  (hu : ∀ i, z.1 i ∈ Set.Ico (0:ℝ) 1) (hc : completed B r z.1)
  (hm : ∀ n : Node B r, z.2 n ∈ cell B r n.2) (hJ : 0 < J)

def low (J δ ε : ℝ) := ((π/16)^4*100^6)*δ*height ε/(3^9*J^8)

def high (J ε : ℝ) := ((capacity J ^ 3 : ℕ):ℝ) * (99*((8*π)^4*100^6)*height ε/J^8)

theorem low_pos (hj : 0 < J) (hd : 0 < δ) (he : 0 < ε)
    (hs : closedBall equilateral ε ⊆ {u | Good u}) : 0 < low J δ ε := by
  have := height_pos he hs
  unfold low
  positivity

include hr hB hu hc hm hJ in
theorem actual_bounds (hd : 0 < δ) (hd' : δ ≤ 1) (he : δ ≤ ε) (hj : 40000 ≤ δ*J)
    (n : Node B r) :
    (∀ b ∈ choices B J r z n, 0 ≤ values B J r z ε n b) ∧
    low J δ ε ≤ ∑ b ∈ choices B J r z n, values B J r z ε n b ∧
    (∑ b ∈ choices B J r z n, values B J r z ε n b) ≤ high J ε := by
  let j := grade B r z n
  let s := B*100^j
  let A := choices B J r z n
  let y : Triple → Triangle := fun b t => z.2 (target B r n b t)
  let w := pay B r n.2.val j
  let v := fun b t => pay B r (target B r n b t).2.val (j+1)
  let f := entry ε (J*s) (z.2 n) y w v
  have h₀ : 0 < B := by linarith
  have h₁ : 0 < s := by unfold s; positivity
  have ha : A.card ≤ capacity J ^ 3 := triples_capacity hr hB hu hc hJ _ _
  have hv (b : Triple) (_ : b ∈ A) (t : Fin 3) :
      π/16*(100*s)^2 ≤ v b t ∧ v b t ≤ 8*π*(100*s)^2 := by
    have hh := pay_bounds hr hB (target B r n b t).2.val (j+1)
    rw [show B*100^(j+1) = 100*s by unfold s; rw [pow_succ]; ring] at hh
    exact hh
  have hf (b) (hb : b ∈ A) : values B J r z ε n b = f b := values_eq hc ε hb
  have heq : ∑ b ∈ A, values B J r z ε n b = ∑ b ∈ A, f b := sum_congr rfl hf
  obtain ⟨hp,hl,hh⟩ := normalizer_bounds h₁ hJ (by positivity : 0 < π/16) (by positivity : 0 < 8*π)
    hd hd' he (z.2 n) y A ha (pay_bounds hr hB n.2.val j) hv (near_triple hr hB hu hc hm hJ hd' hj n)
  exact ⟨fun b hb => (hp b hb).trans_eq (hf b hb).symm,hl.trans_eq heq.symm,heq.trans_le hh⟩

#print axioms low_pos
#print axioms actual_bounds
end Paper1Tail.Planar.Lattice
end
