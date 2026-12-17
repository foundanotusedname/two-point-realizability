import Pilot.Paper2Full.CubeEntropy

/-! A countable family of bounded boxes suffices for the spatial assertions. -/
open MeasureTheory Set Paper3.PoissonMarked Paper2.Rare
open scoped ENNReal
noncomputable section
namespace Paper2.WindowGNZ
variable {d : ℕ}

theorem cube_nonzero {L : ℝ} (hl : 0 < L) : NeZero (volume.restrict (cube d L)) := by
  refine ⟨fun h => ?_⟩
  have hu := congrArg (fun μ : Measure (Space d) => μ univ) h
  simp only [Measure.restrict_apply_univ,Measure.coe_zero,Pi.zero_apply] at hu
  exact (cube_volume (d:=d) hl).1.ne' hu

theorem cube_support {f : Space d → ℝ} (hc : HasCompactSupport f) :
    ∃ L : ℝ, 0 < L ∧ Function.support f ⊆ cube d L := by
  let e := EuclideanSpace.equiv (Fin d) ℝ
  obtain ⟨K,hK,hf⟩ := exists_compact_iff_hasCompactSupport.2 hc
  obtain ⟨R,hR⟩ := (hK.image e.continuous).isBounded.subset_closedBall (0 : Fin d → ℝ)
  refine ⟨2*(|R|+1),by positivity,?_⟩
  intro x hx
  have hxK : x ∈ K := by
    by_contra h
    exact hx (hf _ h)
  have ha := Metric.mem_closedBall.mp (hR (show e x ∈ e '' K from ⟨x,hxK,rfl⟩))
  change e x ∈ Metric.ball 0 (2*(|R|+1)/2)
  exact Metric.mem_ball.mpr (by linarith [le_abs_self R])

theorem cube_ae {p : Space d → Prop}
    (h : ∀ L : ℝ, 0 < L → ∀ᵐ a ∂volume.restrict (cube d L), p a) : ∀ᵐ a ∂volume, p a := by
  have hall : ∀ n : ℕ, ∀ᵐ a ∂volume, a ∈ cube d (2*((n : ℝ)+1)) → p a := fun n =>
    (ae_restrict_iff' (cube_open _).measurableSet).mp (h _ (by positivity))
  filter_upwards [ae_all_iff.mpr hall] with a ha
  obtain ⟨n,hn⟩ := exists_nat_gt (dist (EuclideanSpace.equiv (Fin d) ℝ a) 0)
  apply ha n
  exact Metric.mem_ball.mpr (by linarith)

#print axioms cube_nonzero
#print axioms cube_support
#print axioms cube_ae
end Paper2.WindowGNZ
end
