import Pilot.Paper2Full.RadialPairEvent

/-! Open bounded pair regions exhausting the complement of a closed distance table. -/
open Set Metric Filter Topology MeasureTheory Paper3.PoissonMarked
noncomputable section
namespace Paper2.Period
variable {d : ℕ}

def forbiddenRegion (D : Set ℝ) (n : ℕ) : Set (Space d × Space d) :=
  {p | ‖p.1‖ < (n:ℝ) ∧ ‖p.2‖ < (n:ℝ) ∧ (n:ℝ)⁻¹ < infDist (dist p.1 p.2) D}

theorem forbiddenRegion_open (D : Set ℝ) (n : ℕ) : IsOpen (forbiddenRegion (d:=d) D n) := by
  exact (isOpen_lt continuous_fst.norm continuous_const).inter
    ((isOpen_lt continuous_snd.norm continuous_const).inter
      (isOpen_lt continuous_const ((continuous_infDist_pt D).comp (continuous_fst.dist continuous_snd))))

theorem forbiddenRegion_exhausts {D : Set ℝ} (hc : IsClosed D) (hne : D.Nonempty)
    {x y : Space d} (hxy : dist x y ∉ D) : ∃ n, (x,y) ∈ forbiddenRegion D n := by
  have hp : 0 < infDist (dist x y) D := (hc.not_mem_iff_infDist_pos hne).mp hxy
  have h1 : ∀ᶠ n : ℕ in atTop, ‖x‖ < (n:ℝ) := tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  have h2 : ∀ᶠ n : ℕ in atTop, ‖y‖ < (n:ℝ) := tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  have h3 : ∀ᶠ n : ℕ in atTop, (n:ℝ)⁻¹ < infDist (dist x y) D :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop |>.eventually (gt_mem_nhds hp)
  exact (h1.and (h2.and h3)).exists

#print axioms forbiddenRegion_open
#print axioms forbiddenRegion_exhausts
end Paper2.Period
