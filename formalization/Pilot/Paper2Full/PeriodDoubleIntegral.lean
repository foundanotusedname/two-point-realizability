import Pilot.Paper2Full.PeriodJointTest

/-!
# Continuity of the ordered factorial integral

For a compactly supported two-point kernel we use the product integral
minus the single diagonal integral, including on kernels meeting the diagonal.
-/
open Set MeasureTheory Filter Topology Paper2.WindowGNZ Paper3.PoissonMarked
noncomputable section
namespace Paper2.Period
set_option maxHeartbeats 2350000
variable {d : ℕ}

def doubleStatistic (f : Space d → Space d → ℝ) (ξ : LocalConfig d) :=
  localIntegral ξ (fun x => localIntegral ξ (f x)) - localIntegral ξ (fun x => f x x)

theorem continuous_doubleStatistic {f : Space d → Space d → ℝ} (hf : Continuous f.uncurry)
    {K : Set (Space d)} (hk : IsCompact K)
    (hz : ∀ x y, f x y ≠ 0 → x ∈ K ∧ y ∈ K) : Continuous (doubleStatistic f) := by
  let F (p : LocalConfig d × Space d) (y : Space d) := f p.2 y
  have hF : Continuous F.uncurry := hf.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  have hinner : Continuous (fun p : LocalConfig d × Space d => localIntegral p.1 (f p.2)) :=
    continuous_joint_integral Prod.fst continuous_fst F hF hk (fun p y hy =>
      Classical.byContradiction fun hn => hy (hz p.2 y hn).2)
  have houter : Continuous (fun ξ : LocalConfig d => localIntegral ξ (fun x => localIntegral ξ (f x))) := by
    refine continuous_joint_integral id continuous_id (fun ξ x => localIntegral ξ (f x)) hinner hk ?_
    intro ξ x hx
    have h0 : f x = 0 := funext fun y => Classical.byContradiction fun hn => hx (hz x y hn).1
    simp [h0,localIntegral]
  have hdiag : Continuous (fun x => f x x) := hf.comp (continuous_id.prodMk continuous_id)
  exact houter.sub (local_integral_continuous hdiag (support_of_window hk (fun x hx =>
    Classical.byContradiction fun hn => hx (hz x x hn).1)))

#print axioms doubleStatistic
#print axioms continuous_doubleStatistic
end Paper2.Period
