import Pilot.Paper1Full.Resampling
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.Tannery

/-! Exact product window, boundary loss, and the first moment estimate. -/
open Filter Topology Finset Paper1Full.Resampling
noncomputable section
namespace Paper1.Closure
variable {d n : ℕ} {C : Grid d → ℝ}

def sideWeight (n : ℕ) (a : ℤ) : ℝ := max (1 - |(a:ℝ)| / n) 0

def window (n : ℕ) (h : Grid d) : ℝ := ∏ i, sideWeight n (h i)

def radius (h : Grid d) : ℝ := ∑ i, |(h i:ℝ)|

def boundaryLoss (C : Grid d → ℝ) (n : ℕ) := ∑' h, (1-window n h)*|C h|

theorem side_bounds (n : ℕ) (a : ℤ) : 0 ≤ sideWeight n a ∧ sideWeight n a ≤ 1 := by
  exact ⟨le_max_right _ _,max_le (sub_le_self _ (by positivity)) zero_le_one⟩

theorem window_bounds (n : ℕ) (h : Grid d) : 0 ≤ window n h ∧ window n h ≤ 1 := by
  exact ⟨prod_nonneg (fun _ _ => (side_bounds _ _).1),
    prod_le_one (fun _ _ => (side_bounds _ _).1) (fun _ _ => (side_bounds _ _).2)⟩

theorem window_limit (h : Grid d) : Tendsto (fun n => window n h) atTop (𝓝 1) := by
  have hp (i : Fin d) : Tendsto (fun n => sideWeight n (h i)) atTop (𝓝 1) := by
    have hx := tendsto_const_nhds (x:=|(h i:ℝ)|) |>.div_atTop tendsto_natCast_atTop_atTop
    have he := ((tendsto_const_nhds (x:=(1:ℝ))).sub hx).max (tendsto_const_nhds (x:=(0:ℝ)))
    simpa only [sub_zero,max_eq_left zero_le_one,sideWeight] using he
  simpa only [window,prod_const_one] using tendsto_finset_prod univ (fun i _ => hp i)

theorem loss_bounds (n : ℕ) (h : Grid d) :
    0 ≤ (1-window n h)*|C h| ∧ (1-window n h)*|C h| ≤ |C h| := by
  obtain ⟨hl,hu⟩ := window_bounds n h
  exact ⟨mul_nonneg (sub_nonneg.mpr hu) (abs_nonneg _),
    mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ hl)⟩

theorem loss_summable (hc : Summable C) (n : ℕ) : Summable (fun h => (1-window n h)*|C h|) :=
  Summable.of_nonneg_of_le (fun h => (loss_bounds n h).1) (fun h => (loss_bounds n h).2) hc.abs

theorem loss_nonneg (C : Grid d → ℝ) (n : ℕ) : 0 ≤ boundaryLoss C n :=
  tsum_nonneg (fun h => (loss_bounds n h).1)

theorem loss_limit (hc : Summable C) : Tendsto (boundaryLoss C) atTop (𝓝 0) := by
  have hm (h : Grid d) : Tendsto (fun n => (1-window n h)*|C h|) atTop (𝓝 0) := by
    simpa only [sub_self,zero_mul] using
      ((tendsto_const_nhds (x:=(1:ℝ))).sub (window_limit h)).mul_const |C h|
  have hb (n : ℕ) (h : Grid d) : ‖(1-window n h)*|C h|‖ ≤ |C h| := by
    rw [Real.norm_eq_abs,abs_of_nonneg (loss_bounds n h).1]
    exact (loss_bounds n h).2
  simpa only [boundaryLoss,tsum_zero] using
    tendsto_tsum_of_dominated_convergence hc.abs hm (Eventually.of_forall hb)

theorem window_distance (n : ℕ) (h : Grid d) : 1-window n h ≤ radius h / n := by
  have he (s : Finset (Fin d)) : 1- (∏ i ∈ s, sideWeight n (h i)) ≤
      ∑ i ∈ s, |(h i:ℝ)| / n := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [prod_insert hi,sum_insert hi]
      let p := ∏ j ∈ s, sideWeight n (h j)
      have hp : p ≤ 1 := prod_le_one (fun _ _ => (side_bounds _ _).1)
        (fun _ _ => (side_bounds _ _).2)
      have ha := mul_le_of_le_one_right (sub_nonneg.mpr (side_bounds n (h i)).2) hp
      have hb : 1-sideWeight n (h i) ≤ |(h i:ℝ)| / n := by
        unfold sideWeight
        linarith [le_max_left (1-|(h i:ℝ)| / n) (0:ℝ)]
      unfold p at ha
      linarith
  simpa only [window,radius,sum_div] using he univ

theorem loss_rate (hc : Summable C) (hm : Summable (fun h => radius h * |C h|)) (n : ℕ) :
    boundaryLoss C n ≤ (∑' h, radius h * |C h|) / n := by
  rw [← tsum_div_const]
  apply (loss_summable hc n).tsum_le_tsum _ (hm.div_const _)
  intro h
  rw [mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (window_distance n h) (abs_nonneg _)

#print axioms sideWeight
#print axioms window
#print axioms radius
#print axioms boundaryLoss
#print axioms side_bounds
#print axioms window_bounds
#print axioms window_limit
#print axioms loss_bounds
#print axioms loss_summable
#print axioms loss_nonneg
#print axioms loss_limit
#print axioms window_distance
#print axioms loss_rate
end Paper1.Closure
end
