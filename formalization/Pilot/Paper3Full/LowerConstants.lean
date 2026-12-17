import Pilot.Paper3Full.GhostOverlap
import Pilot.Paper3Full.OverlapBudget
import Pilot.Paper3Full.ModelOptimum
import Pilot.Paper3.FPSCompare

/-! Paper 3, thm:lower. Convert the three certified time budgets to the
H-parameter of the construction, and prove feasibility and optimality of
the exact quadratic root for each fixed H, including H = 1. -/
open Real Set Paper3.FPS
noncomputable section
namespace Paper3.LowerConstants
set_option maxHeartbeats 1000000

/-- Both the overlap and its complement are strictly positive, even for d=1. -/
theorem q_range (d : ℕ) (hd : 0 < d) : q d ∈ Ioo (0:ℝ) 1 := by
  have hf := ((cweight d).mul (ctail d)).continuousOn (s:=Icc (0:ℝ) 1)
  have hj : 0 < J d := by
    apply intervalIntegral.integral_pos zero_lt_one hf
    · exact fun x _ => mul_nonneg (wpos _ _) (le_max_right _ _)
    · refine ⟨0,left_mem_Icc.mpr zero_le_one,?_⟩
      simp [weight,root,tail,zero_pow hd.ne']
  have hlt : J d < Z d := by
    apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      zero_lt_one hf (cweight d).continuousOn
    · intro x hx
      have hx' : 0 ≤ (2*x)^d := pow_nonneg (mul_nonneg (by norm_num) hx.1.le) _
      exact mul_le_of_le_one_right (wpos _ _) (max_le (sub_le_self _ hx') zero_le_one)
    · refine ⟨1/2,by constructor <;> norm_num,?_⟩
      have hw : 0 < weight d (1/2) := pow_pos (sqrt_pos.mpr (by norm_num)) _
      have ht : tail d (1/2) = 0 := by norm_num [tail]
      rwa [ht,mul_zero]
  exact ⟨div_pos hj (Z_pos d),(div_lt_one (Z_pos d)).mpr hlt⟩

theorem overlap_range (d : ℕ) (hd : 0 < d) : 1 - q d ∈ Ioo (0:ℝ) 1 :=
  ⟨sub_pos.mpr (q_range d hd).2,sub_lt_self _ (q_range d hd).1⟩

theorem root_exact (d : ℕ) (hd : 0 < d) {H : ℝ} (hh : H ∈ Ioc (0:ℝ) 1) :
    let r := OverlapBudget.root (ModelOptimum.m H) (1-q d)
    r ∈ Ioc (0:ℝ) 1 ∧ r + ModelOptimum.m H * (1-(1-q d)*r^2) = 1 := by
  have hm := ModelOptimum.mean_range ⟨hh.1.le,hh.2⟩
  exact OverlapBudget.root_exact hm.1 hm.2 (overlap_range d hd).2

theorem root_feasible (d : ℕ) (hd : 0 < d) {H : ℝ} (hh : H ∈ Ioc (0:ℝ) 1) :
    let r := OverlapBudget.root (ModelOptimum.m H) (1-q d)
    r ∈ Ioc (0:ℝ) 1 ∧ r + ModelOptimum.m H * (1-(1-q d)*r^2) ≤ 1 :=
  ⟨(root_exact d hd hh).1,(root_exact d hd hh).2.le⟩

theorem budget_strict (d : ℕ) (hd : 0 < d) {H : ℝ} (hh : H ∈ Ioc (0:ℝ) 1) :
    StrictMonoOn (fun r : ℝ => r + ModelOptimum.m H * (1-(1-q d)*r^2)) (Icc 0 1) := by
  have hm := ModelOptimum.mean_range ⟨hh.1.le,hh.2⟩
  have ha := overlap_range d hd
  intro x hx y hy hxy
  have hmxy : ModelOptimum.m H * (x+y) ≤ 1 := by
    nlinarith only [hm.1,hm.2,mul_le_mul_of_nonneg_left (add_le_add hx.2 hy.2) hm.1]
  have hs := (mul_le_of_le_one_right ha.1.le hmxy).trans_lt ha.2
  change x + ModelOptimum.m H * (1-(1-q d)*x^2) < y + ModelOptimum.m H * (1-(1-q d)*y^2)
  exact sub_pos.mp ((mul_pos (sub_pos.mpr hxy) (sub_pos.mpr hs)).trans_eq (by ring))

theorem budget_iff (d : ℕ) (hd : 0 < d) {H r : ℝ} (hh : H ∈ Ioc (0:ℝ) 1)
    (hr : r ∈ Icc (0:ℝ) 1) :
    r + ModelOptimum.m H * (1-(1-q d)*r^2) ≤ 1 ↔
      r ≤ OverlapBudget.root (ModelOptimum.m H) (1-q d) := by
  obtain ⟨hr',he⟩ := root_exact d hd hh
  have hiff := (budget_strict d hd hh).le_iff_le hr ⟨hr'.1.le,hr'.2⟩
  change (r + ModelOptimum.m H * (1-(1-q d)*r^2) ≤
    OverlapBudget.root (ModelOptimum.m H) (1-q d) + ModelOptimum.m H *
      (1-(1-q d)*(OverlapBudget.root (ModelOptimum.m H) (1-q d))^2) ↔ _) at hiff
  rwa [he] at hiff

/-- Transport a finite-time certificate, preserving the slack and the
exact target. The input uses T while the construction uses H=1-exp(-T). -/
theorem certificate {T A η ε : ℝ} (ht : 0 < T)
    (hc : ∃ r ∈ Ioc (0:ℝ) 1, (1-exp (-T))*r = η ∧ OverlapBudget.budget T A r + ε ≤ 1) :
    ∃ H r : ℝ, H ∈ Ioc (0:ℝ) 1 ∧ r ∈ Ioc (0:ℝ) 1 ∧
      r + ModelOptimum.m H * (1-A*r^2) + ε ≤ 1 ∧ H*r = η := by
  obtain ⟨r,hr,he,hb⟩ := hc
  have hlt := sub_lt_self (1:ℝ) (exp_pos (-T))
  refine ⟨1-exp (-T),r,⟨Ghost.Hpos ht,hlt.le⟩,hr,?_,he⟩
  rw [ModelOptimum.mean_match hlt,sub_sub_cancel,Real.log_exp,neg_neg]
  exact hb

theorem uniform (d : ℕ) (hd : 0 < d) :
    ∃ H r : ℝ, H ∈ Ioc (0:ℝ) 1 ∧ r ∈ Ioc (0:ℝ) 1 ∧
      r + ModelOptimum.m H * (1-(1-q d)*r^2) ≤ 1 ∧ 52536/100000 ≤ H*r := by
  obtain ⟨H,r,hh,hr,hb,he⟩ := certificate (Real.log_pos (by norm_num : (1:ℝ)<8))
    (OverlapBudget.uniform (1-q d) (overlap_range d hd).1.le)
  exact ⟨H,r,hh,hr,by linarith only [hb],he.ge⟩

theorem planar : ∃ H r : ℝ, H ∈ Ioc (0:ℝ) 1 ∧ r ∈ Ioc (0:ℝ) 1 ∧
    r + ModelOptimum.m H * (1-(1-q 2)*r^2) ≤ 1 ∧ 63358/100000 ≤ H*r := by
  have ha : OverlapBudget.overlap2 ≤ 1-q 2 := by rw [q_two]; exact le_rfl
  obtain ⟨H,r,hh,hr,hb,he⟩ := certificate (Real.log_pos (by norm_num : (1:ℝ)<10))
    (OverlapBudget.planar (1-q 2) ha)
  exact ⟨H,r,hh,hr,by linarith only [hb],he.ge⟩

theorem spatial : ∃ H r : ℝ, H ∈ Ioc (0:ℝ) 1 ∧ r ∈ Ioc (0:ℝ) 1 ∧
    r + ModelOptimum.m H * (1-(1-q 3)*r^2) ≤ 1 ∧ 60371/100000 ≤ H*r := by
  have ha : 15/32 ≤ 1-q 3 := by rw [q_three]; norm_num
  obtain ⟨H,r,hh,hr,hb,he⟩ := certificate (Real.log_pos (by norm_num : (1:ℝ)<9))
    (OverlapBudget.spatial (1-q 3) ha)
  exact ⟨H,r,hh,hr,by linarith only [hb],he.ge⟩

#print axioms q_range
#print axioms overlap_range
#print axioms root_exact
#print axioms root_feasible
#print axioms budget_strict
#print axioms budget_iff
#print axioms certificate
#print axioms uniform
#print axioms planar
#print axioms spatial
end Paper3.LowerConstants
end
