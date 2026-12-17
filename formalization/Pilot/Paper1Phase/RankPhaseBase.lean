import Pilot.Paper1Phase.RankPhaseMarginal
import Pilot.Paper1Phase.RankPhaseConvolution
import Pilot.Paper1Phase.RankPhaseOrthogonal

/-! The first-axis spectrum of a finite, nonpositive off-origin kernel is
nonnegative. Its angular mean is exactly the marginal variance at the origin. -/
open Paper1Full.Resampling Paper1.Closure Paper1.Boxes Finset
open scoped Classical
noncomputable section
namespace Paper1.RankPhase
set_option maxHeartbeats 1100000
variable {d m : ℕ} {φ : ℝ} {D : Grid d → ℝ} {A : Finset ℤ}

theorem along_inj (i : Fin d) : Function.Injective (along i) := by
  intro a b he
  simpa only [along_eval] using congrFun he i

theorem along_zero (i : Fin d) : along i 0 = 0 := by ext; simp [along]

theorem along_neg (i : Fin d) (z : ℤ) : along i (-z) = -along i z := by
  funext j; by_cases h : j = i <;> simp [along,h]

theorem axis_set (i : Fin d) (hD : FinitaryCovariance φ D) :
    ∃ A : Finset ℤ, 0 ∈ A ∧ (∀ z, z ∈ A → -z ∈ A) ∧
      ∀ z, z ∉ A → D (along i z) = 0 := by
  let B := hD.1.toFinset.image (fun x => x i)
  refine ⟨insert 0 (B ∪ B.image Neg.neg),mem_insert_self _ _,?_,?_⟩
  · intro z hz
    rcases mem_insert.mp hz with h|h
    · simp [h]
    apply mem_insert_of_mem
    rcases mem_union.mp h with hb|hb
    · exact mem_union_right _ (mem_image_of_mem _ hb)
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hb
    exact mem_union_left _ (by simpa using hw)
  · intro z hz
    by_contra h
    exact hz (mem_insert_of_mem (mem_union_left _ (mem_image.mpr
      ⟨along i z,hD.1.mem_toFinset.mpr h,along_eval i z⟩)))

def basePoly (i : Fin d) (m : ℕ) (D : Grid d → ℝ) (A : Finset ℤ) (t : ℝ) :=
  ∑ z ∈ A, D (along i z) * wave (m*z) t

theorem base_continuous (i : Fin d) (m : ℕ) (D : Grid d → ℝ) (A : Finset ℤ) :
    Continuous (basePoly i m D A) :=
  continuous_finset_sum _ (fun _ _ => continuous_const.mul (wave_continuous _))

theorem base_mean (i : Fin d) (hm : 0 < m) (hD : FinitaryCovariance φ D) (ha : 0 ∈ A) :
    angular (basePoly i m D A) = φ*(1-φ) := by
  unfold basePoly
  rw [angular_sum A (fun z t => D (along i z) * wave (m*z) t)
      (fun _ => continuous_const.mul (wave_continuous _)),sum_eq_single_of_mem 0 ha]
  · rw [angular_mul,angular_wave,along_zero,kernel_origin hD]; simp
  intro z _ hz
  rw [angular_mul,angular_wave,if_neg (mul_ne_zero (by omega : (m:ℤ) ≠ 0) hz),mul_zero]

theorem base_nonnegative (i : Fin d) (m : ℕ) (hD : FinitaryCovariance φ D)
    (hn : ∀ x, x ≠ 0 → D x ≤ 0) (ha : 0 ∈ A) (t : ℝ) :
    0 ≤ basePoly i m D A t := by
  let B := A.image (along i)
  let H := B ∪ hD.1.toFinset
  have he (x) (hx : x ∉ H) : D x = 0 := by
    by_contra h
    exact hx (mem_union_right _ (hD.1.mem_toFinset.mpr h))
  have hz : (∑ x ∈ H, D x) = 0 := (tsum_eq_sum he).symm.trans hD.2.2.1
  have ho : (0:Grid d) ∈ B := mem_image.mpr ⟨0,ha,along_zero i⟩
  have hs : (∑ x ∈ H \ B, D x) ≤ 0 := sum_nonpos fun x hx =>
    hn x (fun e => (mem_sdiff.mp hx).2 (e.symm ▸ ho))
  rw [← sum_sdiff (show B ⊆ H from subset_union_left)] at hz
  have h0 : 0 ≤ ∑ x ∈ B, D x := by linarith
  unfold B at h0
  rw [sum_image (along_inj i).injOn] at h0
  apply h0.trans
  apply sum_le_sum
  intro z _
  by_cases hu : z = 0
  · simp [wave,hu]
  have h' : along i z ≠ 0 := fun e => hu (by simpa only [along_eval,Pi.zero_apply] using congrFun e i)
  simpa only [mul_one] using mul_le_mul_of_nonpos_left (show wave (m*z) t ≤ 1 from Real.cos_le_one _) (hn _ h')

#print axioms along_inj
#print axioms along_zero
#print axioms along_neg
#print axioms axis_set
#print axioms base_continuous
#print axioms base_mean
#print axioms base_nonnegative
end Paper1.RankPhase
end
