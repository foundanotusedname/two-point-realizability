import Pilot.Paper1Phase.RankPhaseBase
import Pilot.Paper1Phase.RankPhaseFejer

/-! Multiplying the dilated line polynomial by the Fejér kernel gives
exactly the moments of the replicated law, including nonzero lags. -/
open Paper1Full.Resampling Paper1.Closure Paper1.Boxes Finset Real MeasureTheory
open scoped Classical
noncomputable section
namespace Paper1.RankPhase
set_option maxHeartbeats 1100000
variable {d m : ℕ} {φ : ℝ} {D : Grid d → ℝ} {A : Finset ℤ}

theorem fejer_wave (hm : 0 < m) (j k : ℤ) :
    angular (fun t => fejer m t * wave j t * wave k t) =
    (sideWeight m (k-j) + sideWeight m (k+j)) / 2 := by
  have he : (fun t => fejer m t * wave j t * wave k t) =
      (fun t => (fejer m t * wave (k-j) t + fejer m t * wave (k+j) t)/2) := by
    funext t
    simp only [wave,Int.cast_sub,Int.cast_add,add_mul,sub_mul,Real.cos_add,Real.cos_sub]
    ring
  have hi (l : ℤ) := ((fejer_continuous m).mul (wave_continuous l)).integrableOn_Icc
    (a:=-π) (b:=π) (μ:=volume)
  rw [he,angular,integral_div,integral_add ((hi _).mono_set Set.Ioc_subset_Icc_self)
    ((hi _).mono_set Set.Ioc_subset_Icc_self),div_right_comm,add_div]
  change (angular (fun t => fejer m t * wave (k-j) t) +
    angular (fun t => fejer m t * wave (k+j) t)) / 2 = _
  rw [fejer_coefficient hm,fejer_coefficient hm]

theorem reflected_coefficient (i : Fin d) (m : ℕ) (hD : FinitaryCovariance φ D)
    (hs : ∀ z, z ∈ A → -z ∈ A) (k : ℤ) :
    (∑ z ∈ A, D (along i z) * sideWeight m (k+m*z)) =
    ∑ z ∈ A, D (along i z) * sideWeight m (k-m*z) := by
  apply sum_bij' (fun z _ => -z) (fun z _ => -z) hs hs (by simp) (by simp)
  intro z _
  rw [along_neg,kernel_even hD,mul_neg,sub_neg_eq_add]

theorem product_coefficient (i : Fin d) (hm : 0 < m) (hD : FinitaryCovariance φ D)
    (hs : ∀ z, z ∈ A → -z ∈ A) (ho : ∀ z, z ∉ A → D (along i z) = 0) (k : ℤ) :
    angular (fun t => fejer m t * basePoly i m D A t * wave k t) =
      liftKernel i m D (along i k) := by
  let f := fun (z : ℤ) t => D (along i z) * (fejer m t * wave (m*z) t * wave k t)
  have hc (z) : Continuous (f z) := continuous_const.mul
    (((fejer_continuous _).mul (wave_continuous _)).mul (wave_continuous _))
  have he : (fun t => fejer m t * basePoly i m D A t * wave k t) =
      (fun t => ∑ z ∈ A, f z t) := by
    funext t
    rw [basePoly,mul_sum,sum_mul]
    exact sum_congr rfl fun _ _ => by unfold f; ring
  rw [he,angular_sum A f hc,line_convolution i hm ho]
  have hf (z : ℤ) : angular (f z) =
      (D (along i z) * sideWeight m (k-m*z) + D (along i z) * sideWeight m (k+m*z))/2 := by
    unfold f
    rw [angular_mul,fejer_wave hm]; ring
  simp_rw [hf]
  rw [← sum_div,sum_add_distrib,reflected_coefficient i m hD hs]
  ring

#print axioms fejer_wave
#print axioms reflected_coefficient
#print axioms product_coefficient
end Paper1.RankPhase
end
