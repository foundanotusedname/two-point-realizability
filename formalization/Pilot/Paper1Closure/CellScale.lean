import Pilot.Paper1Boxes.PlanePartition

/-! A simultaneous choice of integer inner and outer radii for capacity and
for the fraction of partial boxes. Increasing the radii costs no accuracy. -/
noncomputable section
namespace Paper1.Closure.Voronoi
variable {d : ℕ} {C α : ℝ}

theorem scale_growth (hd : 2 ≤ d) (hC : 0 ≤ C) (ha : 0 < α) (M : ℕ) :
    ∃ a r : ℕ, M ≤ a ∧ 0 < a ∧ 4*(d:ℤ)*(a:ℤ)^2 ≤ (r:ℤ)^2 ∧
      C*(2*(r:ℝ)+1)^(d-1) ≤ α*(2*(a:ℝ)+1)^d := by
  obtain ⟨k,hk⟩ := exists_nat_gt (C*(4*(d:ℝ)+1)^(d-1)/α)
  let a := k+M+1
  let r := 2*d*a
  have h1 : (1:ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by unfold a;omega)
  have h2 : (k:ℝ) ≤ a := by exact_mod_cast (show k ≤ a by unfold a;omega)
  have h3 : (1:ℤ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  refine ⟨a,r,by unfold a;omega,by unfold a;omega,?_,?_⟩
  · unfold r
    push_cast
    have h4 : (d:ℤ) ≤ (d:ℤ)^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h4 (sq_nonneg (a:ℤ))]
  · have hh : 2*(r:ℝ)+1 ≤ (4*(d:ℝ)+1)*(a:ℝ) := by
      unfold r
      push_cast
      linarith
    have hu := (div_le_iff₀ ha).mp (hk.le.trans h2)
    calc
      _ ≤ C*((4*(d:ℝ)+1)*(a:ℝ))^(d-1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh _) hC
      _ = C*(4*(d:ℝ)+1)^(d-1)*(a:ℝ)^(d-1) := by rw [mul_pow,mul_assoc]
      _ ≤ ((a:ℝ)*α)*(a:ℝ)^(d-1) := mul_le_mul_of_nonneg_right hu (by positivity)
      _ = α*(a:ℝ)^d := by
        have hh' : (a:ℝ)^d = (a:ℝ)^(d-1)*(a:ℝ) := by
          rw [← pow_succ,show d-1+1=d by omega]
        rw [hh'];ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) ha.le

theorem simultaneous_scale (hd : 2 ≤ d) (ha : 0 < α) {η : ℝ} (hη : 0 < η) (M N : ℕ) :
    ∃ a r : ℕ, M ≤ a ∧ 0 < a ∧ 4*(d:ℤ)*(a:ℤ)^2 ≤ (r:ℤ)^2 ∧
      4*(2*(r:ℝ)+1)^(d-1) ≤ α*(2*(a:ℝ)+1)^d ∧
      (1+8/α)*(2*d*N*(2*(r:ℝ)+1)^(d-1)) + N ≤ min η (1/2)*(2*(a:ℝ)+1)^d := by
  let B := (1+8/α)*(2*(d:ℝ)*N)
  have hB : 0 ≤ B := by unfold B;positivity
  have hpos : 0 < min α (min η (1/2)) := lt_min ha (lt_min hη (by norm_num))
  obtain ⟨a,r,hM,h1,h2,h3⟩ := scale_growth hd (show 0 ≤ 4+B+(N:ℝ) by positivity) hpos M
  let T := (2*(r:ℝ)+1)^(d-1)
  let U := (2*(a:ℝ)+1)^d
  have ht : 1 ≤ T := one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) r])
  have hu : 0 ≤ U := by unfold U;positivity
  have h4 := h3.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hu)
  have h5 := h3.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hu)
  change (4+B+(N:ℝ))*T ≤ α*U at h4
  change (4+B+(N:ℝ))*T ≤ min η (1/2)*U at h5
  refine ⟨a,r,hM,h1,h2,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) N] : (4:ℝ) ≤ 4+B+N)
      (zero_le_one.trans ht)).trans h4
  · have he : B*T + N ≤ min η (1/2)*U := by
      linarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) N)]
    unfold B T U at he
    linarith

#print axioms scale_growth
#print axioms simultaneous_scale
end Paper1.Closure.Voronoi
end
