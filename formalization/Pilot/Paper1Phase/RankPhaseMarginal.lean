import Pilot.Paper1Closure.Reverse

/-! The marginal variance and inversion symmetry of binary covariance. -/
open Paper1Full.Resampling Paper1.Closure Paper1.Boxes
noncomputable section
namespace Paper1.RankPhase
variable {d : ℕ} {φ : ℝ} {D : Grid d → ℝ}

theorem kernel_origin (h : FinitaryCovariance φ D) : D 0 = φ*(1-φ) := by
  obtain ⟨μ,hμ⟩ := (finitary_hyperuniform h).2.2
  have he := hμ.2.2.2 0 0
  have hx (x : Paper1.Closure.Field d) : readAt 0 x * readAt 0 x = readAt 0 x := by
    unfold readAt; split <;> simp
  simp only [hx,hμ.2.2.1,sub_self] at he
  rw [← he]; ring

theorem kernel_even (h : FinitaryCovariance φ D) (x : Grid d) : D (-x) = D x := by
  obtain ⟨μ,hμ⟩ := (finitary_hyperuniform h).2.2
  have he := hμ.2.2.2 x 0
  have he' := hμ.2.2.2 0 x
  rw [zero_sub] at he
  rw [sub_zero] at he'
  rw [← he,← he']
  simp only [mul_comm]

#print axioms kernel_origin
#print axioms kernel_even
end Paper1.RankPhase
end
