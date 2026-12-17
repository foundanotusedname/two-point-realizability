import Pilot.Paper1Closure.Reverse

/-! Concrete stationary binary fields realized on infinite iid grids. -/
open MeasureTheory Paper1Full.Resampling Paper1.Boxes
noncomputable section
namespace Paper1.Closure
variable {d : ℕ} {φ : ℝ} {C : Grid d → ℝ}

theorem finitary_approximable (h : FinitaryCovariance φ C) : Approximable φ C := by
  refine ⟨h.2.1, fun ε hε => ⟨C,h,?_⟩⟩
  simpa using hε

theorem rational_nonempty (hd : 2 ≤ d) {p q : ℕ} (hp : 0 < p) (hpq : p < q) :
    ∃ (D : Grid d → ℝ) (ν : Measure (Field d)),
      FinitaryCovariance ((p:ℝ)/q) D ∧ BinaryLaw ((p:ℝ)/q) D ν ∧
      Hyperuniform ((p:ℝ)/q) D ∧ Approximable ((p:ℝ)/q) D ∧
      (∀ z, z ≠ 0 → D z ≤ 0) ∧ (∀ i : Fin d, D (step i 1) < 0) := by
  obtain ⟨D,hD,hneg,hstep⟩ := rational_signs hd hp hpq
  have h := finitary_hyperuniform hD
  obtain ⟨ν,hν⟩ := h.2.2
  exact ⟨D,ν,hD,hν,h,finitary_approximable hD,hneg,hstep⟩

theorem half_nonempty (hd : 2 ≤ d) :
    ∃ (D : Grid d → ℝ) (ν : Measure (Field d)),
      BinaryLaw (1/2) D ν ∧ Hyperuniform (1/2) D ∧ Approximable (1/2) D := by
  obtain ⟨D,ν,_,hμ,h,hA,_⟩ := rational_nonempty hd (p:=1) (q:=2) (by decide) (by decide)
  exact ⟨D,ν,by simpa using hμ,by simpa using h,by simpa using hA⟩

#print axioms finitary_approximable
#print axioms rational_nonempty
#print axioms half_nonempty
end Paper1.Closure
end
