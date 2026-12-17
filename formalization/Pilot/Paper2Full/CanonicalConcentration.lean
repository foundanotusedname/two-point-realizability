import Pilot.Paper2Full.CanonicalVariance

/-! Normalized counts concentrate at the intensity. The estimate is uniform
in the window and also applies to translated tests with values in [0,1]. -/
open MeasureTheory Set Paper3.PoissonMarked Paper2.PairProcess Paper2.Rare
open scoped ENNReal
noncomputable section
namespace Paper2.Canonical
set_option maxHeartbeats 1600000
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : Ω → Measure (Space d)} {ρ α : ℝ} {k f : Space d → ℝ}

theorem normalize_variance {X : Ω → ℝ} {m C : ℝ} (hm : 0 < m)
    (hx : Integrable X P) (hxx : Integrable (fun z => X z * X z) P)
    (he : (∫ z, X z ∂P) = ρ*m)
    (hv : (∫ z, X z * X z ∂P) - (∫ z, X z ∂P)^2 ≤ C*m) :
    Integrable (fun z => (X z/m - ρ)^2) P ∧ (∫ z, (X z/m - ρ)^2 ∂P) ≤ C/m := by
  have h1 := hx.const_mul (2*ρ*m)
  have h2 : Integrable (fun _ : Ω => (ρ*m)^2) P := integrable_const _
  have hid : (fun z => (X z/m - ρ)^2) =
      fun z => (X z * X z - (2*ρ*m)*X z + (ρ*m)^2) / m^2 := by
    funext z
    field_simp
    ring
  rw [hid]
  refine ⟨((hxx.sub h1).add h2).div_const _,?_⟩
  have h3 : Integrable (fun z => X z * X z - (2*ρ*m)*X z) P := hxx.sub h1
  rw [integral_div,integral_add h3 h2,integral_sub hxx h1,integral_const_mul,
    integral_const,measureReal_univ_eq_one,one_smul,he]
  rw [he] at hv
  rw [div_le_div_iff₀ (sq_pos_of_pos hm) hm]
  exact le_trans (le_of_eq (by ring :
    ((∫ z, X z * X z ∂P) - 2*ρ*m*(ρ*m) + (ρ*m)^2)*m =
      ((∫ z, X z * X z ∂P) - (ρ*m)^2)*m))
    ((mul_le_mul_of_nonneg_right hv hm.le).trans_eq (by ring))

theorem normalized_test (ha : 0 ≤ α) (hs : Continuous k) (hc : HasCompactSupport k)
    (hn : ∀ u, 0 ≤ k u) (hk : (∫ u, k u) = 1)
    (h : IsPair P Z ρ (fun u => 1+α*targetKernel k u)) (hf : Measurable f)
    (hi : Integrable f) (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) (hm : 0 < ∫ x, f x) :
    let m := ∫ x, f x
    Integrable (fun z => (shot Z f z/m - ρ)^2) P ∧
      (∫ z, (shot Z f z/m - ρ)^2 ∂P) ≤ (ρ+ρ^2*α)/m := by
  obtain ⟨hx,he⟩ := shot_general h hf hi h0
  obtain ⟨hxx,hv⟩ := canonical_variance ha hs hc hn hk h hf hi h0 h1
  exact normalize_variance hm hx hxx he hv

#print axioms normalize_variance
#print axioms normalized_test
end Paper2.Canonical
end
