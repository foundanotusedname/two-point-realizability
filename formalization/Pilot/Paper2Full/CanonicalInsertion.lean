import Pilot.Paper2Full.CanonicalGlobal

/-! Removing the compensation gives the insertion identity with a single
reference measure and a jointly measurable energy. -/
open MeasureTheory Set Paper2.FiniteGNZ Paper2.WindowGNZ Paper3.PoissonMarked Paper2.PairProcess Paper2.Rare
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Canonical
set_option maxHeartbeats 2500000
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : Ω → Measure (Space d)} {ρ α : ℝ} {k : Space d → ℝ} {p q : Space d → ℝ≥0∞}

theorem factor_insertion (hr : 0 < ρ) (ha : 0 ≤ α) (hs : Continuous k) (hc : HasCompactSupport k)
    (hn : ∀ u, 0 ≤ k u) (hk : (∫ u, k u) = 1)
    (h : IsPair P Z ρ (fun u => 1+α*targetKernel k u))
    (hp : Measurable p) (hq : Measurable q) (hsym : ∀ a, p (-a) = p a)
    (hsymq : ∀ a, q (-a) = q a) (hneg : (∫⁻ u, q u) ≠ ∞)
    (hu : ∀ R : ℝ, 0 < R → ∃ M, Specification P Z p q (cube d R) M)
    : ∃ (σ : Measure (Measure (Space d))) (V : Space d × Measure (Space d) → ℝ),
      Measurable V ∧ (∀ a ξ, IsLocallyFiniteMeasure ξ → V (a,ξ) =
        deleteEnergy (fun x y => p (x-y)) (fun x y => q (x-y)) a ξ) ∧
      ∀ G : Space d × Measure (Space d) → ℝ≥0∞, Measurable G →
        (∫⁻ ω, ∫⁻ a, G (a,Z ω) ∂Z ω ∂P) =
          ∫⁻ a, ∫⁻ ξ, ENNReal.ofReal (Real.exp (-V (a,ξ))) * G (a,ξ + Measure.dirac a) ∂σ := by
  obtain ⟨σ,hσ⟩ := global_compensation hr ha hs hc hn hk h hp hq hsym hsymq hneg hu
  obtain ⟨V,hV,eV⟩ := energy_version hp hq
  refine ⟨σ,V,hV,eV,?_⟩
  intro G hG
  let F := fun z : Space d × Measure (Space d) => ENNReal.ofReal (Real.exp (-V z)) *
    G (z.1,z.2 + Measure.dirac z.1)
  have hF : Measurable F := hV.neg.exp.ennreal_ofReal.mul (hG.comp
    (measurable_fst.prodMk (measurable_snd.add (Measure.measurable_dirac.comp measurable_fst))))
  apply hσ F G hF hG
  intro a ξ hξ
  unfold F
  rw [← eV a ξ hξ,← mul_assoc,← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add,
    add_neg_cancel,Real.exp_zero,ENNReal.ofReal_one,one_mul]

#print axioms factor_insertion
end Paper2.Canonical
end
