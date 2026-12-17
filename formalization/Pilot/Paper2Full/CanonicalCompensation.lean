import Pilot.Paper2Full.CanonicalErase
import Pilot.Paper2Full.CanonicalDelete

/-! Lift an observable of a deleted configuration to an observable of the
full configuration and its marked atom. -/
open MeasureTheory Real Paper3.PoissonMarked Paper2.PairProcess
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Canonical
set_option maxHeartbeats 1500000
variable {d : ℕ} {p q : Space d → ℝ≥0∞}

theorem energy_version (hp : Measurable p) (hq : Measurable q) :
    ∃ V : Space d × Measure (Space d) → ℝ, Measurable V ∧
      ∀ a ξ, IsLocallyFiniteMeasure ξ → V (a,ξ) =
        deleteEnergy (fun x y => p (x-y)) (fun x y => q (x-y)) a ξ := by
  obtain ⟨A,hA,eA⟩ := measurable_version (Z:=fun z : Space d × Measure (Space d) => z.2)
    measurable_snd (f:=fun z b => p (z.1-b)) (hp.comp (measurable_fst.fst.sub measurable_snd))
  obtain ⟨B,hB,eB⟩ := measurable_version (Z:=fun z : Space d × Measure (Space d) => z.2)
    measurable_snd (f:=fun z b => q (z.1-b)) (hq.comp (measurable_fst.fst.sub measurable_snd))
  refine ⟨fun z => (A z).toReal - (B z).toReal,hA.ennreal_toReal.sub hB.ennreal_toReal,?_⟩
  intro a ξ hξ
  change (A (a,ξ)).toReal - (B (a,ξ)).toReal = _
  rw [eA (a,ξ) hξ,eB (a,ξ) hξ]
  rfl

theorem compensated_test (hp : Measurable p) (hq : Measurable q)
    {F : Space d × Measure (Space d) → ℝ≥0∞} (hF : Measurable F) :
    ∃ G : Space d × Measure (Space d) → ℝ≥0∞, Measurable G ∧
      ∀ a ξ, IsLocallyFiniteMeasure ξ → G (a,ξ + Measure.dirac a) =
        ENNReal.ofReal (exp (deleteEnergy (fun x y => p (x-y)) (fun x y => q (x-y)) a ξ)) * F (a,ξ) := by
  obtain ⟨V,hV,eV⟩ := energy_version hp hq
  let T (z : Space d × Measure (Space d)) := (z.1,eraseOne z)
  have hT : Measurable T := measurable_fst.prodMk (measurable_erase d)
  refine ⟨fun z => ENNReal.ofReal (exp (V (T z))) * F (T z),
    (hV.comp hT).exp.ennreal_ofReal.mul (hF.comp hT),?_⟩
  intro a ξ hξ
  simp only [T,erase_insert,eV a ξ hξ]

#print axioms energy_version
#print axioms compensated_test
end Paper2.Canonical
end
