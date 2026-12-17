import Pilot.Paper2Full.PeriodPhase

/-!
# Stationarity of periodic phase averages

Paper 2, phase law in the section on periodic templates. Shifting the phase by
an integer vector permutes all particle labels, including the labels of
coincident particles. A real phase shift moves the fundamental domain of the
integer lattice. The boundary of the closed unit cube is null.
-/

open Matrix Set MeasureTheory
open scoped Pointwise
noncomputable section
namespace Paper2.Period

set_option maxHeartbeats 1400000

variable {d p k : Type} [Fintype d] [DecidableEq d]

omit [DecidableEq d] in
/-- Lebesgue integration on the closed cube is invariant under translation of
any periodic integrand. No regularity of its level sets is needed here. -/
theorem periodic_cube_integral (f : (d → ℝ) → ℝ)
    (h : ∀ (z : d → ℤ) (u : d → ℝ), f ((fun i => (z i : ℝ)) + u) = f u)
    (w : d → ℝ) :
    (∫ u in Icc (0 : d → ℝ) 1, f (w + u) ∂volume) =
    ∫ u in Icc (0 : d → ℝ) 1, f u ∂volume := by
  let b := Pi.basisFun ℝ d
  let L := Submodule.span ℤ (Set.range b)
  let D := ZSpan.fundamentalDomain b
  have hd : IsAddFundamentalDomain L D volume := ZSpan.isAddFundamentalDomain b volume
  letI : MeasurableVAdd (↥L) (d → ℝ) :=
    ⟨fun x => (show Measurable (fun z : ↥L => z.val + x) from
       measurable_subtype_coe.add measurable_const)⟩
  letI : VAddInvariantMeasure (↥L) (d → ℝ) volume :=
    ⟨fun z _ hs => (measurePreserving_add_left volume z.val).measure_preimage
      hs.nullMeasurableSet⟩
  have he : D =ᵐ[volume] Icc (0 : d → ℝ) 1 := by
    have hp : parallelepiped b = Icc (0 : d → ℝ) 1 := by
      rw [parallelepiped_basis_eq]
      ext x
      simp only [Set.mem_setOf_eq, b, Pi.basisFun_repr, Set.mem_Icc, Pi.le_def,
        Pi.zero_apply, Pi.one_apply, forall_and]
    rw [← hp]
    exact ZSpan.fundamentalDomain_ae_parallelepiped b volume
  have hint (z : L) : (fun i => (⌊(z.val i)⌋ : ℝ)) = z.val := by
    funext i
    have hz := ZSpan.repr_floor_apply b z.val i
    rw [ZSpan.floor_eq_self_of_mem _ _ z.property] at hz
    simpa [b] using hz.symm
  have hper (z : L) (u : d → ℝ) : f (z +ᵥ u) = f u := by
    change f (z.val + u) = _
    simpa only [hint z] using h (fun i => ⌊z.val i⌋) u
  have hD : IsAddFundamentalDomain L ((w + ·) '' D) volume := by
    exact hd.vadd_of_comm w
  have emb : MeasurableEmbedding (w + ·) := (MeasurableEquiv.addLeft w).measurableEmbedding
  rw [setIntegral_congr_set he.symm, setIntegral_congr_set (f := f) he.symm,
    ← (measurePreserving_add_left volume w).setIntegral_image_emb emb f D]
  exact hD.setIntegral_eq hd hper

/-- Translating the integer component gives a permutation of the labels. -/
def reindex (z : d → ℤ) : (p × (d → ℤ)) ≃ (p × (d → ℤ)) :=
  Equiv.prodCongr (Equiv.refl p) (Equiv.addRight z)

omit [DecidableEq d] in
theorem point_integer (V : Matrix d (d ⊕ p) ℝ) (z : d → ℤ) (u : d → ℝ)
    (a : p × (d → ℤ)) :
    point V ((fun i => (z i : ℝ)) + u) a = point V u (reindex z a) := by
  have he : (fun i => ((a.2 + z) i : ℝ)) = (fun i => (a.2 i : ℝ)) + (fun i => (z i : ℝ)) := by
    ext i
    simp
  change _ = basis V *ᵥ ((fun i => ((a.2 + z) i : ℝ)) + u) + offset V a.1
  rw [he, add_assoc]
  rfl

variable [Fintype k]

omit [DecidableEq d] in
theorem factorial_integer (f : (k → d → ℝ) → ℝ) (V : Matrix d (d ⊕ p) ℝ)
    (z : d → ℤ) (u : d → ℝ) :
    factorial f V ((fun i => (z i : ℝ)) + u) = factorial f V u := by
  classical
  let e := Equiv.arrowCongr (Equiv.refl k) (reindex (p := p) z)
  unfold factorial
  refine (tsum_congr fun a => ?_).trans (e.tsum_eq _)
  have hiff : Function.Injective (e a) ↔ Function.Injective a :=
    ⟨fun ha i j hij => ha (congrArg (reindex z) hij),
      fun ha => (reindex z).injective.comp ha⟩
  have hpt : point V ((fun i => (z i : ℝ)) + u) ∘ a = point V u ∘ e a :=
    funext fun i => point_integer V z u (a i)
  simp only [hiff, hpt]

/-- The phase average of any transformed factorial statistic is stationary
under every translation in physical space, for every nonsingular period. -/
theorem average_translate {V : Matrix d (d ⊕ p) ℝ} (hv : IsUnit (basis V).det)
    (f : (k → d → ℝ) → ℝ) (g : ℝ → ℝ) (t : d → ℝ) :
    average (fun x => f (fun i => t + x i)) g V = average f g V := by
  classical
  let w := (basis V)⁻¹ *ᵥ t
  have hw : basis V *ᵥ w = t := by
    unfold w
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hv, one_mulVec]
  have hp (u : d → ℝ) (a : p × (d → ℤ)) : point V (w + u) a = t + point V u a := by
    unfold point
    rw [add_left_comm _ w, mulVec_add, hw, add_assoc]
  unfold average
  refine Eq.trans ?_ (periodic_cube_integral (fun u => g (factorial f V u))
    (fun z u => congrArg g (factorial_integer f V z u)) w)
  apply setIntegral_congr_fun measurableSet_Icc
  intro u _
  apply congrArg g
  unfold factorial
  apply tsum_congr
  intro a
  simp only [Function.comp_def, hp]

#print axioms periodic_cube_integral
#print axioms reindex
#print axioms point_integer
#print axioms factorial_integer
#print axioms average_translate

end Paper2.Period
