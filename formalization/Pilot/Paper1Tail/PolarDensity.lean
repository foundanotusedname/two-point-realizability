import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

open MeasureTheory Set Real
noncomputable section
namespace Paper1Tail.Polar

theorem radial_substitution (f : ℝ → ℝ) (S l : ℝ) (hl : 0 < l) :
    (∫ r in Ioi S, (r^3)⁻¹ * f (r*l)) =
      l^2 * (∫ ρ in Ioi (S*l), (ρ^3)⁻¹ * f ρ) := by
  have h (r : ℝ) : (r^3)⁻¹ * f (r*l) = l^3 * (((r*l)^3)⁻¹ * f (r*l)) := by
    rw [mul_pow, mul_inv_rev]
    have h3 : l^3 ≠ 0 := pow_ne_zero _ hl.ne'
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ h3, one_mul]
  simp_rw [h]
  rw [integral_const_mul, integral_comp_mul_right_Ioi (fun ρ => (ρ^3)⁻¹ * f ρ) S hl,
    smul_eq_mul]
  field_simp
  ring

set_option maxHeartbeats 900000

def angular (f : ℂ → ℝ) (ρ : ℝ) :=
  (∫ θ in Ioo (-π) π, f (Complex.polarCoord.symm (ρ, θ))) / (2 * π)

def kernel (S l : ℝ) (z : ℂ) : ℝ :=
  if S*l ≤ ‖z‖ then l^2 / (2*π*‖z‖^4) else 0

/-- The planar Jacobian changes the cubic radial tail into a quartic density. -/
theorem polar_edge (f : ℂ → ℝ) (S l : ℝ) (hs : 0 < S) (hl : 0 < l)
    (hint : IntegrableOn (fun p : ℝ × ℝ =>
      p.1 • (kernel S l (Complex.polarCoord.symm p) * f (Complex.polarCoord.symm p)))
      (Ioi (0:ℝ) ×ˢ Ioo (-π) π)) :
    (∫ r in Ioi S, (r^3)⁻¹ * angular f (r*l)) = ∫ z, kernel S l z * f z := by
  rw [radial_substitution (angular f) S l hl,
    ← Complex.integral_comp_polarCoord_symm (fun z => kernel S l z * f z)]
  have h : (volume : Measure (ℝ × ℝ)) = volume.prod volume := rfl
  change _ = ∫ p in (Ioi (0:ℝ) ×ˢ Ioo (-π) π),
    p.1 • (kernel S l (Complex.polarCoord.symm p) * f (Complex.polarCoord.symm p))
  rw [h, setIntegral_prod _ hint, ← integral_const_mul]
  rw [← integral_Ici_eq_integral_Ioi]
  have sub : Ici (S*l) ⊆ Ioi (0:ℝ) := Ici_subset_Ioi.mpr (mul_pos hs hl)
  rw [← Set.inter_eq_self_of_subset_right sub, ← setIntegral_indicator measurableSet_Ici]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro ρ hρ
  have hp : 0 < ρ := hρ
  by_cases ht : S*l ≤ ρ
  · rw [indicator_of_mem (show ρ ∈ Ici (S*l) from ht)]
    simp only [kernel, Complex.norm_polarCoord_symm, abs_of_pos hp, if_pos ht, smul_eq_mul,
      integral_const_mul, angular]
    field_simp
    ring
  · rw [indicator_of_not_mem (show ρ ∉ Ici (S*l) from ht)]
    simp [kernel, abs_of_pos hp, ht]

/-- Integrate all ordered non-diagonal pairs on the plane, keeping equality at the cutoff. -/
theorem off_diagonal_density {ι : Type} [Fintype ι] [DecidableEq ι]
    (u : ι → EuclideanSpace ℝ (Fin 2)) (q : ι → ℝ) (S : ℝ) (hs : 0 < S)
    (hu : Function.Injective u) (f : ℂ → ℝ)
    (hi : ∀ i j, i ≠ j → IntegrableOn (fun p : ℝ × ℝ =>
      p.1 • (kernel S ‖u j - u i‖ (Complex.polarCoord.symm p) * f (Complex.polarCoord.symm p)))
      (Ioi (0:ℝ) ×ˢ Ioo (-π) π))
    (hf : ∀ i j, i ≠ j → Integrable (fun z => kernel S ‖u j - u i‖ z * f z)) :
    (∑ i, ∑ j, if i = j then 0 else q i * q j *
      (∫ r in Ioi S, (r^3)⁻¹ * angular f (r * ‖u j-u i‖))) =
    ∫ z : ℂ, ((∑ i, ∑ j, if S*‖u j-u i‖ ≤ ‖z‖ then q i*q j*‖u j-u i‖^2 else 0) /
      (2*π*‖z‖^4)) * f z := by
  let g := fun (i j : ι) (z : ℂ) => q i*q j * (kernel S ‖u j-u i‖ z * f z)
  have hg (i j) : Integrable (g i j) := by
    by_cases h : i = j
    · subst j; simp [g,kernel]
    · exact (hf i j h).const_mul _
  have he (z : ℂ) :
      ((∑ i, ∑ j, if S*‖u j-u i‖ ≤ ‖z‖ then q i*q j*‖u j-u i‖^2 else 0) /
       (2*π*‖z‖^4)) * f z = ∑ i, ∑ j, g i j z := by
    simp only [Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    unfold g kernel
    split_ifs <;> ring
  simp_rw [he]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum Finset.univ (fun j _ => hg i j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finset_sum _ (fun j _ => hg i j)]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i = j
  · subst j; simp [g,kernel]
  · have hl := norm_pos_iff.mpr (sub_ne_zero.mpr (hu.ne (Ne.symm h)))
    rw [if_neg h, polar_edge f S _ hs hl (hi i j h)]
    unfold g
    rw [integral_const_mul]

#print axioms off_diagonal_density
#print axioms radial_substitution
#print axioms polar_edge
end Paper1Tail.Polar
