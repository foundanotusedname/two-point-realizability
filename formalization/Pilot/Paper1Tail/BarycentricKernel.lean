import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

open MeasureTheory Set
open scoped RealInnerProductSpace
noncomputable section
namespace Paper1Tail.Kernel

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Idx := Fin 4

/-- A labelled template. The outside weights are minus the barycentric coordinates. -/
structure Template where
  u : Idx → Plane
  q : Idx → ℝ
  origin : u 0 = 0
  center : q 0 = 1
  beta : ∀ i, i ≠ 0 → 1/5 ≤ -q i ∧ -q i ≤ 1/2
  mass : ∑ i, q i = 0
  dipole : ∑ i, q i • u i = 0
  short : ∀ i, i ≠ 0 → 9/10 ≤ ‖u i‖ ∧ ‖u i‖ ≤ 11/10
  long : ∀ i j, i ≠ 0 → j ≠ 0 → i ≠ j → 3/2 ≤ ‖u j-u i‖ ∧ ‖u j-u i‖ ≤ 2

theorem moment_identity {ι : Type*} [Fintype ι] (u : ι → Plane) (q : ι → ℝ) :
    ∑ i, ∑ j, q i * q j * ‖u j - u i‖^2 =
      2 * (∑ i, q i) * (∑ j, q j * ‖u j‖^2) - 2 * ‖∑ i, q i • u i‖^2 := by
  have h : (∑ i, ∑ j, q i * q j * ‖u i‖^2) = ∑ i, ∑ j, q i * q j * ‖u j‖^2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hin : ‖∑ i, q i • u i‖^2 = ∑ i, ∑ j, q i * q j * ⟪u j, u i⟫ := by
    rw [← real_inner_self_eq_norm_sq, inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sum_inner]
    exact Finset.sum_congr rfl fun j _ => by
      rw [real_inner_smul_left, real_inner_smul_right]
      ring
  have hmul : (∑ i, q i) * (∑ j, q j * ‖u j‖^2) = ∑ i, ∑ j, q i * q j * ‖u j‖^2 := by
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum, mul_assoc]
  calc
    _ = (∑ i, ∑ j, q i * q j * ‖u i‖^2) + (∑ i, ∑ j, q i * q j * ‖u j‖^2)
          - 2 * ∑ i, ∑ j, q i * q j * ⟪u j, u i⟫ := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        rw [norm_sub_sq_real]
        ring
    _ = _ := by rw [h, ← hmul, hin]; ring

namespace Template
variable (t : Template)
def term (i j : Idx) := t.q i * t.q j * ‖t.u j - t.u i‖^2
def cut (S r : ℝ) (i j : Idx) : ℝ :=
  if S * ‖t.u j - t.u i‖ ≤ r then t.term i j else 0
def phi (S r : ℝ) : ℝ := ∑ i, ∑ j, t.cut S r i j

theorem second_moment : ∑ i, ∑ j, t.term i j = 0 := by
  unfold term
  rw [moment_identity, t.mass, t.dipole]
  simp

theorem edge (i j : Idx) (hij : i ≠ j) :
    (‖t.u j-t.u i‖ ≤ 11/10 ∧ t.term i j ≤ 0) ∨
    (3/2 ≤ ‖t.u j-t.u i‖ ∧ ‖t.u j-t.u i‖ ≤ 2 ∧ 0 ≤ t.term i j) := by
  have hq (k : Idx) (hk : k ≠ 0) : t.q k ≤ 0 := by linarith [(t.beta k hk).1]
  unfold term
  by_cases hi : i = 0
  · subst i
    have hj := Ne.symm hij
    left
    rw [t.origin, sub_zero]
    exact ⟨(t.short j hj).2, mul_nonpos_of_nonpos_of_nonneg
      (by rw [t.center, one_mul]; exact hq j hj) (sq_nonneg _)⟩
  by_cases hj : j = 0
  · subst j
    left
    rw [t.origin, zero_sub, norm_neg]
    exact ⟨(t.short i hi).2, mul_nonpos_of_nonpos_of_nonneg
      (by rw [t.center, mul_one]; exact hq i hi) (sq_nonneg _)⟩
  obtain ⟨ha,hb⟩ := t.long i j hi hj hij
  exact Or.inr ⟨ha,hb,mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (hq i hi) (hq j hj))
    (sq_nonneg _)⟩

theorem phi_nonpos {S : ℝ} (hs : 0 < S) (r : ℝ) : t.phi S r ≤ 0 := by
  by_cases hr : r < S * (3/2)
  · apply Finset.sum_nonpos
    intro i _
    apply Finset.sum_nonpos
    intro j _
    by_cases hij : i = j
    · subst j; simp [cut, term]
    unfold cut
    split_ifs with h
    · rcases t.edge i j hij with a | a
      · exact a.2
      · exact False.elim ((not_le.mpr hr) ((mul_le_mul_of_nonneg_left a.1 hs.le).trans h))
    · exact le_rfl
  · rw [← t.second_moment]
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    by_cases hij : i = j
    · subst j; simp [cut, term]
    unfold cut
    split_ifs with h
    · exact le_rfl
    rcases t.edge i j hij with a | a
    · exfalso
      apply h
      exact (mul_le_mul_of_nonneg_left (a.1.trans (by norm_num : (11:ℝ)/10 ≤ 3/2)) hs.le).trans
        (le_of_not_gt hr)
    · exact a.2.2

theorem phi_eq_zero {S r : ℝ} (hs : 0 < S) (hr : 2*S ≤ r) : t.phi S r = 0 := by
  rw [← t.second_moment]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply if_pos
  have h : ‖t.u j-t.u i‖ ≤ 2 := by
    by_cases hij : i = j
    · subst j; simp
    rcases t.edge i j hij with a | a
    · linarith [a.1]
    · exact a.2.1
  exact (mul_le_mul_of_nonneg_left h hs.le).trans (by linarith)

theorem absolute_mass : ∑ i, |t.q i| = 2 := by
  have h (i : Idx) (hi : i ≠ 0) : |t.q i| = -t.q i :=
    abs_of_nonpos (by linarith [(t.beta i hi).1])
  have ht := t.mass
  simp [Fin.sum_univ_succ, t.center] at ht ⊢
  rw [h 1 (by decide), h 2 (by decide), h 3 (by decide)]
  linarith

theorem variation (S : ℝ) (hs : 0 < S) :
    (∫ r in Ioi S, (r^3)⁻¹ * ∑ i, ∑ j, |t.q i * t.q j|) = 2 / S^2 := by
  have h : (∑ i, ∑ j, |t.q i * t.q j|) = 4 := by
    simp only [abs_mul, ← Finset.mul_sum, ← Finset.sum_mul, t.absolute_mass]
    norm_num
  rw [h, integral_mul_const]
  have hint := integral_Ioi_rpow_of_lt (by norm_num : (-3:ℝ) < -1) hs
  have h3 : (∫ r : ℝ in Ioi S, (r^3)⁻¹) = ∫ r : ℝ in Ioi S, r ^ (-3:ℝ) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    change (r^3)⁻¹ = r^(-3:ℝ)
    rw [Real.rpow_neg (hs.trans hr).le]
    exact congrArg Inv.inv (Real.rpow_natCast r 3).symm
  rw [h3, hint, show (-3:ℝ) + 1 = -2 by norm_num, Real.rpow_neg hs.le,
    show S ^ (2:ℝ) = S^2 from Real.rpow_natCast S 2]
  ring

/-- Bound simultaneous tests of the signed kernel by the integral of absolute weights. -/
theorem test_bound (S : ℝ) (hs : 0 < S) (f : Plane → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    |∫ r in Ioi S, (r^3)⁻¹ * ∑ i, ∑ j, t.q i * t.q j * f (r • (t.u j - t.u i))| ≤
      2 / S^2 := by
  have hi : IntegrableOn (fun r : ℝ => (r^3)⁻¹) (Ioi S) := by
    apply (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3:ℝ) < -1) hs).congr_fun _
      measurableSet_Ioi
    intro x hx
    change x^(-3:ℝ) = (x^3)⁻¹
    rw [Real.rpow_neg (hs.trans hx).le]
    exact congrArg Inv.inv (Real.rpow_natCast x 3)
  rw [← t.variation S hs, ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (hi.integrable.mul_const _)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hr0 : 0 < r := hs.trans hr
  simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (show 0 < (r^3)⁻¹ by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, ← abs_mul (t.q i) (t.q j)]
  exact mul_le_of_le_one_right (abs_nonneg _) (hf _)

end Template

def density {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (T : Ω → Template) (S r : ℝ) :=
  (∫ ω, (T ω).phi S r ∂μ) / (2 * Real.pi * r^4)

theorem density_support {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (T : Ω → Template) {S : ℝ} (hs : 0 < S) (r : ℝ) :
    density μ T S r ≤ 0 ∧ (2*S ≤ r → density μ T S r = 0) := by
  constructor
  · apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    exact integral_nonpos (fun ω => (T ω).phi_nonpos hs r)
  · intro hr
    simp [density, Template.phi_eq_zero _ hs hr]

#print axioms moment_identity
#print axioms Template.second_moment
#print axioms Template.edge
#print axioms Template.phi_nonpos
#print axioms Template.phi_eq_zero
#print axioms Template.absolute_mass
#print axioms Template.variation
#print axioms Template.test_bound
#print axioms density_support
end Paper1Tail.Kernel

namespace Paper1Tail.Kernel
namespace Template

variable (t : Template)

theorem u_injective : Function.Injective t.u := by
  intro i j h
  by_contra hij
  by_cases hi : i = 0
  · subst i
    have hx := (t.short j (Ne.symm hij)).1
    rw [← h, t.origin, norm_zero] at hx
    norm_num at hx
  by_cases hj : j = 0
  · subst j
    have hx := (t.short i hi).1
    rw [h, t.origin, norm_zero] at hx
    norm_num at hx
  have hx := (t.long i j hi hj hij).1
  rw [h, sub_self, norm_zero] at hx
  norm_num at hx

/-- The action of (2) before averaging the template. -/
def test (S : ℝ) (f : Plane → ℝ) : ℝ :=
  ∫ r in Ioi S, (r^3)⁻¹ * ∑ i, ∑ j, t.q i * t.q j * f (r • (t.u j - t.u i))

theorem total_mass (S : ℝ) : t.test S (fun _ => 1) = 0 := by
  simp only [test, mul_one, ← Finset.mul_sum, t.mass, mul_zero, Finset.sum_const_zero,
    integral_zero]

theorem atom_sum (r : ℝ) (hr : 0 < r) :
    (∑ i, ∑ j, t.q i * t.q j *
      ({0} : Set Plane).indicator (fun _ => (1:ℝ)) (r • (t.u j - t.u i))) =
      ∑ i, t.q i ^ 2 := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp [sq]
  · intro j _ hji
    have hu := sub_ne_zero.mpr (t.u_injective.ne hji)
    have hx : r • (t.u j - t.u i) ≠ 0 := smul_ne_zero hr.ne' hu
    simp [hx]
  · simp

theorem origin_weight {S : ℝ} (hs : 0 < S) :
    t.test S (({0} : Set Plane).indicator (fun _ => 1)) = (∑ i, t.q i ^ 2) / (2*S^2) := by
  have hw := t.variation S hs
  have h : (∑ i, ∑ j, |t.q i * t.q j|) = 4 := by
    simp only [abs_mul, ← Finset.mul_sum, ← Finset.sum_mul, t.absolute_mass]
    norm_num
  rw [h, integral_mul_const] at hw
  calc
    _ = ∫ r in Ioi S, (r^3)⁻¹ * ∑ i, t.q i ^ 2 := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      exact congrArg ((r^3)⁻¹ * ·) (t.atom_sum r (hs.trans hr))
    _ = _ := by
      rw [integral_mul_const]
      have hv : (∫ r : ℝ in Ioi S, (r^3)⁻¹) = 1/(2*S^2) := by
        rw [show 1/(2*S^2) = 2/S^2/4 by ring]
        linarith
      rw [hv]
      ring

theorem origin_weight_pos {S : ℝ} (hs : 0 < S) :
    0 < t.test S (({0} : Set Plane).indicator (fun _ => 1)) := by
  rw [t.origin_weight hs]
  apply div_pos _ (by positivity)
  exact Finset.sum_pos' (fun i _ => sq_nonneg (t.q i))
    ⟨0,Finset.mem_univ 0,by rw [t.center]; norm_num⟩

end Template

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (T : Ω → Template)

theorem average_mass (S : ℝ) : (∫ ω, (T ω).test S (fun _ => 1) ∂μ) = 0 := by
  simp [Template.total_mass]

theorem average_test_bound [IsProbabilityMeasure μ] {S : ℝ} (hs : 0 < S)
    (f : Plane → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    |∫ ω, (T ω).test S f ∂μ| ≤ 2 / S^2 := by
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ∫ _ω : Ω, 2 / S^2 ∂μ := by
      apply norm_integral_le_of_norm_le (integrable_const _)
      filter_upwards with ω
      rw [Real.norm_eq_abs]
      exact (T ω).test_bound S hs f hf
    _ = _ := by simp

#print axioms Template.u_injective
#print axioms Template.total_mass
#print axioms Template.atom_sum
#print axioms Template.origin_weight
#print axioms Template.origin_weight_pos
#print axioms average_mass
#print axioms average_test_bound
end Paper1Tail.Kernel
