import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic

open MeasureTheory
open scoped ENNReal
noncomputable section
namespace Paper1Tail.Rounding

def mix (m t V : ℝ) : ℝ := (V - t*(1-t)) / (m*(m+1))

def offset (m t : ℝ) : Fin 4 → ℝ := ![-t, 1-t, -(m+t), m+1-t]

def weight (m t p : ℝ) : Fin 4 → ℝ :=
  ![(1-p)*(1-t), (1-p)*t, p*(m+1-t)/(2*m+1), p*(m+t)/(2*m+1)]

theorem mix_bounds {m t V : ℝ} (hm : 1 ≤ m) (ht : 0 ≤ t) (ht' : t < 1)
    (hV : 1 ≤ V) (hmax : V ≤ m^2) : 0 < mix m t V ∧ mix m t V < 1 := by
  have hd : 0 < m*(m+1) := by nlinarith
  unfold mix
  exact ⟨div_pos (by nlinarith [sq_nonneg (2*t-1)]) hd,
    (div_lt_one hd).mpr (by nlinarith [mul_nonneg ht (sub_nonneg.mpr ht'.le)])⟩

theorem weight_nonneg {m t p : ℝ} (hm : 1 ≤ m) (ht : 0 ≤ t) (ht' : t < 1)
    (hp : 0 ≤ p) (hp' : p ≤ 1) : ∀ i, 0 ≤ weight m t p i := by
  have hm0 : 0 < m := by linarith
  have h₁ : 0 ≤ 1 - p := by linarith
  have h₂ : 0 ≤ 1 - t := by linarith
  have h₃ : 0 ≤ m + 1 - t := by linarith
  intro i
  fin_cases i <;> simp [weight] <;> positivity

theorem moments {m : ℝ} (hm : 1 ≤ m) (t p : ℝ) :
    (∑ i, weight m t p i) = 1 ∧
    (∑ i, weight m t p i * offset m t i) = 0 ∧
    (∑ i, weight m t p i * offset m t i ^ 2) = t*(1-t) + p*(m*(m+1)) := by
  have hd : 2*m+1 ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_⟩ <;> simp [Fin.sum_univ_succ, weight, offset] <;> field_simp <;> ring

theorem rounding_support (m : ℕ) (a : ℝ) (i : Fin 4) :
    (∃ k : ℤ, a + offset m (Int.fract a) i = (k : ℝ)) ∧
      |offset m (Int.fract a) i| ≤ (m : ℝ) + 1 := by
  have h := Int.fract_nonneg a
  have h' := Int.fract_lt_one a
  have hm : (0 : ℝ) ≤ m := by positivity
  constructor
  · fin_cases i
    · exact ⟨⌊a⌋, by simp [offset]; unfold Int.fract; ring⟩
    · exact ⟨⌊a⌋ + 1, by simp [offset]; unfold Int.fract; ring⟩
    · exact ⟨⌊a⌋ - (m : ℤ), by simp [offset]; unfold Int.fract; ring⟩
    · exact ⟨⌊a⌋ + (m : ℤ) + 1, by simp [offset]; unfold Int.fract; ring⟩
  · fin_cases i <;> rw [abs_le] <;> constructor <;> simp [offset] <;> linarith

theorem exists_rounding (a V Vmax : ℝ) (m : ℕ) (hm : 1 ≤ m)
    (hV : 1 ≤ V) (hmax : V ≤ Vmax) (hmV : Vmax ≤ (m : ℝ)^2) :
    ∃ P : PMF ℝ, P.support ⊆ Set.range (offset m (Int.fract a)) ∧
      (∀ x ∈ P.support, (∃ k : ℤ, a + x = (k : ℝ)) ∧ |x| ≤ (m : ℝ) + 1) ∧
      (∀ f : ℝ → ℝ, Measurable f → Integrable f P.toMeasure) ∧
      (∫ x, x ∂P.toMeasure) = 0 ∧ (∫ x, x^2 ∂P.toMeasure) = V := by
  let t := Int.fract a
  let p := mix m t V
  let w := weight m t p
  let e := offset m t
  have h : (1 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨hp, hp'⟩ := mix_bounds h (Int.fract_nonneg a) (Int.fract_lt_one a) hV (hmax.trans hmV)
  have hw : ∀ i, 0 ≤ w i := weight_nonneg h (Int.fract_nonneg a)
    (Int.fract_lt_one a) hp.le hp'.le
  obtain ⟨hs, h1, h2⟩ := moments h t p
  have hsum : ∑ i, ENNReal.ofReal (w i) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hw i), show ∑ i, w i = 1 from hs,
      ENNReal.ofReal_one]
  let Q := PMF.ofFintype (fun i => ENNReal.ofReal (w i)) hsum
  have he : Measurable e := measurable_of_finite e
  have hmap : (Q.map e).toMeasure = Q.toMeasure.map e := (PMF.toMeasure_map e Q he).symm
  have hsupport : (Q.map e).support ⊆ Set.range e := by
    rw [PMF.support_map]
    rintro _ ⟨i, _, rfl⟩
    exact ⟨i, rfl⟩
  have expectation (f : ℝ → ℝ) (hf : Measurable f) :
      (∫ x, f x ∂(Q.map e).toMeasure) = ∑ i, w i * f (e i) := by
    rw [hmap, integral_map he.aemeasurable hf.aestronglyMeasurable, PMF.integral_eq_sum]
    simp [Q, PMF.ofFintype_apply, ENNReal.toReal_ofReal, hw, smul_eq_mul]
  refine ⟨Q.map e, hsupport, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := hsupport hx
    exact rounding_support m a i
  · intro f hf
    rw [hmap, integrable_map_measure hf.aestronglyMeasurable he.aemeasurable]
    exact Integrable.of_finite
  · exact (expectation (fun x => x) measurable_id).trans h1
  · rw [expectation (fun x => x^2) (by fun_prop)]
    change ∑ i, weight m t p i * offset m t i ^ 2 = V
    rw [h2]
    have hd : (m : ℝ)*((m : ℝ)+1) ≠ 0 := by nlinarith
    unfold p mix
    rw [div_mul_cancel₀ _ hd]
    ring

#print axioms mix_bounds
#print axioms weight_nonneg
#print axioms moments
#print axioms rounding_support
#print axioms exists_rounding

end Paper1Tail.Rounding
