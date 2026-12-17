import Pilot.Paper1Tail.PlanarTable
import Pilot.Paper1Tail.RealRounding

/-! Calibrated rounding as a measurable function of a load, a prescribed
variance and one fresh uniform coordinate, including integer loads. -/
open MeasureTheory Paper1Phase.FluxReal Paper1Tail.Rounding
noncomputable section
namespace Paper1Tail.Planar

def error (k : ℕ) (a V u : ℝ) :=
  offset k (Int.fract a) (pick 0 Finset.univ (weight k (Int.fract a) (mix k (Int.fract a) V)) u)

theorem error_meas {Ω : Type*} [MeasurableSpace Ω] (k : ℕ) {a V u : Ω → ℝ}
    (ha : Measurable a) (hv : Measurable V) (hu : Measurable u) :
    Measurable fun x => error k (a x) (V x) (u x) := by
  have ht : Measurable fun x => Int.fract (a x) := ha.fract
  have hm : Measurable fun x => mix k (Int.fract (a x)) (V x) := by
    unfold mix
    fun_prop
  have hw (i : Fin 4) : Measurable fun x => weight k (Int.fract (a x)) (mix k (Int.fract (a x)) (V x)) i := by
    fin_cases i <;> simp [weight]
      <;> fun_prop
  have he : Measurable fun p : Ω × Fin 4 => offset k (Int.fract (a p.1)) p.2 := by
    apply measurable_from_prod_countable
    intro i
    fin_cases i <;> simp [offset] <;> fun_prop
  exact he.comp (measurable_id.prodMk (pick_meas 0 Finset.univ (p:=fun x =>
    weight k (Int.fract (a x)) (mix k (Int.fract (a x)) (V x))) hw hu))

theorem error_support (k : ℕ) (a V u : ℝ) :
    (∃ z : ℤ, a + error k a V u = (z : ℝ)) ∧ |error k a V u| ≤ k + (1 : ℝ) :=
  rounding_support k a _

theorem error_moments {k : ℕ} (hk : 1 ≤ k) (a : ℝ) {V : ℝ} (hV : 1 ≤ V)
    (hmax : V ≤ (k : ℝ)^2) :
    (∫ u, error k a V u ∂uniform) = 0 ∧ (∫ u, error k a V u ^ 2 ∂uniform) = V := by
  let t := Int.fract a
  let p := mix k t V
  have hm : (1 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨hp,hp'⟩ := mix_bounds hm (Int.fract_nonneg a) (Int.fract_lt_one a) hV hmax
  have hw : ∀ i ∈ Finset.univ, 0 ≤ weight k t p i := fun i _ =>
    weight_nonneg hm (Int.fract_nonneg a) (Int.fract_lt_one a) hp.le hp'.le i
  obtain ⟨hs,h1,h2⟩ := moments hm t p
  have he := pick_integral 0 Finset.univ _ hs hw
  refine ⟨(he (offset k t)).2.trans h1,(he fun i => offset k t i ^ 2).2.trans (h2.trans ?_)⟩
  have hd : (k : ℝ)*((k : ℝ)+1) ≠ 0 := by nlinarith
  unfold p mix
  rw [div_mul_cancel₀ _ hd]
  ring

#print axioms error_meas
#print axioms error_support
#print axioms error_moments
end Paper1Tail.Planar
end
