import Pilot.Paper2Full.LocationLaw
import Pilot.Paper2Full.RareEntropy

/-! Integrability of the location log likelihood and cancellation of the
normalizing constant against the likelihood of the point count. -/
open MeasureTheory Set Real
open scoped ENNReal NNReal
noncomputable section
namespace Paper2.Rare
variable {E : Type} [MeasurableSpace E] {m : Measure E} {l : E → ℝ} {s t : ℝ≥0} {ρ : ℝ}

theorem location_moment (hs : 0 < s) (hl : Measurable l) (hp : ∀ x, 0 < l x)
    {g : E → ℝ} (hi : Integrable (fun x => l x * g x) m) :
    Integrable g (location m l s) ∧ (s:ℝ) * (∫ x, g x ∂location m l s) = ∫ x, l x * g x ∂m := by
  have hs' : 0 < (s:ℝ) := hs
  have hm := (hl.div_const (s:ℝ)).ennreal_ofReal
  have hf : ∀ᵐ x ∂m, ENNReal.ofReal (l x / (s:ℝ)) < ∞ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have he (x : E) : (ENNReal.ofReal (l x / (s:ℝ))).toReal = l x / (s:ℝ) :=
    ENNReal.toReal_ofReal (div_pos (hp x) hs').le
  unfold location
  constructor
  · rw [integrable_withDensity_iff hm hf]
    refine (hi.div_const (s:ℝ)).congr (ae_of_all _ fun x => ?_)
    change l x * g x / (s:ℝ) = g x * (ENNReal.ofReal (l x / (s:ℝ))).toReal
    rw [he]
    ring
  · rw [integral_withDensity_eq_integral_toReal_smul hm hf,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    rw [he,smul_eq_mul]
    field_simp

theorem location_cost [IsFiniteMeasure m] (hs : 0 < s) (hl : Measurable l)
    (hp : ∀ x, 0 < l x) (hi : Integrable l m) (hc : Integrable (fun x => psi ρ (l x)) m)
    (he : (∫ x, l x ∂m) = (s:ℝ)) (ht : (∫ _ : E, ρ ∂m) = (t:ℝ)) :
    Integrable (locLog ρ s t l) (location m l s) ∧
      (t:ℝ) - s + s * (log ((s:ℝ)/t) + ∫ x, locLog ρ s t l x ∂location m l s) =
      ∫ x, psi ρ (l x) ∂m := by
  let c := log ((s:ℝ)/t)
  have hρ : Integrable (fun _ : E => ρ) m := integrable_const _
  have hEq : (fun x => l x * locLog ρ s t l x) =
      fun x => psi ρ (l x) + l x - ρ - l x * c := by
    funext x
    unfold psi locLog c
    ring
  have hg : Integrable (fun x => l x * locLog ρ s t l x) m := by
    rw [hEq]
    exact ((hc.add hi).sub hρ).sub (hi.mul_const c)
  obtain ⟨h1,h2⟩ := location_moment hs hl hp hg
  refine ⟨h1,?_⟩
  have hplus : Integrable (fun x => psi ρ (l x) + l x) m := hc.add hi
  have hminus : Integrable (fun x => psi ρ (l x) + l x - ρ) m := hplus.sub hρ
  rw [mul_add,h2,hEq,integral_sub hminus (hi.mul_const c),
    integral_sub hplus hρ,integral_add hc hi,integral_mul_const,he,ht]
  unfold c
  ring

#print axioms location_moment
#print axioms location_cost
end Paper2.Rare
end
