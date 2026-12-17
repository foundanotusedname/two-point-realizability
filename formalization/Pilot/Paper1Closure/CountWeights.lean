import Pilot.Paper1Closure.CountMoments
import Pilot.Paper1Closure.WeightedRows

/-! A finite target law derived from the real-valued masked count itself. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1.Boxes.OldGroups Paper1Phase.FluxReal
noncomputable section
namespace Paper1.Closure.Flow
variable {d N : ℕ}
local instance : IsProbabilityMeasure uniform := uniform_prob

def countWeight (N : ℕ) (f : (Grid d → ℝ) → ℝ) (k : Fin (N+1)) : ℝ :=
  ∫ U, if f U = (k.val:ℝ) then (1:ℝ) else 0 ∂iid uniform (Grid d)

theorem count_weight_pos (N : ℕ) (f : (Grid d → ℝ) → ℝ) (k : Fin (N+1)) :
    0 ≤ countWeight N f k := by
  apply integral_nonneg
  intro U
  change (0:ℝ) ≤ if f U = (k.val:ℝ) then (1:ℝ) else 0
  split <;> norm_num

theorem count_weight_support {f : (Grid d → ℝ) → ℝ} (k : Fin (N+1)) (hk : countWeight N f k ≠ 0) :
    ∃ U, f U = (k.val:ℝ) := by
  by_contra h
  push_neg at h
  exact hk (by simp [countWeight,h])

theorem count_expect {f : (Grid d → ℝ) → ℝ} (hf : Measurable f)
    (hs : ∀ U, ∃ k : Fin (N+1), f U = (k.val:ℝ)) (g : ℝ → ℝ) :
    weighted (countWeight N f) (fun k => g k.val) = ∫ U, g (f U) ∂iid uniform (Grid d) := by
  let μ := iid uniform (Grid d)
  let a (k : Fin (N+1)) (U : Grid d → ℝ) := if f U = (k.val:ℝ) then (1:ℝ) else 0
  have hi (k : Fin (N+1)) : Integrable (a k) μ :=
    (integrable_const (1:ℝ)).indicator (hf (measurableSet_singleton (k.val:ℝ)))
  have he (U) : g (f U) = ∑ k, a k U * g k.val := by
    obtain ⟨k,hk⟩ := hs U
    rw [sum_eq_single k]
    · simp [a,hk]
    · intro l _ hl
      have hne : (k.val:ℝ) ≠ l.val := by exact_mod_cast (show k.val ≠ l.val from fun h => hl (Fin.ext h.symm))
      simp [a,hk,hne]
    · simp
  rw [show (fun U => g (f U)) = (fun U => ∑ k, a k U * g k.val) from funext he]
  rw [integral_finset_sum _ (fun k _ => (hi k).mul_const _)]
  exact sum_congr rfl fun k _ => (integral_mul_const (μ:=μ) (g k.val) (a k)).symm

theorem flux_meas (u v : Grid d) (φ : ℝ) (w : Grid d → Bool) (A : Finset (Grid d)) :
    Measurable (fun U => fluxCount u v φ A (masked u v φ w U)) := by
  exact measurable_const.sub (Finset.measurable_sum _ fun e _ =>
    measurable_const.mul (mask_meas u v φ w e))

theorem count_law (hd : 2 ≤ d) (φ : ℝ) (A : Finset (Grid d))
    (hb : (boundarySize (axis d 0) (axis d 1) A:ℝ) ≤ min φ (1-φ)*A.card) :
    let u := axis d 0
    let v := axis d 1
    ∀ᵐ w ∂Paper1.Boxes.Arrow.law d,
    let f := fun U => fluxCount u v φ A (masked u v φ w U)
    let p := countWeight A.card f
    (∀ k, 0 ≤ p k) ∧ weighted p (fun _ => 1) = 1 ∧
    (∀ k, p k ≠ 0 → min φ (1-φ) / 2 * A.card ≤ (k.val:ℝ) ∧
      (k.val:ℝ) ≤ (1-min φ (1-φ)/2) * A.card) ∧
    weighted p (fun k => (k.val:ℝ) - φ*A.card) = 0 ∧
    weighted p (fun k => ((k.val:ℝ) - φ*A.card)^2) = (boundarySize u v A:ℝ)/12 := by
  intro u v
  filter_upwards [count_integral_ae hd φ] with w hw
  intro f p
  have hi (U : Grid d → ℝ) : ∃ k : Fin (A.card+1), f U = (k.val:ℝ) ∧
      min φ (1-φ) / 2 * A.card ≤ (k.val:ℝ) ∧ (k.val:ℝ) ≤ (1-min φ (1-φ)/2) * A.card := by
    obtain ⟨j,hj,hb'⟩ := hw U A
    obtain ⟨hj0,hj1,hlo,hup⟩ := capacity hb hb'
    have he : (j.toNat:ℝ) = (j:ℝ) := by exact_mod_cast (Int.toNat_of_nonneg hj0)
    refine ⟨⟨j.toNat,by omega⟩,?_⟩
    change f U = (j.toNat:ℝ) ∧ _ ≤ (j.toNat:ℝ) ∧ (j.toNat:ℝ) ≤ _
    rw [he]
    exact ⟨hj,hlo,hup⟩
  have hs (U) : ∃ k : Fin (A.card+1), f U = (k.val:ℝ) := by
    obtain ⟨k,hk,_⟩ := hi U
    exact ⟨k,hk⟩
  have hex := count_expect (flux_meas u v φ w A) hs
  refine ⟨count_weight_pos _ _,?_,?_,?_,?_⟩
  · simpa using hex (fun _ => 1)
  · intro k hk
    obtain ⟨U,hU⟩ := count_weight_support k hk
    obtain ⟨l,hl,hlo,hup⟩ := hi U
    rw [← hU,hl]
    exact ⟨hlo,hup⟩
  · apply (hex (fun x => x - φ*A.card)).trans
    have hm : Integrable f (iid uniform (Grid d)) := by
      have hf : Measurable f := flux_meas _ _ _ _ _
      apply (integrable_const (A.card:ℝ)).mono' hf.aestronglyMeasurable
      refine Filter.Eventually.of_forall fun U => ?_
      obtain ⟨k,hk⟩ := hs U
      rw [Real.norm_eq_abs,hk,abs_of_nonneg (by positivity)]
      exact_mod_cast (show k.val ≤ A.card by omega)
    rw [integral_sub hm (integrable_const _)]
    have hh : (∫ U, f U ∂iid uniform (Grid d)) = φ*A.card := count_mean hd φ w A
    simp [hh]
  · exact (hex (fun x => (x-φ*A.card)^2)).trans (count_variance hd φ w A)

#print axioms countWeight
#print axioms count_weight_pos
#print axioms count_weight_support
#print axioms count_expect
#print axioms flux_meas
#print axioms count_law
end Paper1.Closure.Flow
end
