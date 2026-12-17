import Pilot.Paper1Phase.FluxReal
import Mathlib.Probability.Variance
import Mathlib.Tactic

/-! Randomized cumulative rounding on any finite cell.  The same uniform
shift is used at every rank in a cell, so the increments telescope. -/
open MeasureTheory ProbabilityTheory Paper1Phase.FluxReal
noncomputable section
namespace Paper1Full.CellRound
local instance : IsProbabilityMeasure uniform := uniform_prob

def rounded (a u : ℝ) : ℤ := ⌊a + u + 1/2⌋ - ⌊u + 1/2⌋

theorem rounded_meas (a : ℝ) : Measurable (rounded a) := by
  unfold rounded
  exact ((measurable_const.add measurable_id).add measurable_const).floor.sub
    (measurable_id.add measurable_const).floor

theorem rounded_flux (a u : ℝ) : (rounded a u : ℝ) = a + center u - flux true a u := by
  simp only [rounded,flux,if_true,center,Int.cast_sub]
  ring

theorem flux_int (a : ℝ) : Integrable (flux true a) uniform := by
  change Integrable (fun u => center (a+u)) uniform
  refine Integrable.mono' (integrable_const (1/2 : ℝ))
    (center_meas.comp (measurable_const.add measurable_id)).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun u => by rw [Real.norm_eq_abs]; exact center_bound _

theorem rounded_int (a : ℝ) : Integrable (fun u => (rounded a u : ℝ)) uniform := by
  have hi : Integrable center uniform := by
    rw [show center = flux true 0 by ext; simp [flux]]
    exact flux_int 0
  simp only [rounded_flux]
  exact ((integrable_const _).add hi).sub (flux_int a)

theorem rounded_mean (a : ℝ) : (∫ u, (rounded a u : ℝ) ∂uniform) = a := by
  have hi : Integrable center uniform := by
    rw [show center = flux true 0 by ext; simp [flux]]
    exact flux_int 0
  simp only [rounded_flux]
  have hsum : Integrable (fun u => a + center u) uniform := (integrable_const a).add hi
  rw [integral_sub hsum (flux_int a),
    integral_add (integrable_const a) hi,flux_mean,center_mean]
  simp

theorem adjacent (a u : ℝ) : rounded a u = ⌊a⌋ ∨ rounded a u = ⌊a⌋ + 1 := by
  have hlo := Int.floor_le (u + 1/2)
  have hhi := Int.lt_floor_add_one (u + 1/2)
  have hlo' := Int.floor_le (a + u + 1/2)
  have hhi' := Int.lt_floor_add_one (a + u + 1/2)
  have h1 : (⌊a⌋ : ℝ) + (⌊u+1/2⌋ : ℝ) < (⌊a+u+1/2⌋ : ℝ) + 1 := by
    linarith [Int.floor_le a]
  have h2 : (⌊a+u+1/2⌋ : ℝ) < (⌊a⌋ : ℝ) + (⌊u+1/2⌋ : ℝ) + 2 := by
    linarith [Int.lt_floor_add_one a]
  norm_cast at h1 h2
  unfold rounded
  omega

theorem rounded_second (a : ℝ) :
    (∫ u, ((rounded a u : ℝ) - a)^2 ∂uniform) = Int.fract a * (1 - Int.fract a) := by
  have he (u : ℝ) : ((rounded a u : ℝ) - a)^2 =
      (1 - 2 * Int.fract a) * ((rounded a u : ℝ) - a) + Int.fract a * (1 - Int.fract a) := by
    rcases adjacent a u with h|h <;> rw [h,Int.fract] <;> push_cast <;> ring
  simp only [he]
  have hdiff : Integrable (fun u => (rounded a u : ℝ) - a) uniform :=
    (rounded_int a).sub (integrable_const a)
  rw [integral_add (hdiff.const_mul (1 - 2 * Int.fract a))
      (integrable_const (Int.fract a * (1 - Int.fract a))),
    integral_const_mul,integral_sub (rounded_int a) (integrable_const a),rounded_mean]
  simp

def bit (φ : ℝ) (j : ℕ) (u : ℝ) : Bool :=
  if rounded (j * φ) u < rounded ((j+1 : ℕ) * φ) u then true else false

theorem bit_meas (φ : ℝ) (j : ℕ) : Measurable (bit φ j) :=
  Measurable.ite (measurableSet_lt (rounded_meas _) (rounded_meas _))
    measurable_const measurable_const

def val (b : Bool) : ℝ := if b then 1 else 0

theorem bit_diff {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ 1) (j : ℕ) (u : ℝ) :
    val (bit φ j u) = (rounded ((j+1 : ℕ)*φ) u : ℝ) - (rounded (j*φ) u : ℝ) := by
  have hlo : rounded (j*φ) u ≤ rounded ((j+1 : ℕ)*φ) u := by
    unfold rounded
    refine sub_le_sub ?_ le_rfl
    exact Int.floor_mono (by push_cast; nlinarith)
  have hhi : rounded ((j+1 : ℕ)*φ) u ≤ rounded (j*φ) u + 1 := by
    have ht : ((j+1 : ℕ) : ℝ)*φ + u + 1/2 ≤ j*φ + u + 1/2 + 1 := by push_cast; nlinarith
    have h := Int.floor_mono ht
    rw [Int.floor_add_one] at h
    unfold rounded
    omega
  unfold bit
  split
  · have h : rounded ((j+1 : ℕ)*φ) u = rounded (j*φ) u + 1 := by omega
    rw [h]
    simp [val]
  · have h : rounded ((j+1 : ℕ)*φ) u = rounded (j*φ) u := by omega
    rw [h]
    simp [val]

theorem bit_mean {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ 1) (j : ℕ) :
    (∫ u, val (bit φ j u) ∂uniform) = φ := by
  simp only [bit_diff h0 h1]
  rw [integral_sub (rounded_int _) (rounded_int _),rounded_mean,rounded_mean]
  push_cast
  ring

variable {S : Type} [DecidableEq S]

def ranks (C : Finset S) : C ≃ Fin C.card := Fintype.equivFinOfCardEq (Fintype.card_coe C)

def fill (φ : ℝ) (C : Finset S) (i : S) (u : ℝ) : Bool :=
  if h : i ∈ C then bit φ (ranks C ⟨i,h⟩).val u else false

def total (φ : ℝ) (C : Finset S) (u : ℝ) := ∑ i ∈ C, val (fill φ C i u)

theorem fill_meas (φ : ℝ) (C : Finset S) (i : S) : Measurable (fill φ C i) := by
  by_cases h : i ∈ C
  · simpa only [show fill φ C i = bit φ (ranks C ⟨i,h⟩).val by ext; simp [fill,h]] using
      bit_meas φ (ranks C ⟨i,h⟩).val
  · rw [show fill φ C i = fun _ => false by ext; simp [fill,h]]
    exact measurable_const

theorem fill_mean {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ 1) {C : Finset S} {i : S} (hi : i ∈ C) :
    (∫ u, val (fill φ C i u) ∂uniform) = φ := by
  simp only [fill,dif_pos hi,bit_mean h0 h1]

theorem total_eq {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ 1) (C : Finset S) (u : ℝ) :
    total φ C u = (rounded (C.card*φ) u : ℝ) := by
  unfold total
  rw [← Finset.sum_attach]
  calc
    _ = ∑ j : Fin C.card, val (bit φ j.val u) := by
      refine Fintype.sum_equiv (ranks C) _ _ (fun i => ?_)
      simp only [fill,dif_pos i.property]
    _ = ∑ j ∈ Finset.range C.card, val (bit φ j u) := Fin.sum_univ_eq_sum_range (fun j => val (bit φ j u)) C.card
    _ = _ := by
      simp only [bit_diff h0 h1]
      rw [Finset.sum_range_sub (fun j : ℕ => (rounded (j*φ) u : ℝ))]
      simp [rounded]

theorem fill_outside (φ : ℝ) {C : Finset S} {i : S} (hi : i ∉ C) (u : ℝ) :
    fill φ C i u = false := by simp [fill,hi]

theorem empty_total (φ u : ℝ) : total φ (∅ : Finset S) u = 0 := by simp [total]

theorem total_mean {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ 1) (C : Finset S) :
    (∫ u, total φ C u ∂uniform) = C.card * φ := by
  simp only [total_eq h0 h1,rounded_mean]

theorem total_second {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ 1) (C : Finset S) :
    (∫ u, (total φ C u - C.card * φ)^2 ∂uniform) =
      Int.fract (C.card * φ) * (1 - Int.fract (C.card * φ)) := by
  simp only [total_eq h0 h1,rounded_second]

theorem total_variance {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ 1) (C : Finset S) :
    (∫ u, (total φ C u - (∫ v, total φ C v ∂uniform))^2 ∂uniform) ≤ 1/4 := by
  rw [total_mean h0 h1,total_second h0 h1]
  nlinarith [sq_nonneg (Int.fract (C.card * φ) - 1/2)]

theorem joint_fill [Countable S] [MeasurableSpace (Finset S)]
    [MeasurableSingletonClass (Finset S)] (φ : ℝ) (i : S) :
    Measurable (fun z : Finset S × ℝ => fill φ z.1 i z.2) :=
  (show Measurable (fun z : ℝ × Finset S => fill φ z.2 i z.1) from
    measurable_from_prod_countable (fun C => fill_meas φ C i)).comp measurable_swap

theorem total_meas (φ : ℝ) (C : Finset S) : Measurable (total φ C) := by
  unfold total
  exact Finset.measurable_sum C fun i _ => (measurable_of_countable val).comp (fill_meas φ C i)

theorem joint_total [Countable S] [MeasurableSpace (Finset S)]
    [MeasurableSingletonClass (Finset S)] (φ : ℝ) :
    Measurable (fun z : Finset S × ℝ => total φ z.1 z.2) :=
  (show Measurable (fun z : ℝ × Finset S => total φ z.2 z.1) from
    measurable_from_prod_countable (fun C => total_meas φ C)).comp measurable_swap

#print axioms rounded_meas
#print axioms rounded_flux
#print axioms flux_int
#print axioms rounded_int
#print axioms rounded_mean
#print axioms adjacent
#print axioms rounded_second
#print axioms bit_meas
#print axioms bit_diff
#print axioms bit_mean
#print axioms fill_meas
#print axioms fill_mean
#print axioms total_eq
#print axioms fill_outside
#print axioms empty_total
#print axioms total_mean
#print axioms total_second
#print axioms total_variance
#print axioms joint_fill
#print axioms total_meas
#print axioms joint_total
end Paper1Full.CellRound
end
