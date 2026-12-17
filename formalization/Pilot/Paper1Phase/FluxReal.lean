import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open MeasureTheory Function Set ProbabilityTheory
open scoped BigOperators

noncomputable section
namespace Paper1Phase.FluxReal

abbrev uniform : Measure ℝ := volume.restrict (Ico 0 1)
def center (t : ℝ) : ℝ := t - ⌊t + 1/2⌋

theorem center_meas : Measurable center :=
  measurable_id.sub ((measurable_of_countable (fun z : ℤ => (z : ℝ))).comp
    ((measurable_id.add measurable_const).floor))

theorem center_bound (t : ℝ) : |center t| ≤ 1/2 := by
  unfold center
  exact abs_le.mpr ⟨by linarith [Int.floor_le (t + 1/2)],
    by linarith [Int.lt_floor_add_one (t + 1/2)]⟩

theorem center_per : Periodic center 1 := by
  intro x
  unfold center
  rw [show x + 1 + 1 / 2 = x + 1 / 2 + 1 by ring, Int.floor_add_one]
  push_cast
  ring

theorem center_id (x : ℝ) (h : x ∈ Ico (-(1/2)) (1/2)) : center x = x := by
  obtain ⟨h₁,h₂⟩ := h
  have hf : ⌊x+1/2⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith,by linarith⟩
  rw [center,hf,Int.cast_zero,sub_zero]

def flux (b : Bool) (a u : ℝ) := if b then center (a+u) else center (a-u)

theorem private_integral (b : Bool) (a : ℝ) (f : ℝ → ℝ) :
    (∫ u, f (flux b a u) ∂uniform) = ∫ u in (-(1/2):ℝ)..(1/2:ℝ), f u := by
  let F := fun u => f (center u)
  have hp : Periodic F 1 := fun u => congrArg f (center_per u)
  have hI : (∫ u, f (flux b a u) ∂uniform) = ∫ u in (-(1/2):ℝ)..(-(1/2) + 1), F u := by
    unfold uniform
    rw [Measure.restrict_congr_set Ico_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
    cases b
    · change (∫ u in (0:ℝ)..1, F (a-u)) = _
      rw [intervalIntegral.integral_comp_sub_left, sub_zero]
      simpa using hp.intervalIntegral_add_eq (a-1) (-(1/2))
    · change (∫ u in (0:ℝ)..1, F (a+u)) = _
      rw [intervalIntegral.integral_comp_add_left, add_zero]
      exact hp.intervalIntegral_add_eq a (-(1/2))
  rw [hI, show (-(1/2):ℝ) + 1 = 1/2 by norm_num]
  rw [intervalIntegral.integral_of_le (by norm_num : (-(1/2):ℝ) ≤ 1/2),
    intervalIntegral.integral_of_le (by norm_num : (-(1/2):ℝ) ≤ 1/2),
    ← Measure.restrict_congr_set Ico_ae_eq_Ioc]
  apply setIntegral_congr_fun measurableSet_Ico
  intro x hx
  exact congrArg f (center_id x hx)

theorem flux_mean (b : Bool) (a : ℝ) : (∫ u, flux b a u ∂uniform) = 0 := by
  have h := private_integral b a (fun t => t)
  rw [integral_id] at h
  norm_num at h
  exact h

theorem flux_variance (b : Bool) (a : ℝ) : (∫ u, (flux b a u)^2 ∂uniform) = 1/12 := by
  rw [private_integral b a (fun t => t^2),integral_pow]
  norm_num

theorem center_mean : (∫ u, center u ∂uniform) = 0 := by
  simpa only [flux,if_true,zero_add] using flux_mean true 0

theorem center_variance : (∫ u, (center u)^2 ∂uniform) = 1/12 := by
  simpa only [flux,if_true,zero_add] using flux_variance true 0

theorem uniform_prob : IsProbabilityMeasure uniform := by
  constructor
  simp [uniform,Real.volume_Ico]

/-- Condition on all variables except the two private squares. Their signs and shifts
are arbitrary and may be different. -/
theorem private_independence (b c : Bool) (a d : ℝ) :
    IndepFun (fun p : ℝ × ℝ => flux b a p.1) (fun p => flux c d p.2)
      (uniform.prod uniform) := by
  letI := uniform_prob
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t _ _
  let S := (flux b a) ⁻¹' s
  let D := (flux c d) ⁻¹' t
  have hl : (fun p : ℝ × ℝ => flux b a p.1) ⁻¹' s = S ×ˢ (univ : Set ℝ) := by
    ext p
    simp [S]
  have hr : (fun p : ℝ × ℝ => flux c d p.2) ⁻¹' t = (univ : Set ℝ) ×ˢ D := by
    ext p
    simp [D]
  have hi : (S ×ˢ (univ : Set ℝ)) ∩ ((univ : Set ℝ) ×ˢ D) = S ×ˢ D := by
    ext p
    simp
  rw [hl,hr,hi,Measure.prod_prod,Measure.prod_prod,Measure.prod_prod]
  simp

theorem private_orthogonality (b c : Bool) (a d : ℝ) :
    (∫ p : ℝ × ℝ, flux b a p.1 * flux c d p.2 ∂uniform.prod uniform) = 0 := by
  letI := uniform_prob
  rw [integral_prod_mul (flux b a) (flux c d), flux_mean, zero_mul]

theorem edge_moment (b c : Bool) (a d : ℝ) (sameEdge : Prop) [Decidable sameEdge] :
    (∫ p : ℝ × ℝ, flux b a p.1 * (if sameEdge then flux b a p.1 else flux c d p.2)
      ∂uniform.prod uniform) = (if sameEdge then 1 else 0 : ℝ)/12 := by
  letI := uniform_prob
  by_cases h : sameEdge
  · simp only [if_pos h,← sq]
    rw [integral_fun_fst (fun u => flux b a u ^ 2),flux_variance]
    simp
  · simp only [if_neg h, private_orthogonality,zero_div]

/-- The curl cancels around a vertex. The integer lifting is exact at any real density. -/
theorem curl_lift (e n w s a b c d φ : ℝ) (hd : e+n-w-s = φ) :
    ∃ k : ℤ, φ - (center (e+(a-b)) + center (n+(c-a)) -
      center (w+(c-d)) - center (s+(d-b))) = k := by
  refine ⟨⌊e+(a-b)+1/2⌋ + ⌊n+(c-a)+1/2⌋ - ⌊w+(c-d)+1/2⌋ - ⌊s+(d-b)+1/2⌋,?_⟩
  unfold center
  push_cast
  linarith

section Divergence
variable {V E : Type*} [DecidableEq V]

def divergence (S : Finset E) (src dst : E → V) (F : E → ℝ) (v : V) :=
  ∑ e ∈ S, ((if src e = v then F e else 0) - (if dst e = v then F e else 0))

def sign (A : Finset V) (src dst : E → V) (e : E) : ℝ :=
  (if src e ∈ A then 1 else 0) - (if dst e ∈ A then 1 else 0)

def boundary (S : Finset E) (A : Finset V) (src dst : E → V) :=
  S.filter (fun e => sign A src dst e ≠ 0)

def net (S : Finset E) (A : Finset V) (src dst : E → V) (F : E → ℝ) :=
  ∑ e ∈ S, sign A src dst e * F e

theorem divergence_theorem (S : Finset E) (A : Finset V) (src dst : E → V) (F : E → ℝ) :
    ∑ v ∈ A, divergence S src dst F v = net S A src dst F := by
  unfold divergence net
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq,sign]
  by_cases h : src e ∈ A <;> by_cases k : dst e ∈ A <;> simp [h,k]

theorem integer_count (S : Finset E) (A : Finset V) (src dst : E → V) (F : E → ℝ) (φ : ℝ)
    (hlift : ∀ v ∈ A, ∃ k : ℤ, φ - divergence S src dst F v = k) :
    ∃ K : ℤ, φ * A.card - net S A src dst F = K := by
  have hi : ∀ v, ∃ k : ℤ, v ∈ A → φ - divergence S src dst F v = k := by
    intro v
    by_cases hv : v ∈ A
    · obtain ⟨k,hk⟩ := hlift v hv
      exact ⟨k,fun _ => hk⟩
    · exact ⟨0,fun h => False.elim (hv h)⟩
  choose k hk using hi
  refine ⟨∑ v ∈ A, k v, ?_⟩
  rw [Int.cast_sum, ← divergence_theorem, ← Finset.sum_congr (s₁ := A) rfl hk,
    Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm φ]

theorem sign_bound (A : Finset V) (src dst : E → V) (e : E) : |sign A src dst e| ≤ 1 := by
  unfold sign
  split_ifs <;> norm_num

theorem count_deviation (S : Finset E) (A : Finset V) (src dst : E → V) (F : E → ℝ)
    (φ : ℝ) (hb : ∀ e ∈ S, |F e| ≤ 1/2) :
    |(φ * A.card - net S A src dst F) - φ * A.card| ≤ (boundary S A src dst).card / 2 := by
  rw [sub_right_comm,sub_self,zero_sub,abs_neg]
  have hn : net S A src dst F = ∑ e ∈ boundary S A src dst, sign A src dst e * F e := by
    unfold boundary net
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases h : sign A src dst e = 0 <;> simp [h]
  rw [hn]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _e ∈ boundary S A src dst, (1:ℝ)/2 := by
      apply Finset.sum_le_sum
      intro e he
      rw [abs_mul]
      exact (mul_le_mul (sign_bound _ _ _ _) (hb e (Finset.mem_filter.mp he).1)
        (abs_nonneg _) zero_le_one).trans (by norm_num)
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul];ring

end Divergence

theorem covariance_row_zero (N v : ℝ) (hN : 1 < N) {ι : Type*} (S : Finset ι)
    (sizes cuts : ι → ℝ) (hsize : ∀ i ∈ S, 0 < sizes i) :
    let b := ∑ i ∈ S, cuts i
    v + (N-1)*((b/12 - N*v)/(N*(N-1))) +
      ∑ i ∈ S, sizes i * (-cuts i/(12*N*sizes i)) = 0 := by
  have hn : 0 < N := by linarith
  have hp : 0 < N-1 := by linarith
  have he : (∑ i ∈ S, sizes i * (-cuts i/(12*N*sizes i))) =
      -(∑ i ∈ S, cuts i)/(12*N) := by
    rw [← Finset.sum_neg_distrib,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    have h := hsize i hi
    field_simp
    ring
  dsimp only
  rw [he]
  field_simp
  ring

section RandomFlux
variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The background can be random and shared. The outer integral averages over it.
The shifts can depend arbitrarily on the background. -/
theorem random_private_moment (a d : Ω → ℝ) (ha : Measurable a) (hd : Measurable d)
    (b c : Bool) (sameEdge : Prop) [Decidable sameEdge] :
    (∫ z : Ω × (ℝ × ℝ), flux b (a z.1) z.2.1 *
      (if sameEdge then flux b (a z.1) z.2.1 else flux c (d z.1) z.2.2)
      ∂μ.prod (uniform.prod uniform)) = (if sameEdge then 1 else 0 : ℝ)/12 := by
  letI := uniform_prob
  let F := fun z : Ω × (ℝ × ℝ) => flux b (a z.1) z.2.1
  let G := fun z : Ω × (ℝ × ℝ) => flux c (d z.1) z.2.2
  have hF : Measurable F := by
    cases b
    · exact center_meas.comp ((ha.comp measurable_fst).sub (measurable_fst.comp measurable_snd))
    · exact center_meas.comp ((ha.comp measurable_fst).add (measurable_fst.comp measurable_snd))
  have hG : Measurable G := by
    cases c
    · exact center_meas.comp ((hd.comp measurable_fst).sub (measurable_snd.comp measurable_snd))
    · exact center_meas.comp ((hd.comp measurable_fst).add (measurable_snd.comp measurable_snd))
  have hb (r : Bool) (x y : ℝ) : |flux r x y| ≤ 1/2 := by
    unfold flux
    split <;> exact center_bound _
  have hi : Integrable (fun z => F z * (if sameEdge then F z else G z))
      (μ.prod (uniform.prod uniform)) := by
    apply (integrable_const (1:ℝ)).mono'
    · by_cases h : sameEdge
      · simp only [if_pos h];exact (hF.mul hF).aestronglyMeasurable
      · simp only [if_neg h];exact (hF.mul hG).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun z => ?_
      rw [Real.norm_eq_abs,abs_mul]
      have h2 : |if sameEdge then F z else G z| ≤ 1/2 := by split <;> exact hb _ _ _
      exact (mul_le_mul (show |F z| ≤ 1/2 from hb _ _ _) h2 (abs_nonneg _) (by norm_num)).trans
        (by norm_num)
  rw [integral_prod _ hi]
  unfold F G
  simp only [edge_moment,integral_const]
  simp

omit [IsProbabilityMeasure μ] in
/-- A consequence of pair moments for arbitrary finite linear combinations of edge flows.
There is no joint independence hypothesis on the family. -/
theorem flux_covariance [DecidableEq E] (S : Finset E) (F : E → Ω → ℝ) (u v : E → ℝ)
    (hi : ∀ i ∈ S, ∀ j ∈ S, Integrable (fun ω => F i ω * F j ω) μ)
    (hm : ∀ i ∈ S, ∀ j ∈ S,
      (∫ ω, F i ω * F j ω ∂μ) = (if i = j then 1 else 0 : ℝ)/12) :
    (∫ ω, (∑ i ∈ S, u i * F i ω) * (∑ j ∈ S, v j * F j ω) ∂μ) =
      (∑ i ∈ S, u i * v i)/12 := by
  let Q := fun i j ω => (u i * v j)*(F i ω * F j ω)
  have hQ : ∀ i ∈ S, ∀ j ∈ S, Integrable (Q i j) μ :=
    fun i iS j jS => (hi i iS j jS).const_mul _
  have hP (ω : Ω) : (∑ i ∈ S, u i * F i ω) * (∑ j ∈ S, v j * F j ω) =
      ∑ i ∈ S, ∑ j ∈ S, Q i j ω := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold Q
    ring
  simp only [hP]
  rw [integral_finset_sum S (fun i hi => integrable_finset_sum S (hQ i hi)),Finset.sum_div]
  refine Finset.sum_congr rfl (fun i iS => ?_)
  rw [integral_finset_sum S (hQ i iS), Finset.sum_eq_single_of_mem i iS]
  · unfold Q
    rw [integral_const_mul,hm i iS i iS,if_pos rfl]
    ring
  · intro j jS hji
    unfold Q
    rw [integral_const_mul,hm i iS j jS,if_neg (Ne.symm hji),zero_div,mul_zero]

end RandomFlux

#print axioms center_meas
#print axioms center_bound
#print axioms center_per
#print axioms center_id
#print axioms private_integral
#print axioms flux_mean
#print axioms flux_variance
#print axioms center_mean
#print axioms center_variance
#print axioms uniform_prob
#print axioms private_independence
#print axioms private_orthogonality
#print axioms edge_moment
#print axioms curl_lift
#print axioms divergence_theorem
#print axioms integer_count
#print axioms sign_bound
#print axioms count_deviation
#print axioms covariance_row_zero
#print axioms random_private_moment
#print axioms flux_covariance

end Paper1Phase.FluxReal
end

